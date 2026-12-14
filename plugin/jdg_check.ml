(** Data obtained from [Jdg_parse] after validation, and the validation phase

  For instance, it extracts the context declarations hidden in the headers,
  putting it at the top-level.

  The idea is that most error messages should come from this module.

*)

open Prelude
open Jdg_parse

type header = {
  h_name : Names.Id.t ;
  h_type : Constrexpr.constr_expr ;
  h_ctx : Names.Id.t ;
  h_decl : Constrexpr.constr_expr ;
  h_vrs : pvar_rule list
}

type binder =
| BMeta of Names.lname * int
| BParam of Names.lname * Constrexpr.constr_expr

type prem =
| Jdg of int * Constrexpr.constr_expr
| Pred of Constrexpr.constr_expr

type rule = {
  r_name : Names.Id.t ;
  r_binders : binder list ;
  r_prems : prem list ;
  r_concl : Constrexpr.constr_expr
}

type arg =
| Term
| Base of Constrexpr.constr_expr
| Func of Constrexpr.constr_expr * arg

type var_rule = {
  v_name : Names.Id.t ;
  v_var : Names.Id.t ;
  v_pats : Constrexpr.constr_expr list ;
  v_concl : Constrexpr.constr_expr
}

(* Single judgment *)
type sjdg = {
  sj_name : Names.Id.t ;
  sj_ctx : Names.Id.t ;
  sj_vrs : var_rule list ;
  sj_args : arg list ;
  sj_rules : rule list
}

type jdg = {
  j_decl : Constrexpr.constr_expr ;
  j_decl_comp : arg list ;
  j_name : Names.Id.t ;
  j_jdgs : sjdg list ;
  j_names : Names.Id.t list ;
  j_syntax : Syntaxes.t
}

let of_pheader dctx ddecl h =
  let ctx, vrs =
    List.fold_left (fun (ctx, vrs) w ->
      match w with
      | PVR vr -> (ctx, vr :: vrs)
      | PCtx { ctx = g ; decl = d } ->
        if Option.has_some ctx then
          Log.error ?loc:g.CAst.loc
            "Sulfur Judgment: the context of a judgment is declared once." ;
        (Some (g.CAst.v, d), vrs)
    ) (None, []) h.ph_ws
  in
  let h_ctx = Option.cata fst dctx ctx in
  let h_decl = Option.default ddecl (Option.bind ctx snd) in
  let h_vrs = List.rev vrs in
  { h_name = h.ph_name ; h_type = h.ph_type ; h_ctx ; h_decl ; h_vrs }

(** The arity of a meta-variable type [sort → ... → sort], if it is one *)
let arity (sort : Names.Id.t) (ty : Constrexpr.constr_expr) : int option =
  let ds, c = Cexpr.arrows ty in
  if Cexpr.is_ident sort c && List.for_all (Cexpr.is_ident sort) ds
  then Some (List.length ds)
  else None

let to_binders sort (pb : Constrexpr.local_binder_expr) : binder list =
  match pb with
  (* Holes are converted to the sort *)
  | Constrexpr.CLocalAssum (xs, _, _, { CAst.v = Constrexpr.CHole _ ; _ }) ->
    List.map (fun x -> BMeta (x, 0)) xs
  | Constrexpr.CLocalAssum (xs, _, _, ty) ->
    begin match arity sort ty with
    | Some n -> List.map (fun x -> BMeta (x, n)) xs
    | None when Constrexpr_ops.occur_var_constr_expr sort ty ->
      Log.error ?loc:ty.CAst.loc
        "A parameter type cannot mention the sort %s."
        (Names.Id.to_string sort)
    | None -> List.map (fun x -> BParam (x, ty)) xs
    end
  | Constrexpr.CLocalDef ({ CAst.loc ; _ }, _, _, _)
  | Constrexpr.CLocalPattern { CAst.loc ; _ } ->
    Log.error ?loc "Rule binders must be assumptions (x : A)."

(** The judgment of a premise [R t u] or [⟨ x ↦ A ⊢ R t u ⟩], by its head,
  among the judgments [names] of the block *)
let rec prem_jdg (names : Names.Id.t list) (e : Constrexpr.constr_expr) : int =
  match e.CAst.v with
  | Constrexpr.CNotation (_, (_, "⟨ _ ↦ _ ⊢ _ ⟩"), ([ _ ; p ], _, _, _))
  | Constrexpr.CNotation (_, (_, "<| _ => _ |- _ |>"), ([ _ ; p ], _, _, _))
  | Constrexpr.CNotation (_, (_, "⟨ _ ⊢ _ ⟩"), ([ p ], _, _, _))
  | Constrexpr.CNotation (_, (_, "<| _ |- _ |>"), ([ p ], _, _, _)) ->
    prem_jdg names p
  | _ ->
    let head = match e.CAst.v with Constrexpr.CApp (f, _) -> f | _ -> e in
    let rec index k = function
      | [] ->
        Log.error ?loc:e.CAst.loc
          "Sulfur Judgment: a premise is a judgment of the block, or {{ P }}."
      | n :: ns -> if Cexpr.is_ident n head then k else index (k + 1) ns
    in
    index 0 names

let of_pprem names (p : pprem) : prem =
  match p with
  | PPred e -> Pred e
  | PJdg e -> Jdg (prem_jdg names e, e)

(** [e] must conclude the [k]th judgment of [names] *)
let check_concl names k what (e : Constrexpr.constr_expr) : unit =
  if prem_jdg names e <> k then
    Log.error ?loc:e.CAst.loc "Sulfur Judgment: %s must conclude %s."
      what (Names.Id.to_string (List.nth names k))

(** A rule of the [k]th judgment of the block, which it must conclude *)
let of_prule sort names k (pr : prule) : rule =
  check_concl
    names k
    ("a rule of " ^ Names.Id.to_string (List.nth names k)) pr.pr_concl ;
  let r_binders = List.concat_map (to_binders sort) pr.pr_binders in
  let r_prems = List.map (of_pprem names) pr.pr_prems in
  { r_name = pr.pr_name ; r_binders ; r_prems ; r_concl = pr.pr_concl }

(** Context declaration for a block of judgments.

  It comes from the [with context Γ of d] of the first judgment.
  If it is not provided, then [unit] is assumed.
  Subsequent judgments may mention it again, but only with
  syntactically equal declarations.
*)
let block_decl (hs : header list) : Constrexpr.constr_expr =
  let d = (List.hd hs).h_decl in
  List.iter (fun h ->
    if not (Constrexpr_ops.constr_expr_eq d h.h_decl) then
      Log.error ?loc:h.h_decl.CAst.loc
        "Sulfur Judgment: the judgments of a block must all use the same \
         context declarations."

  ) hs ;
  d

(** The components of a declaration [Γ : d]: the factors of a product, none for
  [unit]. The context is a list of the library's tuples, [decl_type d]. *)
let decl_components (d : Constrexpr.constr_expr) : Constrexpr.constr_expr list =
  if Cexpr.is_ident (Names.Id.of_string "unit") d then [] else Cexpr.products d

let rec to_arg sort ty =
  let mentions_sort = Constrexpr_ops.occur_var_constr_expr sort in
  if Cexpr.is_ident sort ty then Term
  else if not (mentions_sort ty) then Base ty
  else begin
    match ty.CAst.v with
    | Constrexpr.CApp (f, args) ->
      let (a, _), init = CList.sep_last args in
      let head =
        match init with
        | [] -> f
        | _ -> CAst.make ?loc:ty.CAst.loc (Constrexpr.CApp (f, init))
      in
      if mentions_sort head then
        Log.error ?loc:ty.CAst.loc
          "Sulfur Judgment: only the last argument of a functor may mention \
           the sort %s."
          (Names.Id.to_string sort) ;
      Func (head, to_arg sort a)
    | _ ->
      Log.error ?loc:ty.CAst.loc
        "Sulfur Judgment: an argument type is the sort %s, a type not \
         mentioning it, or a functor applied to such a type."
        (Names.Id.to_string sort)
  end

let to_args sort ty =
  let (args, st) = Cexpr.arrows ty in
  begin match st.CAst.v with
  | Constrexpr.CSort s
    when Constrexpr_ops.sort_expr_eq s Constrexpr_ops.expr_Prop_sort -> ()
  | _ ->
    Log.error ?loc:st.CAst.loc
      "Sulfur Judgment: a judgment is a relation, its type must end in Prop."
  end ;
  List.map (to_arg sort) args

(** String [d1 ... dn] *)
let comp_string na n =
  List.init n (fun i -> na ^ string_of_int (i+1))
  |> String.concat " "

(** The names of the constructors of the variable rules *)
let default_var_name is_sing name i =
  if is_sing then suffix name "_var"
  else suffix name ("_var" ^ string_of_int (i + 1))

let of_pvar_rule jctx jdecl names k ncomp default vr =
  let jname = List.nth names k in
  let what =
    match vr.vr_name with
    | Some na -> "the variable rule (" ^ Names.Id.to_string na ^ ")"
    | None -> "the variable rule"
  in
  check_concl names k what vr.vr_concl ;
  if List.length vr.vr_pats <> ncomp then begin
    let loc = jdecl.CAst.loc in
    Log.error ?loc
      "Sulfur Judgment: context %s of judgment %s declares %d component(s), \
       variable x %s must give as many patterns after the variable. \
       (Note: unit counts as no components.)"
      (Names.Id.to_string jctx)
      (Names.Id.to_string jname)
      ncomp
      (comp_string "p" ncomp)
  end ;
  let v_name = Option.default default vr.vr_name in
  let named = List.concat_map Cexpr.pattern_vars vr.vr_pats in
  let fresh = Cexpr.freshen (Names.Id.Set.of_list (vr.vr_var :: named)) in
  let v_pats = List.map (Cexpr.name_holes (fun () -> fresh "d")) vr.vr_pats in
  if List.exists (Names.Id.equal vr.vr_var) named then begin
    Log.error
      "Sulfur Judgment: the variable %s cannot also be a component."
      (Names.Id.to_string vr.vr_var)
  end ;
  { v_name ; v_var = vr.vr_var ; v_pats ; v_concl = vr.vr_concl }

let of_pblock sort names ncomp k (h : header) (pb : pblock) : sjdg =
  let sj_name = h.h_name in
  let sj_ctx = h.h_ctx in
  let is_sing = match h.h_vrs with [ _ ] -> true | _ -> false in
  let default = default_var_name is_sing sj_name in
  let sj_vrs =
    List.mapi (fun i ->
      of_pvar_rule sj_ctx h.h_decl names k ncomp (default i)
    ) h.h_vrs
  in
  let sj_args = to_args sort h.h_type in
  let sj_rules = List.map (of_prule sort names k) pb.pb_rules in
  { sj_name ; sj_ctx ; sj_vrs ; sj_args ; sj_rules }

let block_syntax (hs : header list) : Syntaxes.t =
  let mentions (sign, _) =
    let sort = sign.Signature.sort_name in
    List.exists (fun h ->
      Constrexpr_ops.occur_var_constr_expr sort h.h_type
    ) hs
  in
  match Syntaxes.all () with
  | [] -> Log.error "Sulfur Judgment: no syntax was generated beforehand."
  | s :: _ as ss -> Option.default s (List.find_opt mentions ss)

let of_pjdg (pj : pjdg) : jdg =
  let fj, js =
    match pj with
    | [] -> Log.error "Sulfur Judgment: there must be at least one judgment."
    | fj :: js -> (fj, js)
  in
  let first =
    let dctx = Names.Id.of_string "Γ" in
    let ddecl = Cexpr.gref' C.unit in
    of_pheader dctx ddecl fj.pb_header
  in
  let j_headers =
    first ::
    List.map (fun b ->
      of_pheader first.h_ctx first.h_decl b.pb_header
    ) js
  in
  let j_syntax = block_syntax j_headers in
  let sort = (fst j_syntax).Signature.sort_name in
  let j_names = List.map (fun h -> h.h_name) j_headers in
  let decl = block_decl j_headers in
  let comp = decl_components decl in
  (* Properly associates if needed (compared to [decl]) *)
  let j_decl = Cexpr.prod comp in
  let j_decl_comp = List.map (to_arg sort) comp in
  let ncomp = List.length comp in
  let j_name = (List.hd j_headers).h_name in
  let j_jdgs = CList.map2_i (of_pblock sort j_names ncomp) 0 j_headers pj in
  { j_decl ; j_decl_comp ; j_name ; j_jdgs ; j_names ; j_syntax }
