(** Gallina expressions for judgments *)

open Prelude
open Jdg_check
module C = Constants

let rec ce_iter n f x =
  if n <= 0 then x
  else Constrexpr_ops.mkAppC (f, [ ce_iter (n - 1) f x ])

(** The index [k] of a judgment, as an expression *)
let idx_expr (k : int) : Constrexpr.constr_expr =
  ce_iter k (Cexpr.gref' C.Jdg.finS) (Cexpr.gref' C.Jdg.finO)

(** Binders of a rule *)

(** [hterm → ... → hterm], the type of a meta-variable of arity [n] *)
let rec hterm_n (n : int) : Constrexpr.constr_expr =
  if n = 0 then Cexpr.gref' C.Jdg.hterm
  else
    Constrexpr_ops.mkCProdN
      [ Cexpr.assum [ CAst.make Names.Anonymous ] (Cexpr.gref' C.Jdg.hterm) ]
      (hterm_n (n - 1))

(** The parameters of the rule: a meta-variable of arity [n], or a true
  parameter *)
let params (bs : binder list) : Constrexpr.constr_expr list =
  let open Constrexpr_ops in
  List.map (fun b ->
    match b with
    | BMeta (_, n) -> mkAppC (Cexpr.gref' C.Jdg.rp_term, [ Cexpr.nat n ])
    | BParam (_, ty) -> mkAppC (Cexpr.gref' C.Jdg.rp_param, [ ty ])
  ) bs

(** The binders of the lambda of a rule: a meta-variable of arity [n] is an
  [n]-ary function on [hterm] *)
let hbinders (bs : binder list) : Constrexpr.local_binder_expr list =
  List.map (fun b ->
    match b with
    | BMeta (x, n) -> Cexpr.assum [ x ] (hterm_n n)
    | BParam (x, ty) -> Cexpr.assum [ x ] ty
  ) bs

(** The meta-variables among the binders of a rule *)
let metas (bs : binder list) : Names.lname list =
  List.filter_map (fun b ->
    match b with BMeta (x, _) -> Some x | BParam _ -> None
  ) bs

(** The description written by the user, as the Gallina expression

    [ ([ hrule k "name" ps (λ binders, ([p1 ; ... ; pn], c)) ; ... ],
       (..., tt)) : jdg_desc term ]

  with one list of rules per judgment [k], where [ps] are the parameters, and
  every judgment [pi] or [c] is wrapped as

    [ let R := hjdg in let c := hctor Cc in ... pi ]

  with [R] the judgment and [c] ranging over the constructors that [pi]
  mentiones, so that elaboration resolves them to their HOAS versions.
  A binder [(x : term)] is a meta-variable, typed [hterm] in the lambda
  ([hterm → ... → hterm] for an arity), any other type is a parameter.
  A premise [{{ P }}] is first-order:

    [ hpred n (λ (x1 ... xn : term) (Γ : list term), P) ]

  with [x1 ... xn] the meta-variables of the rule.

  The shapes instance [shapes] is given explicitly wherever the command emits a
  constant that depends on it, so that the types of the predicates reduce during
  elaboration; the bracket and the coercion of judgments find it by unification.
*)
let desc_expr (jdg : jdg) (shapes : Names.Constant.t) : Constrexpr.constr_expr =
  let open Constrexpr_ops in
  let sign, ops = jdg.j_syntax in
  let sort = sign.Signature.sort_name in
  let shc = Cexpr.gref (Names.GlobRef.ConstRef shapes) in
  let sg = Cexpr.gref (Names.GlobRef.ConstRef ops.ops_si.sign) in
  (* A constant of [JdgDesc] whose implicit arguments are the signature, the
    term type and the shapes *)
  let shaped g args =
    Cexpr.app_expl g (sg :: mkIdentC sort :: shc :: args)
  in
  (* The judgments and the constructors as their HOAS versions; [hjdg] does
    not depend on the term type *)
  let hctor i =
    let c = Names.GlobRef.ConstructRef (ops.ops_si.ctor, i + 1) in
    Cexpr.app_expl C.Jdg.hctor [ sg ; Cexpr.gref c ]
  in
  let defs =
    List.mapi (fun k sj ->
      (sj.sj_name, Cexpr.app_expl C.Jdg.hjdg [ sg ; shc ; idx_expr k ])
    ) jdg.j_jdgs @
    List.mapi (fun i c ->
      (c, hctor i)
    ) (Array.to_list sign.Signature.ctor_names)
  in
  let hoas e =
    let fv = free_vars_of_constr_expr e in
    List.fold_right
      (fun (x, v) body -> mkLetInC (Cexpr.lname x, v, None, body))
      (List.filter (fun (x, _) -> Names.Id.Set.mem x fv) defs) e
  in
  (* [{{ P }}] with meta-variables [xs] (see above); the context is named
    as in the header of the judgment [sj] and typed by the declaration *)
  let pred sj xs e =
    let gamma = Cexpr.lname sj.sj_ctx in
    let bs =
      [
        Cexpr.assum [ gamma ]
          (mkAppC (Cexpr.gref' C.list, [ jdg.j_decl ]))
      ]
    in
    let bs = if xs = [] then bs else Cexpr.assum xs (mkIdentC sort) :: bs in
    shaped C.Jdg.hpred [ Cexpr.nat (List.length xs) ; mkCLambdaN bs e ]
  in
  (* The premises, as [@cons hprem p l]: with the type explicit.
    A judgment [p] is checked against [hprem] and coerced;
    [cons p l] alone would infer the type from [p] first.
  *)
  let prems sj xs l =
    let ext (x, d) e =
      shaped C.Jdg.hext [ d ; mkCLambdaN [ Cexpr.untyped [ x ] ] e ]
    in
    let prem p =
      match p with
      | Jdg (_, es, e) -> hoas (List.fold_right ext es e)
      | Pred e -> pred sj xs e
    in
    let cons p l =
      Cexpr.app_expl C.cons [ shaped C.Jdg.hprem [] ; prem p ; l ]
    in
    List.fold_right cons l (Cexpr.gref' C.nil)
  in
  (* A rule of the [k]th judgment [sj] *)
  let rule k sj r =
    let bs = r.r_binders in
    shaped C.Jdg.hrule [
      idx_expr k ;
      Cexpr.string (Names.Id.to_string r.r_name) ;
      Cexpr.list (params bs) ;
      (* [hfun [] R] is [R]: no lambda for a rule without binders *)
      (if bs = [] then Fun.id else mkCLambdaN (hbinders bs))
        (Cexpr.pair (prems sj (metas bs) r.r_prems) (hoas r.r_concl))
    ]
  in
  (* The rules of each judgment as a list, the judgments as a tuple *)
  let block k sj = Cexpr.list (List.map (rule k sj) sj.sj_rules) in
  mkCastC (
    List.fold_right Cexpr.pair (List.mapi block jdg.j_jdgs) (Cexpr.gref' C.tt),
    Some Constr.DEFAULTcast,
    Cexpr.app_expl C.Jdg.jdg_desc [ sg ; mkIdentC sort ; shc ]
  )

(** The shape of an argument type *)
let rec shape_of arg : Constrexpr.constr_expr =
  let open Constrexpr_ops in
  match arg with
  | Term -> Cexpr.gref' C.Jdg.t_term
  | Base ty -> mkAppC (Cexpr.gref' C.Jdg.t_base, [ ty ])
  | Func (f, a) -> mkAppC (Cexpr.gref' C.Jdg.t_func, [ f ; shape_of a ])

(** The shapes of the declaration and of a judgment *)

let decl_shape (jdg : jdg) =
  Cexpr.list (List.map shape_of jdg.j_decl_comp)

let jdg_shape (sj : sjdg) =
  Cexpr.list (List.map shape_of sj.sj_args)

(** Expression of [v_pred]

  [λ X x K, ∀ vars, K (p1, ..., pn) (a1, ..., am)]

  coming from [variable x p1 ... pn => j a1 ... am] where [vars] are the
  variables of the patterns [p{i}].
*)
let var_pred_expr (sj : sjdg) (vr : var_rule) : Constrexpr.constr_expr =
  let open Constrexpr_ops in
  let vars = List.concat_map Cexpr.pattern_vars vr.v_pats in
  let used =
    Names.Id.Set.union
      (Names.Id.Set.of_list (vr.v_var :: vars))
      (free_vars_of_constr_expr vr.v_concl)
  in
  let fresh = Cexpr.freshen used in
  let xn = fresh "X" in
  let k = fresh "K" in
  let args = List.map (fun _ -> fresh "a") sj.sj_args in
  let tuple = Cexpr.tuple (List.map mkIdentC args) in
  let tuple =
    if args = [] then tuple else mkCLambdaN [ Cexpr.untyped args ] tuple
  in
  let concl = mkLetInC (Cexpr.lname sj.sj_name, tuple, None, vr.v_concl) in
  let body = mkAppC (mkIdentC k, [ Cexpr.tuple vr.v_pats ; concl ]) in
  let body = if vars = [] then body else mkCProdN [ Cexpr.untyped vars ] body in
  mkCLambdaN [ Cexpr.untyped [ xn ; vr.v_var ; k ] ] body

(** Expression for [var_law] *)
let var_law_expr (jdg : jdg) (sj : sjdg) (vr : var_rule) : EConstr.t m =
  let* t =
    pretype @@
    Cexpr.app_expl C.Jdg.var_law [
      decl_shape jdg ; jdg_shape sj ; var_pred_expr sj vr
    ]
  in
  reduce_only [] t

(** Instance for the [Shapes] class. *)
let shapes_expr (jdg : jdg) (laws : Names.Constant.t list list) =
  let open Constrexpr_ops in
  let jshape (sj : sjdg) ls =
    let rule l =
      Cexpr.app_expl C.Jdg.vdesc [
        Cexpr.hole ; Cexpr.hole ; Cexpr.hole ;
        Cexpr.gref (Names.GlobRef.ConstRef l)
      ]
    in
    let rules = Cexpr.list (List.map rule ls) in
    mkAppC (Cexpr.gref' C.Jdg.jshape_of, [ Cexpr.hole ; jdg_shape sj ; rules ])
  in
  let shapes = List.map2 jshape jdg.j_jdgs laws in
  mkAppC (Cexpr.gref' C.Jdg.shapes, [ decl_shape jdg ; Cexpr.list shapes ])
