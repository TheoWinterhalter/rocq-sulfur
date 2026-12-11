(** Judgment descriptions *)

open Prelude
open Jdg_parse
open Jdg_check
module C = Constants

(** A rule for the generation:
  its term in the description, its name, the names of its binders and for each
  premise its judgment ([None] for a predicate). *)
type grule = {
  gr_term : EConstr.t ;
  gr_name : string ;
  gr_binders : string list ;
  gr_prems : int option list
}

let of_prem (p : prem) =
  match p with
  | Jdg (k, _) -> Some k
  | Pred _ -> None

let of_binder (b : binder) =
  match b with
  | BMeta ({ CAst.v = Names.Name x ; _ }, _)
  | BParam ({ CAst.v = Names.Name x ; _ }, _) -> Names.Id.to_string x
  | BMeta _ | BParam _ -> "x"

(** The rule [r] with its term [t] *)
let of_rule (t : EConstr.t) (r : rule) = {
  gr_term = t ;
  gr_name = Names.Id.to_string r.r_name ;
  gr_binders = List.map of_binder r.r_binders ;
  gr_prems = List.map of_prem r.r_prems
}

(** The signature, term type and shapes of a description, from its type
  [jdg_desc sg T sh]. *)
let decode_sig (desc_ty : EConstr.t) : (EConstr.t * EConstr.t * EConstr.t) m =
  let what = "a judgment description" in
  decode ~whd:false
    what
    [ C.Jdg.jdg_desc, fun a -> ret (a.(0), a.(1), a.(2)) ]
    desc_ty

(** The rule terms of a description [(l1, (l2, ... tt))], judgment by
  judgment. *)
let rec decode_desc (t : EConstr.t) : EConstr.t list list m =
  decode "a judgment description"
    [
      C.pair, (fun a ->
        let* l = decode_list a.(2) in
        let* ls = decode_desc a.(3) in
        ret (l :: ls)) ;
      C.tt, (fun _ -> ret [])
    ]
    t

(** The values of the fields of a [ConcreteSyntax] instance, except [cctor]. *)
let decode_cs_ops (cs : EConstr.t) : EConstr.t list m =
  decode "a ConcreteSyntax instance"
    [ C.CS.build, fun a -> ret [ a.(2) ; a.(3) ; a.(4) ; a.(5) ; a.(6) ] ]
    cs

(** The index [k] of a judgment among [n], as a term of [fin n]. *)
let fin (n : int) (k : int) : EConstr.t =
  let rec go m k =
    if k = 0 then app (mkglob' C.Jdg.finO) (mknat m)
    else apps (mkglob' C.Jdg.finS) [| mknat m ; go (m - 1) (k - 1) |]
  in
  go (n - 1) k

(** [(x1, (x2, ... tt))] for the terms [xs], given with their types. *)
let tuple (xs : (EConstr.t * EConstr.t) list) : EConstr.t =
  let rec go = function
    | [] -> (mkglob' C.tt, mkglob' C.unit)
    | (x, ty) :: rest ->
      let r, rty = go rest in
      apps (mkglob' C.pair) [| ty ; rty ; x ; r |],
      apps (mkglob' C.prod) [| ty ; rty |]
  in
  fst (go xs)

(** A description:
  [d_name]: the global judgment name (in practice the head of [d_names]),
  [d_term]: the description, as a term (the constant [R_desc]),
  [d_names]: the names of its judgments,
  [d_sg]: the signature,
  [d_ty]: the type of terms,
  [d_sh]: the shapes,
  [d_cs]: the concrete syntax instance,
  [d_cl]: the concrete syntax laws instance,
  [d_vars]: the (named) variable rules,
  [d_rules]: the rules (one list for each judgment).
*)
type desc = {
  d_name : Names.Id.t ;
  d_term : EConstr.t ;
  d_names : Names.Id.t list ;
  d_sg : EConstr.t ;
  d_ty : EConstr.t ;
  d_sh : EConstr.t ;
  d_cs : EConstr.t ;
  d_cl : EConstr.t ;
  d_vars : (Names.Id.t * EConstr.t) list list ;
  d_rules : grule list list
}

(** The family of relations generated from a description: the constants its
  statements may unfold, the mutual inductive, and [jdg_at (R1, (R2, ... tt))]
  which the statements are about. *)
type family = {
  f_transparent : Names.Constant.t list ;
  f_mind : Names.MutInd.t ;
  f_r : EConstr.t ; (* [R] *)
  f_rs : EConstr.t (* [Rs], the packed version *)
}

(** The indices of the judgments, as integers and as terms *)
let indices (d : desc) : int list = List.init (List.length d.d_names) Fun.id
let idx (d : desc) (k : int) : EConstr.t = fin (List.length d.d_names) k

(** The shared lemmas are named after the first judgment *)
let shared (d : desc) (s : string) : string =
  Names.Id.to_string d.d_name ^ s

(** A constant of [JdgDesc] applied to the signature, term type, instance and
  shapes of [d] *)
let jdg (d : desc) (s : Names.GlobRef.t Lazy.t) : EConstr.t =
  apps (mkglob' s) [| d.d_sg ; d.d_ty ; d.d_cs ; d.d_sh |]

let jdg_type (d : desc) : EConstr.t =
  apps (mkglob' C.Jdg.jdg_type) [| d.d_sh ; d.d_ty |]

(** The statement [s d R] about the family *)
let stmt (d : desc) (f : family) (s : Names.GlobRef.t Lazy.t) : EConstr.t m =
  ret (apps (jdg d s) [| d.d_term ; f.f_r |])

(** The constructor [i] of judgment [k]; the variable rules come first *)
let ctor (f : family) (k : int) (i : int) : EConstr.t =
  mkctor ((f.f_mind, k), i)

(** The description [desc] of the judgments [jdg], read *)
let read_desc (jdg : jdg) (d_term : EConstr.t) : desc =
  monad_run begin
    let* desc_ty = typecheck d_term None in
    let* d_sg, d_ty, d_sh = decode_sig desc_ty in
    let* d_cs = resolve_tc (apps (mkglob' C.CS.typ) [| d_sg ; d_ty |]) in
    let* d_cl =
      resolve_tc (apps (mkglob' C.CS.laws) [| d_sg ; d_ty ; d_cs |])
    in
    let* terms = decode_desc d_term in
    let d_rules =
      List.map2 (fun sj ts ->
        List.map2 of_rule ts sj.sj_rules
      ) jdg.j_jdgs terms
    in
    let d_name = jdg.j_name in
    let d_names = jdg.j_names in
    let n = List.length d_names in
    let* d_vars =
      List.monad_mapi (fun k sj ->
        let* vrs =
          decode_list (apps (mkglob' C.Jdg.sh_var) [| d_sh ; fin n k |])
        in
        ret (List.combine (List.map (fun vr -> vr.v_name) sj.sj_vrs) vrs)
      ) jdg.j_jdgs
    in
    ret @@ {
      d_name ;
      d_term ;
      d_names ;
      d_sg ;
      d_ty ;
      d_sh ;
      d_cs ;
      d_cl ;
      d_vars ;
      d_rules
    }
  end

(** The constants the statements may unfold

  We assume the user does not use the names from Sulfur itself and that those
  are safe to unfold always.

*)
let transparent_constants (d : desc) : Names.Constant.t list m =
  let* ops = decode_cs_ops d.d_cs in
  let* opaque = List.monad_map head_const (d.d_term :: ops) in
  let opaque =
    List.filter_map Fun.id opaque @
    List.map (fun g -> const_of_ref (Lazy.force g)) [
      C.rid ; C.rshift ; C.rcons ; C.rcomp ; C.up_ren ; C.Jdg.cup_subst
    ]
  in
  let library c =
    let file = Names.ModPath.dp (Names.Constant.modpath c) in
    let root = Names.Id.to_string (CList.last (Names.DirPath.repr file)) in
    List.mem root [ "Sulfur" ; "SulfurUtils" ; "Equations" ] ||
    List.mem (Names.Constant.to_string c) [
      "Corelib.Init.Logic.eq_rect" ; "Corelib.Init.Logic.eq_sym" ;
      "Corelib.Init.Logic.False_rect"
    ]
  in
  let is_transp c =
    library c || Names.Cset_env.mem c !generated_consts
  in
  let* env = get_env in
  let transparent =
    (* Might be expensive when the environment is big *)
    Environ.fold_constants (fun c _ cs ->
      if is_transp c then c :: cs else cs
    ) env []
  in
  ret (CList.subtract Names.Constant.CanOrd.equal transparent opaque)
