(** Data parsed by the [Sulfur Judgment] command.

  See [g_plugin.mlg] for the grammar of the command.
*)

open Prelude
module C = Constants

type pvar_rule = {
  vr_name : Names.Id.t option ;
  vr_var : Names.Id.t ;
  vr_pats : Constrexpr.constr_expr list ;
  vr_concl : Constrexpr.constr_expr
}

type pwith =
| PCtx of { ctx : Names.lident ; decl : Constrexpr.constr_expr option }
| PVR of pvar_rule

type pheader = {
  ph_name : Names.Id.t ;
  ph_type : Constrexpr.constr_expr ;
  ph_ws : pwith list
}

(** Context extension *)
type pext = {
  px_name : Names.Id.t ;
  px_decl : Constrexpr.constr_expr option
}

type pprem =
| PJdg of pext list * Constrexpr.constr_expr
| PPred of Constrexpr.constr_expr

type prule = {
  pr_name : Names.Id.t ;
  pr_binders : Constrexpr.local_binder_expr list ;
  pr_prems : pprem list ;
  pr_concl : Constrexpr.constr_expr
}

type pblock = {
  pb_header : pheader ;
  pb_rules : prule list
}

type pjdg = pblock list
