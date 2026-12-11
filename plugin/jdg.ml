(** Implementation of the [Sulfur Judgment] command.

  See [g_plugin.mlg] for the grammar of the command.

  Everything is stated and proven in [theories/JdgDesc.v]:
  this file and its dependencies only compute the constructor types by
  reduction, and instantiate the generic lemmas.
*)

open Prelude
open Jdg_parse
open Jdg_check
open Jdg_lemmas
open Jdg_expr
module C = Constants

(** [Sulfur Judgment header := rules with ...]: the shapes are declared as the
  instance [R_shapes], the description as [R_desc] (with the local
  definitions substituted), then handled as above.
*)
let generate_rules (pj : pjdg) : unit =
  let jdg = of_pjdg pj in
  let name = Names.Id.to_string jdg.j_name in
  let laws =
    List.map (fun sj ->
      List.map (fun vr ->
        lemma (Names.Id.to_string vr.v_name ^ "_law")
          (var_law_expr jdg sj vr)
          (run_ltac "JdgTac" "var_law_tac" [])
      ) sj.sj_vrs
    ) jdg.j_jdgs
  in
  let shapes = def (name ^ "_shapes") (pretype (shapes_expr jdg laws)) in
  declare_instance shapes ;
  let desc =
    def_typed (name ^ "_desc") begin
      let* d = pretype (desc_expr jdg shapes) in
      let* sigma = get_sigma in
      let d, _, ty = EConstr.destCast sigma d in
      (* Substitute the local definitions *)
      let* d = reduce_only [] d in
      ret (d, Some ty)
    end
  in
  generate_desc jdg (mkconst desc)
