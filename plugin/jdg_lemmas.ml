(** Lemmas and inductive types related to judgments *)

open Prelude
open Jdg_check
open Jdg_desc
module C = Constants

(** The inductives, mutual, each with its variable rules first.
  Their types come from the shapes, their constructor types are the reduced
  [var_rule_type] and [rule_type], with the meta-variables named as in the
  description. *)
let declare_inductives (d : desc) : family =
  let transparent, arities =
    monad_run begin
      let* transparent = transparent_constants d in
      let* arities =
        List.monad_map (fun k ->
          reduce_only transparent (app (jdg_type d) (idx d k))
        ) (indices d)
      in
      ret (transparent, arities)
    end
  in
  (* The family of relations [rs] (the inductives, or the variables standing
    for them in their constructor types) *)
  let family (rs : EConstr.t list) : EConstr.t =
    apps (mkglob' C.Jdg.jdg_at)
      [| d.d_sh ; d.d_ty ; tuple (List.combine rs arities) |]
  in
  let on_family f inds = f (family (List.map EConstr.mkVar inds)) in
  let var_type (r : EConstr.t) (k : int) vr : EConstr.t m =
    reduce_only transparent @@
    apps (jdg d C.Jdg.var_rule_type) [| r ; idx d k ; vr |]
  in
  let rule_type (r : EConstr.t) k (rd : grule) : EConstr.t m =
    let* t =
      reduce_only transparent (
        apps (jdg d C.Jdg.rule_type) [| r ; idx d k ; rd.gr_term |]
      )
    in
    rename_binders (None :: List.map (fun x -> Some x) rd.gr_binders) t
  in
  let ctor_names =
    List.map2 (fun vrs rs ->
      List.map fst vrs @
      List.map (fun rd -> Names.Id.of_string_soft rd.gr_name) rs
    ) d.d_vars d.d_rules
  in
  let ctor_types =
    CList.map2_i (fun k vrs rs ->
      List.map (fun (_, vr) -> on_family (fun r -> var_type r k vr)) vrs @
      List.map (fun rd -> on_family (fun r -> rule_type r k rd)) rs
    ) 0 d.d_vars d.d_rules
  in
  let oarities = List.map Option.make arities in
  let mind =
    monad_run @@
    declare_mut_ind d.d_names oarities ctor_names ctor_types
  in
  let r = List.map (fun k -> mkind (mind, k)) (indices d) in
  {
    f_transparent = transparent ;
    f_mind = mind ;
    f_r = family r ;
    f_rs = tuple (List.combine r arities)
  }

(** The induction principle of the family, over a family of motives [P i]: the
  combined scheme of the mutual inductive applied to [P finO], [P (finS
  finO)], ..., whose type is then convertible to [ind_type d R]. The own
  scheme of a single inductive does. *)
let induction_scheme (d : desc) (f : family) : EConstr.t =
  let locate id = Nametab.locate_constant (Libnames.qualid_of_ident id) in
  let scheme =
    match d.d_names with
    | [ name ] -> locate (suffix name "_ind")
    | names ->
      let schemes = List.map (fun name -> suffix name "_mut") names in
      let prop = UnivGen.QualityOrSet.Qual Sorts.Quality.(QConstant QProp) in
      let rschemes =
        List.mapi (fun k id ->
          (CAst.make id, false, (f.f_mind, k), prop)
        ) schemes
      in
      let env = Global.env () in
      Indschemes.do_mutual_induction_scheme ~register:false env rschemes ;
      let combined = suffix d.d_name "_mutind" in
      Indschemes.do_combined_scheme
        (CAst.make combined) (List.map locate schemes) ;
      locate combined
  in
  monad_run begin
    let* p_ty =
      prod "i" (app (mkglob' C.Jdg.jidx) d.d_sh) @@ fun i ->
        ret (app (jdg_type d) (EConstr.mkVar i))
    in
    lambda "P" p_ty @@ fun p ->
      let motives =
        List.map (fun k -> app (EConstr.mkVar p) (idx d k)) (indices d)
      in
      ret (apps (mkconst scheme) (Array.of_list motives))
  end

(** Prove [facts] *)
let facts_lemma (d : desc) (f : family) : Names.Constant.t =
  let vars =
    d.d_vars
    |> List.mapi (fun k vrs -> List.mapi (fun m _ -> ctor f k (m + 1)) vrs)
    |> List.concat
  in
  let rules =
    CList.map2_i (fun k vrs rs ->
      List.mapi (fun i _ -> ctor f k (i + List.length vrs + 1)) rs
    ) 0 d.d_vars d.d_rules
    |> List.concat
  in
  let leaves = vars @ rules @ [ induction_scheme d f ] in
  lemma (shared d "_facts") (stmt d f C.Jdg.facts) (
    Tacticals.tclTHEN
      (run_ltac "JdgTac" "facts_tac" [])
      (dispatch (fun k -> Tactics.exact_no_check (List.nth leaves k)))
  )

(** The obligations, located in the description:
  [ob_pred j r i] for the predicate premise [i] of rule [r] of judgment [j];
  and their list as a term, which only depends on the shapes. *)
type obligations = {
  o_preds : (int * int * grule * int) list ;
  o_term : EConstr.t
}

let obligations (d : desc) : obligations =
  let o_preds =
    List.mapi (fun j rs ->
      List.concat (List.mapi (fun r rd ->
        CList.map_filter_i (fun i p ->
          match p with
          | None -> Some (j, r, rd, i)
          | Some _ -> None
        ) rd.gr_prems
      ) rs)
    ) d.d_rules
    |> List.concat
  in
  let obs =
    List.map (fun (j, r, _, i) ->
      apps (mkglob' C.Jdg.ob_pred) [| d.d_sh ; idx d j ; mknat r ; mknat i |])
      o_preds
  in
  { o_preds ; o_term = mklist (app (mkglob' C.Jdg.ob) d.d_sh) obs }

(** Warn (in info) the user about obligation *)
let warn_obl d cls =
  Flags.if_verbose Feedback.msg_info Pp.(
    str "Obligation of " ++ str (shared d "_subst") ++ str ": " ++
    Printer.pr_global (Names.GlobRef.ConstRef cls) ++
    str ", please provide an instance of it."
  )

(** [R_obligations : Prop], the conjunction of the obligations, reduced (with
  the description unfolded), the obligation of a predicate premise under the
  binders of its rule; declared as a class so that the user proves it once as
  an instance. None when there is no obligation. *)
let obligations_class (d : desc) (f : family) (o : obligations) :
  Names.Constant.t option =
  if o.o_preds = [] then None
  else begin
    let rename_obls (t : EConstr.t) : EConstr.t m =
      let* sigma = get_sigma in
      let rename bs t =
        match bs with
        | Some bs -> rename_binders (List.map (fun x -> Some x) bs) t
        | None -> ret t
      in
      let rec go t = function
        | [] -> ret t
        | [ bs ] -> rename bs t
        | bs :: rest ->
          match EConstr.decompose_app sigma t with
          | h, [| a ; b |] ->
            let* a = rename bs a in
            let* b = go b rest in
            ret (apps h [| a ; b |])
          | _ -> ret t
      in
      go t (
        List.map (fun (_, _, rd, _) -> Some rd.gr_binders) o.o_preds
      )
    in
    let cls =
      def (shared d "_obligations") begin
        let* desc_const = head_const d.d_term in
        let* t =
          reduce_only (Option.List.cons desc_const f.f_transparent)
            (apps (jdg d C.Jdg.obligations) [| d.d_term ; f.f_rs ; o.o_term |])
        in
        rename_obls t
      end
    in
    Record.declare_existing_class (Names.GlobRef.ConstRef cls) ;
    warn_obl d cls ;
    Some cls
  end

(** Condition for the variable rules (if any) as a class *)
let vrule_class ~locality name (d : desc) (f : family) cond tac =
  if List.for_all CList.is_empty d.d_vars then None
  else begin
    let cls =
      def (shared d name) @@
      reduce_only f.f_transparent (app (mkglob' cond) d.d_sh)
    in
    Record.declare_existing_class (Names.GlobRef.ConstRef cls) ;
    let inst =
      try
        Some (
          lemma (shared d (name ^ "_inst")) (ret (mkconst cls)) @@
          run_ltac "JdgTac" tac []
        )
      with e when CErrors.noncritical e -> None
    in
    begin match inst with
    | Some inst -> declare_instance ~locality inst
    | None -> warn_obl d cls
    end ;
    Some cls
  end

(** Substitution (and renaming) lemma (quantified over obligations) *)
let subst_lemmas ~locality (d : desc) (f : family) ~facts : unit =
  let o = obligations d in
  let obs = mkconst (def (shared d "_obls") (ret o.o_term)) in
  let ok =
    lemma (shared d "_obls_wf")
      (ret (apps (mkglob' C.Jdg.obls_ok)
        [| d.d_sg ; d.d_ty ; d.d_sh ; d.d_term ; obs |]))
      (run_ltac "JdgTac" "wf_desc_tac" [])
  in
  let natural =
    vrule_class ~locality "_natural" d f C.Jdg.natural_desc "natural_tac"
  in
  let reflect =
    vrule_class ~locality "_reflect" d f C.Jdg.reflect_desc "reflect_tac"
  in
  let obls = obligations_class d f o in
  let prod_class x cls t =
    match cls with
    | None -> t
    | Some c -> prod x (mkconst c) (fun _ -> t)
  in
  let with_class x cls body =
    match cls with
    | None -> body (mkglob (Rocqlib.lib_ref "core.True.I"))
    | Some c -> lambda x (mkconst c) (fun h -> body (EConstr.mkVar h))
  in
  let stmt lem k =
    let* cs_const = head_const d.d_cs in
    let extra =
      Option.List.cons cs_const @@
      List.map (fun g -> const_of_ref (Lazy.force g)) [ lem ; C.CS.csubstitute ]
    in
    let* concl =
      reduce_only (extra @ f.f_transparent) @@
      apps (jdg d lem) [| f.f_rs ; idx d k |]
    in
    prod_class "hnat" natural @@
    prod_class "hrefl" reflect @@
    prod_class "hobl" obls (ret concl)
  in
  let proof prf k =
    with_class "hnat" natural @@ fun hnat ->
    with_class "hrefl" reflect @@ fun hrefl ->
    with_class "hobl" obls @@ fun hobl ->
    ret (apps (jdg d prf) [|
      d.d_term ; hnat ; hrefl ; d.d_cl ; f.f_rs ; mkconst facts ; obs ;
      mkconst ok ; hobl ; idx d k
    |])
  in
  let implicits =
    List.filter_map (fun (x, cls) ->
      Option.map (fun _ ->
        CAst.make (Some (Names.Name (Names.Id.of_string x), true))
      ) cls
    ) [ ("hnat", natural) ; ("hrefl", reflect) ; ("hobl", obls) ]
  in
  let go lem prf k name =
    let subst =
      lemma name (stmt lem k) (Tactics.exact_no_check (monad_run (proof prf k)))
    in
    if implicits <> [] then
      Impargs.declare_manual_implicits
        false
        (Names.GlobRef.ConstRef subst)
        implicits
  in
  let sfx name s =
    Names.Id.to_string name ^ s
  in
  List.iteri (fun k nm ->
    go C.Jdg.preserve_ren_jdg C.Jdg.gen_preserve_ren k (sfx nm "_ren") ;
    go C.Jdg.preserve_subst_jdg C.Jdg.gen_preserve_subst k (sfx nm "_subst")
  ) d.d_names

(** The judgments of [blocks], described by [desc]: the inductives, then the
  lemmas. *)
let generate_desc ~locality (jdg : jdg) (desc : EConstr.t) :
  unit =
  let d = read_desc jdg desc in
  let f = declare_inductives d in
  let facts = facts_lemma d f in
  subst_lemmas ~locality d f ~facts
