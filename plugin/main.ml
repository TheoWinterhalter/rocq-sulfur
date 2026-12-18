open Prelude
open Signature
(*module C = Constants*)

(******************************************************************************)
(** *** Generating operations/lemmas. *)
(******************************************************************************)

(** Build the inductive representing level zero terms. *)
let build_term (sign : signature) : Names.Ind.t m =
  (* Constructor names and types. We add an extra constructor for variables. *)
  let ctor_names = sign.var_ctor_name :: Array.to_list sign.ctor_names in
  let ctor_types =
    (fun ind -> ret @@ arrow (mkglob' C.nat) (EConstr.mkVar ind))
    :: Array.to_list
         (Array.map
            (fun ty ind -> ret @@ ctor_ty_constr sign ty (EConstr.mkVar ind))
            sign.ctor_types)
  in
  (* Declare the inductive. *)
  declare_ind sign.sort_name None ctor_names ctor_types

(** Given a signature, generate all relevant definitions and lemmas (i.e. add
  them to the global environment), and return the names of the generated
  operations. *)
let generate_operations ~locality (sign : signature) (term : Names.Ind.t) =
  let ops0 = Gen_ops_concrete.generate sign term in
  let ops1 = Gen_ops_sign.generate ~locality sign ops0 in
  let re = Gen_ops_reify_eval.generate sign ops0 ops1 in
  let congr = Gen_ops_congr.generate sign ops0 ops1 re in
  let bij = Gen_ops_bijection.generate sign ops0 ops1 re congr in
  let pe = Gen_ops_push_eval.generate sign ops0 ops1 re congr bij in
  { ops_conc = ops0
  ; ops_si = ops1
  ; ops_re = re
  ; ops_congr = congr
  ; ops_bij = bij
  ; ops_pe = pe
  }

(** Register hints in database [ssimpl_unfold] used by tactic [sunfold].
  See [SSimpl.v] for more details. *)
let register_sunfold_hints ~locality (sign : signature) (ops : ops_all) : unit =
  let force_const (gref : Names.GlobRef.t Lazy.t) : Names.Constant.t =
    match Lazy.force gref with
    | Names.GlobRef.ConstRef cname -> cname
    | _ -> Log.error "register_sunfold_hints: expected a reference to a constant"
  in
  let consts = [ force_const C.up_ren; ops.ops_conc.up_subst ] in
  Hints.add_hints ~locality [ "ssimpl_unfold" ]
    (HintsUnfoldEntry (List.map (fun c -> Evaluable.EvalConstRef c) consts))

(** Main entry point for the plugin: generate the term inductive as well as
  level zero terms, operations, and lemmas. *)
let generate ~naming ~locality ~variable (psign : psignature) : unit =
  (* Check the pre-signature. *)
  let sign = monad_run @@ check_psignature ~naming ~varname:variable psign in
  (* Generate the term inductive. *)
  let term = monad_run @@ build_term sign in
  (* Generate the operations. *)
  let ops = generate_operations ~locality sign term in
  (* Register [sunfold] hints. *)
  register_sunfold_hints ~locality sign ops;
  (* Declare the [ConcreteSyntax] instances. *)
  Gen_ops_cs.generate ~locality sign ops;
  (* Save the operations. *)
  Lib.add_leaf @@ Syntaxes.add_syntax (sign, ops)

(******************************************************************************)
(** *** Expose Ltac2 simplification tactics. *)
(******************************************************************************)

(** [define_ltac2 name body] declares an Ltac2 tactic named [name], with type
  [constr -> r], which is implemented by [body].
  Accessible with [Ltac2 @external]. *)
let define_ltac2 (name : string) (r : 'r Ltac2_plugin.Tac2ffi.repr) body =
  let open Ltac2_plugin in
  let open Tac2externals in
  let open Tac2ffi in
  define
    Tac2expr.{ mltac_plugin = "rocq-sulfur.plugin"; mltac_tactic = name }
    (constr @-> tac r)
    body

(** [on_syntax body t] runs [body] with the syntax of [t]. *)
let on_syntax body t =
  Proofview.Goal.enter_one @@ fun g ->
  let env = Proofview.Goal.env g in
  let sigma = Proofview.Goal.sigma g in
  let sign, ops = Syntaxes.of_term env sigma t in
  body sign ops t

let () =
  let open Ltac2_plugin.Tac2ffi in
  define_ltac2 "simpl_term_zero" (pair constr constr)
    (on_syntax Simplification.simpl_term_zero) ;
  define_ltac2 "simpl_subst_zero" (pair constr constr)
    (on_syntax Simplification.simpl_subst_zero) ;
  define_ltac2 "is_sulfur_redex" bool Simplification.is_sulfur_redex
