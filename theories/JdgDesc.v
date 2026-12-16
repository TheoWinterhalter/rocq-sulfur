(** Judgment description

  The purpose is to describe a family of judgments that can be turned into
  a judgment signature.
  A description is the output of the [Sulfur Judgment] command and thus refers
  to concrete syntax rather than only the syntax signature like judgment
  signatures.
  This justifies this intermediary module.

*)

From Stdlib Require Import Utf8 String.
From Sulfur Require Import Prelude Sig Renamings.
From Sulfur Require Import ParamSyntax Judgments ConcreteSyntax.
From Sulfur Require Import JdgShape.
From SulfurUtils Require Import Functor Copies.

Set Default Goal Selector "!".

(** Judgments, declarations, built on shapes, and variable rules *)

Definition var_pred decl jdg :=
  ∀ X, X → (tuple decl X → tuple jdg X → Prop) → Prop.

Definition var_law {decl jdg} (P : var_pred decl jdg) :=
  ∀ X x K, (∀ d j, (∀ K', P X x K' → K' d j) → K d j) → P X x K.

Record var_desc (decl jdg : shape) := vdesc {
  v_pred : var_pred decl jdg ;
  v_law : var_law v_pred
}.

Arguments v_pred {decl jdg} v {X}.
Arguments v_law {decl jdg}.

Definition v_rel {decl jdg} (v : var_desc decl jdg) {X} d (x : X) j :=
  ∀ K, v_pred v x K → K d j.

Lemma v_pred_rel {decl jdg} (v : var_desc decl jdg) X (x : X) K :
  v_pred v x K ↔ ∀ d j, v_rel v d x j → K d j.
Proof.
  split.
  - intros h d j hr. apply hr. assumption.
  - eapply v_law.
Qed.

Definition v_natural {decl jdg} (v : var_desc decl jdg) :=
  ∀ X Y (f : X → Y) x K,
    v_pred v (f x) K →
    v_pred v x (λ d j, K (tuple_map decl f d) (tuple_map jdg f j)).

Definition v_reflect {decl jdg} (v : var_desc decl jdg) :=
  ∀ X Y (f : X → Y) x K,
    injective f →
    under_tuple (λ d,
      v_pred v x (λ d' j,
        eq_tuple_k d' d (K (tuple_map decl f d) (tuple_map jdg f j))
      ) →
      v_pred v (f x) (λ d' j, eq_tuple_k d' (tuple_map decl f d) (K d' j))
    ).

Definition v_reflect_alt {decl jdg} (v : var_desc decl jdg) :=
  ∀ X Y (f : X → Y) x d K,
    injective f →
    v_pred v x (λ d' j,
      d' = d → K (tuple_map decl f d) (tuple_map jdg f j)
    ) →
    v_pred v (f x) (λ d' j, d' = tuple_map decl f d → K d' j).

Lemma v_pred_iff {jdg decl X} (v : var_desc decl jdg) (x : X) K K' :
  (∀ d j, K d j ↔ K' d j) →
  v_pred v x K ↔ v_pred v x K'.
Proof.
  intros h.
  rewrite 2!v_pred_rel.
  apply forall_iff. intros d.
  apply forall_iff. intros j.
  apply impl_iff. 1: reflexivity.
  auto.
Qed.

Lemma v_reflect_iff decl jdg (v : var_desc decl jdg) :
  v_reflect v ↔ v_reflect_alt v.
Proof.
  unfold v_reflect, v_reflect_alt.
  apply forall_iff. intros X.
  apply forall_iff. intros Y.
  apply forall_iff. intros f.
  apply forall_iff. intros x.
  symmetry. rewrite forall_swap_iff.
  apply forall_iff. intros K.
  rewrite forall_swap_iff.
  apply forall_iff. intros hf.
  rewrite under_tuple_iff.
  apply forall_iff. intros d.
  apply impl_iff.
  all: apply v_pred_iff.
  all: intros d' j.
  all: rewrite eq_tuple_k_iff. all: reflexivity.
Qed.

Lemma v_rel_nat {decl jdg} (v : var_desc decl jdg) X Y (f : X → Y) d x j :
  v_natural v →
  v_rel v d x j →
  v_rel v (tuple_map decl f d) (f x) (tuple_map jdg f j).
Proof.
  intros hv h K hK. apply h. apply hv. assumption.
Qed.

Lemma v_rel_refl {decl jdg} {v : var_desc decl jdg} {X Y} {f : X → Y} {d x j} :
  v_reflect v →
  injective f →
  v_rel v (tuple_map decl f d) (f x) j →
  ∃ j', v_rel v d x j' ∧ j = tuple_map jdg f j'.
Proof.
  intros hv hf h.
  rewrite v_reflect_iff in hv.
  red in h.
  refine (h (λ d' j, d' = tuple_map decl f d → _) _ eq_refl).
  apply hv. 1: assumption.
  rewrite v_pred_rel. intros d' j' hr ->.
  exists j'. split. 1: assumption.
  reflexivity.
Qed.

Record jshape (decl : shape) := jshape_of {
  js_jdg : shape ;
  js_var : list (var_desc decl js_jdg)
}.

Arguments js_jdg {decl}.
Arguments js_var {decl}.

Class Shapes := shapes {
  sh_decl : shape ;
  sh_jdgs : list (jshape sh_decl)
}.

#[local]
Abbreviation ctx T := (list (tuple sh_decl T)).

#[local]
Abbreviation dmap f := (tuple_map sh_decl f).

#[local]
Abbreviation cmap f := (List.map (dmap f)).

Section Shaped.

  Context {sh : Shapes}.

  (** The judgments of the block *)
  Definition Idx := fin (List.length sh_jdgs).

  Definition sh_vec := vec_of_list sh_jdgs.
  Definition sh_at (i : Idx) := vec_nth sh_vec i.
  Definition sh_jdg (i : Idx) := js_jdg (sh_at i).
  Definition sh_var (i : Idx) := js_var (sh_at i).

  Lemma sh_at_in i :
    In (sh_at i) sh_jdgs.
  Proof.
    pose proof (in_vec_nth sh_vec i) as h.
    unfold sh_vec in h. rewrite list_vec_inv in h.
    exact h.
  Qed.

  (** Type of the concrete judgment [i] *)
  Definition jdg_type (T : Type) (i : Idx) : Type :=
    ctx T → cfun (X := T) (sh_jdg i) Prop.

  (** The concrete judgments packed together *)
  Definition jdg_types T :=
    hvec (λ js, ctx T → cfun (X := T) (js_jdg js) Prop) sh_vec.

  Definition jdg_at {T} (R : jdg_types T) : ∀ i, jdg_type T i :=
    hvec_nth _ sh_vec R.

End Shaped.

#[local]
Abbreviation jmap f := (tuple_map (sh_jdg _) f).

(** Judgment description over a signature *)

Section Desc.

  Context {sig : signature}.

  (** The type of concrete terms mentioned by predicate premises *)
  Context {T : Type}.

  (** The shape of the judgment *)
  Context {sh : Shapes}.

  (** Meta-judgments (built from the shape of judgment [i]) *)
  Definition mjdgd (i : Idx) sc : Type :=
    tuple (sh_jdg i) (mexpr Kt sc).

  (** Rule parameter: a meta-variable of arity [n] or a true parameter *)
  Inductive rule_param :=
  | rp_term (n : nat)
  | rp_param (A : Type).

  (** Conjunction of true parameters *)
  Fixpoint params ps : Type :=
    match ps with
    | [] => unit
    | rp_term _ :: ps => params ps
    | rp_param A :: ps => A * params ps
    end.

  Fixpoint nterms ps : nat :=
    match ps with
    | [] => 0
    | rp_term _ :: ps => S (nterms ps)
    | rp_param _ :: ps => nterms ps
    end.

  (* Arity of the [k]-th meta-variable *)
  Fixpoint arity ps (k : mvar) : nat :=
    match ps with
    | [] => 0
    | rp_term n :: ps =>
      match k with
      | 0 => n
      | S k => arity ps k
      end
    | rp_param _ :: ps => arity ps k
    end.

  (** Contexts of meta-declarations *)
  Definition hctx n := mctx (tuple sh_decl) 0 n.

  (** Premise description:
    - a judgment under an extension;
    - or a predicate over the context and values of the meta-variables
  *)
  Inductive premise_desc :=
  | pd_jdg i {n} (Δ : hctx n) (j : mjdgd i n)
  | pd_pred n (P : nary n T (ctx T → Prop)).

  Record rule_desc (js : jshape sh_decl) := {
    rd_name : string ;
    rd_params : list rule_param ;
    rd_premises : params rd_params → list premise_desc ;
    rd_conclusion : params rd_params → tuple (js_jdg js) (mexpr Kt 0)
  }.

  Definition jdg_desc :=
    hvec (λ js, list (rule_desc js)) sh_vec.

  Definition desc_rules (d : jdg_desc) (i : Idx) : list (rule_desc (sh_at i)) :=
    hvec_nth _ sh_vec d i.

End Desc.

Arguments rd_name {sig T sh js}.
Arguments rd_params {sig T sh js}.
Arguments rd_premises {sig T sh js}.
Arguments rd_conclusion {sig T sh js}.

Abbreviation rd_arity rd := (arity rd.(rd_params)).
Abbreviation rd_nterms rd := (nterms rd.(rd_params)).

(** List of values of meta-variables *)

Section Val.

  Context {sig : signature} {T} {CS : ConcreteSyntax sig T}.

  Definition dummy : T :=
    cvar 0.

  Definition nvar (vs : list T) :=
    λ i, lnth i vs dummy.

  Definition ev_vs ar m (me : menv) : list T :=
    map (λ k, ceval (me k (ar k))) (seq 0 m).

  Lemma ev_vs_length ar m me :
    List.length (ev_vs ar m me) = m.
  Proof.
    unfold ev_vs.
    rewrite length_map, length_seq.
    reflexivity.
  Qed.

  Definition ev_vals ar m me :=
    nvar (ev_vs ar m me).

End Val.

(** Judgment signature from a description *)

#[local] Instance Sig_IDecl {sh : Shapes} : IDecl :=
  tuple sh_decl.

#[local] Instance Sig_IJdg {sh : Shapes} : IJdg Idx :=
  λ i, tuple (sh_jdg i).

Section ToSig.

  Context {sig T} {CS : ConcreteSyntax sig T}.
  Context {sh : Shapes}.

  Definition to_premise {i} ar m (pd : premise_desc (T := T)) : premise i :=
    match pd with
    | pd_jdg ix Δ j => prem_ind (i := i) ix Δ j
    | pd_pred n P =>
      prem_pred i (λ Γ me, napply (ev_vals ar m me) _ 0 P (cmap ceval Γ))
    end.

  Definition to_rule {i} (rd : rule_desc (sh_at i)) : rule i := {|
    param := params rd.(rd_params) ;
    premises :=
      λ x, map (to_premise (rd_arity rd) (rd_nterms rd)) (rd.(rd_premises) x) ;
    conclusion := rd.(rd_conclusion)
  |}.

  (* Somehow, universe issues prevent using List.map directly *)
  Fixpoint to_rules {i} (rs : list (rule_desc (sh_at i))) : list (rule i) :=
    match rs with
    | [] => []
    | rd :: rs => to_rule rd :: to_rules rs
    end.

  Definition to_jdg_sig (d : jdg_desc) : jdg_sig := {|
    rules := λ i, to_rules (i := i) (desc_rules d i)
  |}.

  Lemma in_to_rules i rd rs :
    In rd rs →
    In (to_rule rd) (to_rules (i := i) rs).
  Proof.
    induction rs as [| rd' rs ih]. 1: contradiction.
    intros [-> | h]. all: cbn. all: auto.
  Qed.

  Lemma in_to_rules_inv i r rs :
    In r (to_rules (i := i) rs) →
    ∃ rd, In rd rs ∧ r = to_rule rd.
  Proof.
    induction rs as [| rd rs ih]. 1: contradiction.
    intros [<- | h]. all: cbn.
    - exists rd. auto.
    - destruct (ih h) as (rd' & hin & e). exists rd'. auto.
  Qed.

End ToSig.

(** Higher-order presentation of rules

  Meta-variables are abstracted as functions.

*)

Section HOAS.

  Context {sig : signature} {T : Type} {sh : Shapes}.

  (* Term in any scope *)
  Definition hterm := ∀ s, mexpr Kt s.

  (* [n]-ary [hterm] *)
  Definition hterm_n n :=
    nary n hterm hterm.

  Fixpoint hmvar_aux (k : mvar) n (l : list hterm) : hterm_n n :=
    match n with
    | 0 => λ s, M_mvar s k (lmap (λ t, t s) l)
    | S n => λ x, hmvar_aux k n (x :: l)
    end.

  (* Meta-variable [k], arity [n] *)
  Definition hmvar (k : mvar) n : hterm_n n :=
    hmvar_aux k n [].

  Fixpoint harg (a : arg_ty) :=
    match a with
    | AT_base b => eval_base b
    | AT_term => hterm
    | AT_bind a => hterm → harg a
    end.

  Fixpoint curry (l : list arg_ty) :=
    match l with
    | [] => hterm
    | a :: l => harg a → curry l
    end.

  (** [hvar_idx d s] is [Some (s - S d)] when [d < s]: the index, at scope
    [s], of the variable bound at depth [d]. By recursion rather than
    [Nat.sub], which the plugin keeps folded (see [csub]).
  *)
  Fixpoint hvar_idx (d s : nat) : option nat :=
    match s with
    | 0 => None
    | S s =>
      match d with
      | 0 => Some s
      | S d => hvar_idx d s
      end
    end.

  Lemma hvar_idx_lt {d s i} :
    hvar_idx d s = Some i →
    i < s.
  Proof.
    induction d as [| d ih] in s, i |- *.
    all: destruct s as [| s]. all: cbn. all: intro h.
    all: try discriminate.
    - injection h as <-. lia.
    - apply ih in h. lia.
  Qed.

  Definition hdummy {s} : mexpr Kt s :=
    M_mvar s 0 [].

  (** The variable bound at depth [d], as a term: index [s - S d] at any
    scope [s > d], a dummy below (well-scoped HOAS never gets there).
    A binder entered at scope [s] binds the variable of depth [s].
  *)
  Definition hvar (d : nat) : hterm :=
    λ s,
      match hvar_idx d s as o return hvar_idx d s = o → mexpr Kt s with
      | Some i => λ h, M_var s i (hvar_idx_lt h)
      | None => λ _, hdummy
      end eq_refl.

  Fixpoint harg_inst s (a : arg_ty) : harg a → mexpr (Ka a) s :=
    match a with
    | AT_base b => λ x, M_abase _ _ x
    | AT_term => λ t, M_aterm _ (t s)
    | AT_bind a => λ b, M_abind _ (harg_inst _ a (b (hvar s)))
    end.

  Fixpoint hctor_aux (l : list arg_ty) : ((∀ s, mexpr (Kal l) s) → hterm) → curry l :=
    match l with
    | [] => λ f, f (λ s, M_al_nil _)
    | a :: l =>
      λ f x, hctor_aux l (λ al, f (λ s, M_al_cons _ (harg_inst _ _ x) (al s)))
    end.

  (* Constructor applied to its arguments *)
  Definition hctor (c : ctor) : curry (ctor_type c) :=
    hctor_aux _ (λ f s, M_ctor _ c (f s)).

  Definition rp_ty p :=
    match p with
    | rp_term n => hterm_n n
    | rp_param A => A
    end.

  Fixpoint hfun ps R :=
    match ps with
    | [] => R
    | p :: ps => rp_ty p → hfun ps R
    end.

  (* Apply an [hfun] to meta-variables starting from [k] *)
  Fixpoint happly {R} ps (k : mvar) : hfun ps R → params ps → R :=
    match ps with
    | [] => λ x _, x
    | rp_term n :: ps => λ f, happly ps (S k) (f (hmvar k n))
    | rp_param A :: ps => λ f x, happly ps k (f (pfst x)) (psnd x)
    end.

  Definition hjdg_ty i : Type :=
    tuple (sh_jdg i) hterm.

  Definition hdecl : Type :=
    tuple sh_decl hterm.

  Definition hjdg {i} : cfun (sh_jdg i) (hjdg_ty i) :=
    JdgShape.curry idfun.

  Definition hprem :=
    ∀ s, hctx s → premise_desc (T := T).

  Definition hjp {i} (j : hjdg_ty i) : hprem :=
    λ s Δ, pd_jdg i Δ (jmap (λ t, t s) j).

  Definition hext (d : hdecl) (P : hterm → hprem) : hprem :=
    λ s Δ, P (hvar s) (S s) (mcons (dmap (λ t, t (s +' 0)) d) Δ).

  Definition hpred n (P : nary n T (ctx T → Prop)) : hprem :=
    λ _ _, pd_pred n P.

  Definition hrule {i} name ps (pr_cl : hfun ps (list hprem * hjdg_ty i))
  : rule_desc (sh_at i) := {|
    rd_name := name ;
    rd_params := ps ;
    rd_premises := λ x, lmap (λ p, p 0 mnil) (pfst (happly ps 0 pr_cl x)) ;
    rd_conclusion := λ x, jmap (λ t, t 0) (psnd (happly ps 0 pr_cl x))
  |}.

End HOAS.

Coercion hjp : hjdg_ty >-> hprem.

(** Instantiate mexpr to concrete syntax *)

Section Inst.

  Context {sig : signature} {T : Type} {CS : ConcreteSyntax sig T}.
  Context {sh : Shapes}.

  Context (ι : mvar → T).

  (* Fast path: do not substitute by the identity.

    We thus detect whether [σ] is [ var i ; … ; var (i + n - 1) ].

  *)
  Fixpoint is_id {s} n i (σ : list (mexpr Kt s)) : bool :=
    match n, σ with
    | 0, [] => true
    | S n, M_var _ j _ :: σ => (i =?' j) &&' is_id n (S i) σ
    | _, _ => false
    end.

  (* Turn a list into a substitution, lifting outside by [s]

    Note: The plugin keeps "-" opaque to avoid pollution.

  *)
  Definition csub s (σ : list T) (i : nat) : T :=
    lnth i σ (cvar (s +' (i - llength σ))).

  (* [s] shifts; [rshift] itself when [s = 1] *)
  Fixpoint rshifts (s : nat) : ren :=
    match s with
    | 0 => rid
    | S s =>
      match s with
      | 0 => rshift
      | S _ => rcomp (rshifts s) rshift
      end
    end.

  Fixpoint cinst {k s} (e : mexpr k s) {struct e} : ckind T k :=
    match e with
    | M_var _ i h => cvar i
    | M_ctor _ c args => cctor c (cinst args)
    | M_al_nil _ => tt
    | M_al_cons _ ty tys => (cinst ty, cinst tys)
    | M_abase _ b x => x
    | M_aterm _ t => cinst t
    | M_abind _ a => cinst a
    | M_mvar s k σ =>
      if is_id s 0 σ then ι k
      else
        match σ with
        | [] => crename (rshifts s) (ι k)
        | _ => csubstitute (csub s (lmap cinst σ)) (ι k)
        end
    end.

  Fixpoint cinst_ctx {n} (Δ : hctx n) : ctx T :=
    match Δ with
    | mnil => []
    | mcons d Δ => dmap cinst d :: cinst_ctx Δ
    end.

End Inst.

(** Lifting a concrete substitution under [k] binders, as [up_substs] *)

Section Up.

  Context {sig : signature} {T : Type} {CS : ConcreteSyntax sig T}.

  Definition cup_subst (σ : nat → T) (i : nat) : T :=
    match i with
    | 0 => cvar 0
    | S i => crename rshift (σ i)
    end.

  Fixpoint cups_subst k (σ : nat → T) : nat → T :=
    match k with
    | 0 => σ
    | S k => cup_subst (cups_subst k σ)
    end.

End Up.

(** Computing the types of concrete constructors *)

Section ConcreteJdg.

  Context {sig T} {CS : ConcreteSyntax sig T}.
  Context {sh : Shapes}.

  (* The concrete judgments being defined *)
  Context (J : ∀ i, jdg_type T i).

  Definition conc_jdg {i s} (Γ : ctx T) (ι : mvar → T) (j : mjdgd i s) : Prop :=
    capply (J i Γ) (jmap (cinst ι) j).

  Definition conc_prem (Γ : ctx T) (ι : mvar → T) (pd : premise_desc) :=
    match pd with
    | pd_jdg i Δ j => conc_jdg (cinst_ctx ι Δ ++' Γ) ι j
    | pd_pred n P => napply ι n 0 P Γ
    end.

  (** [∀ x1 ... xn, K [x1; ...; xn]]. *)
  Fixpoint under ps (ms : list T) : (list T → params ps → Prop) → Prop :=
    match ps with
    | [] => λ K, K (lrev ms) tt
    | rp_term _ :: ps => λ K, ∀ x, under ps (x :: ms) K
    | rp_param A :: ps => λ K, ∀ (a : A), under ps ms (λ l p, K l (a, p))
    end.

  Definition rule_desc_type {i} (rd : rule_desc (sh_at i)) (Γ : ctx T) : Prop :=
    under rd.(rd_params) [] (λ vs x,
      lfold_right
        (λ P Q, P → Q)
        (conc_jdg Γ (nvar vs) (rd.(rd_conclusion) x))
        (lmap (conc_prem Γ (nvar vs)) (rd.(rd_premises) x))
    ).

  Definition rule_type {i} (rd : rule_desc (sh_at i)) : Prop :=
    ∀ Γ, rule_desc_type rd Γ.

  (* Lookup declarations in a context, shifted by [f] *)
  Inductive cinctx {D} (f : D → D) : list D → nat → D → Prop :=
  | cin_head d Γ : cinctx f (d :: Γ) 0 (f d)
  | cin_tail d d' Γ n : cinctx f Γ n d → cinctx f (d' :: Γ) (S n) (f d).

  (* A useful lemma for users (not used for the plugin) *)
  Lemma cinctx_nth_error {D} (f : D → D) Γ n d :
    cinctx f Γ n d ↔
    ∃ d', nth_error Γ n = Some d' ∧ d = Nat.iter (S n) f d'.
  Proof.
    split.
    - induction 1 as [d Γ | d d1 Γ n h (d2 & e & ->)].
      + exists d. auto.
      + exists d2. auto.
    - intros (d' & e & ->).
      induction Γ as [| d1 Γ ih] in n, e |- *. 1: destruct n ; discriminate.
      destruct n as [| n]. all: cbn in e.
      + injection e as ->. apply cin_head.
      + change (Nat.iter (S (S n)) f d') with (f (Nat.iter (S n) f d')).
        apply cin_tail. auto.
  Qed.

  (** Variable rule [vr] for judgment [i] *)
  Definition var_rule_type i vr :=
    ∀ Γ n,
      v_pred vr (cvar n) (λ d j,
        cinctx (dmap (crename rshift)) Γ n d →
        capply (J i Γ) j
      ).

  (** All variable rules for [i] *)
  Definition var_rules_type i :=
    Forall_rec (var_rule_type i) (sh_var i).

  (* The variable rules of every judgment, as the command proves them *)
  Definition var_rules :=
    Forall_rec var_rules_type (fin_all _).

  Lemma var_rules_all i vr :
    var_rules →
    In vr (sh_var i) →
    var_rule_type i vr.
  Proof.
    intros h hin.
    eapply Forall_rec_fin_all with (i := i) in h.
    unfold var_rules_type in h.
    rewrite Forall_rec_iff, Forall_forall in h.
    auto.
  Qed.

  Lemma under_iff ps ms K :
    (∀ vs x, List.length vs = nterms ps → K (rev ms ++ vs) x) ↔ under ps ms K.
  Proof.
    split.
    - intros h.
      induction ps as [| [| A] ps ih] in ms, K, h |- *.
      + cbn.
        specialize h with (vs := []) (x := tt) (1 := eq_refl).
        rewrite app_nil_r in h. assumption.
      + cbn. intros x.
        apply ih. intros vs y hvs.
        cbn. rewrite <- app_assoc. cbn. apply h.
        cbn. lia.
      + cbn. intros a.
        apply ih. intros vs x e.
        apply h. cbn. assumption.
    - intros h vs x hl.
      induction ps as [| [| A] ps ih] in x, ms, K, h, vs, hl |- *.
      + cbn in h. destruct x.
        destruct vs. 2: discriminate.
        rewrite app_nil_r. assumption.
      + cbn in h.
        destruct vs as [| v vs]. 1: discriminate.
        cbn in hl. injection hl as e.
        specialize (h v). eapply ih in h. 2: eassumption.
        cbn in h. rewrite <- app_assoc in h. eassumption.
      + cbn in h, x.
        destruct x as [a x]. specialize (h a).
        cbn in hl.
        eapply ih in h. 2: eassumption.
        eassumption.
  Qed.

  (** Naturality conditions (for variable rules)

    We use a small optimisation to avoid having trivial conjucts.

  *)

  Definition has_vars (js : jshape sh_decl) : bool :=
    match js_var js with [] => false | _ => true end.

  Definition on_all_vrs (P : ∀ jdg, var_desc sh_decl jdg → Prop) :=
    Forall_rec
      (λ js, Forall_rec (P (js_jdg js)) (js_var js))
      (lfilter has_vars sh_jdgs).

  Lemma on_all_vrs_iff P :
    on_all_vrs P ↔ Forall (λ js, Forall (P (js_jdg js)) (js_var js)) sh_jdgs.
  Proof.
    unfold on_all_vrs. rewrite Forall_rec_iff.
    rewrite Forall_filter.
    apply Forall_ext. intros js.
    rewrite Forall_rec_iff.
    unfold has_vars. destruct (js_var js).
    - rewrite !Forall_nil_iff. firstorder.
    - firstorder.
  Qed.

  Lemma on_all_vrs_in P i vr :
    on_all_vrs P →
    In vr (sh_var i) →
    P _ vr.
  Proof.
    intros h hin.
    rewrite on_all_vrs_iff in h.
    rewrite Forall_forall in h.
    specialize h with (1 := sh_at_in i).
    rewrite Forall_forall in h.
    eauto.
  Qed.

  Definition natural_desc :=
    on_all_vrs (@v_natural sh_decl).

  Definition reflect_desc :=
    on_all_vrs (@v_reflect sh_decl).

End ConcreteJdg.

(** Induction principle for a concrete judgment *)

Section Ind.

  Context {sig T} {CS : ConcreteSyntax sig T}.
  Context {sh : Shapes}.
  Context (desc : jdg_desc (T := T)).
  Context (J : ∀ i, jdg_type T i).

  (* Induction hyopthesis only for [pd_jdg] *)
  Definition ind_prem P Γ ι pd K : Prop :=
    match pd with
    | pd_jdg _ _ _ => conc_prem J Γ ι pd → conc_prem P Γ ι pd → K
    | pd_pred _ _ => conc_prem J Γ ι pd → K
    end.

  (* Like [rule_desc_type] but collecting induction hypotheses *)
  Definition rule_ind_case {i} P (rd : rule_desc (sh_at i)) (Γ : ctx T) : Prop :=
    under rd.(rd_params) [] (λ vs x,
      lfold_right
        (ind_prem P Γ (nvar vs))
        (conc_jdg P Γ (nvar vs) (rd.(rd_conclusion) x))
        (rd.(rd_premises) x)
    ).

  Definition ind_type :=
    ∀ (P : ∀ i, jdg_type T i),
      lfold_right
        (λ i K,
          lfold_right
            (λ vr K, var_rule_type P i vr → K)
            (lfold_right
              (λ rd K, (∀ Γ, rule_ind_case P rd Γ) → K)
              K
              (desc_rules desc i)
            )
            (sh_var i)
        )
        (Forall_rec
          (λ i, ∀ Γ,
            under_tuple (λ j,
              capply (J i Γ) j → capply (P i Γ) j
            )
          )
          (fin_all _)
        )
        (fin_all _).

End Ind.

(** Deriving theorems for concrete syntax and judgments *)

Section ConcreteFacts.

  Context {sig T} {CS : ConcreteSyntax sig T} {sh : Shapes}.
  Context (desc : jdg_desc (T := T)).
  Context (hnat : natural_desc) (hrefl : reflect_desc).

  #[local] Instance Sig_FMapDecl : FMap declF :=
    FMap_tuple _.

  #[local] Instance Sig_FMapJdg : ∀ i : Idx, FMap (jdgF i) :=
    λ _, FMap_tuple _.

  #[local] Instance Sig_FuncDecl : Eq1Functor declF :=
    Eq1Functor_tuple _.

  #[local] Instance Sig_FuncJdg : ∀ i : Idx, Eq1Functor (jdgF i) :=
    λ _, Eq1Functor_tuple _.

  #[local] Instance Sig_IVarJdg : IVarJdg Idx :=
    λ i X d x j, ∃ vr, In vr (sh_var i) ∧ v_rel vr d x j.

  #[local] Instance Sig_NatVar : NatVarJdg.
  Proof.
    constructor.
    - intros i X Y f d x j (vr & hvr & ej).
      exists vr. split. 1: assumption.
      apply v_rel_nat. 2: assumption.
      eapply on_all_vrs_in. all: eassumption.
    - intros i X Y f d x j hf (vr & hvr & hj).
      apply v_rel_refl in hj as (j' & hj' & ->). 3: assumption.
      2:{ eapply on_all_vrs_in. all: eassumption. }
      exists j'. split. 1: reflexivity.
      exists vr. intuition auto.
  Qed.

  (* Soundness of rules *)

  Definition ctx_rf (Γ : ctx T) :=
    cmap creify Γ.

  Definition Pf i Γ j :=
    proof (jsig := to_jdg_sig desc) i (ctx_rf Γ) (jmap creify j).

  Definition J i : jdg_type T i :=
    λ Γ, JdgShape.curry (Pf i Γ).

  Context {CL : ConcreteSyntaxLaws CS}.

  (** Well-formed meta expression

    Meta-variables [k] below [m], applied to a substitution of arity [ar k].

  *)
  Section WExpr.

    Context (ar : mvar → nat) (m : nat).

    Fixpoint wf_mexpr {k s} (e : mexpr k s) {struct e} : bool :=
      match e with
      | M_var _ _ _ => true
      | M_ctor _ _ al => wf_mexpr al
      | M_al_nil _ => true
      | M_al_cons _ a al => wf_mexpr a && wf_mexpr al
      | M_abase _ _ _ => true
      | M_aterm _ t => wf_mexpr t
      | M_abind _ a => wf_mexpr a
      | M_mvar s k σ =>
        (k <? m) && (List.length σ =? ar k) && forallb wf_mexpr σ
      end.

  End WExpr.

  (* The substitution [inst me (M_mvar s k σ)] applies *)
  Definition inst_sub {s'} s (σ : list (mexpr Kt s')) me i : expr Kt :=
    match nth_error (map (inst me) σ) i with
    | Some t => t
    | None => E_var (i - List.length σ + s)
    end.

  Lemma inst_sub_S s' s t σ me i :
    inst_sub (s' := s') s (t :: σ) me (S i) =
    inst_sub s σ me i.
  Proof.
    reflexivity.
  Qed.

  Derive Signature for mexpr.

  Lemma is_id_sub s n i (σ : list (mexpr Kt s)) me j :
    is_id n i σ = true →
    s = i + n →
    inst_sub s σ me j = E_var (i + j).
  Proof.
    intros h e.
    induction σ as [| t σ ih] in n, i, j, h, e |- *.
    - destruct n. 2: discriminate.
      unfold inst_sub. destruct j. all: cbn. all: f_equal. all: lia.
    - destruct n as [| n]. 1: discriminate.
      depelim t. all: try discriminate.
      cbn in h. rewrite andb_true_iff in h. destruct h as [hi h].
      rewrite PeanoNat.Nat.eqb_eq in hi. symmetry in hi. subst.
      destruct j as [| j].
      + cbn. f_equal. lia.
      + rewrite inst_sub_S. erewrite ih. 2: eassumption. 2: lia.
        f_equal. lia.
  Qed.

  Lemma rf_substitute σ t :
    creify (csubstitute σ t) = substitute (λ i, creify (σ i)) (creify t).
  Proof.
    erewrite <- rf_ev.
    rewrite ev_substitute, ev_rf. f_equal.
    apply csubstitute_ext. intro i. rewrite ev_rf. reflexivity.
  Qed.

  Lemma rshifts_add s i :
    rshifts s i = s + i.
  Proof.
    induction s as [| s ih] in i |- *.
    - reflexivity.
    - destruct s as [| s].
      + reflexivity.
      + cbn. unfold rcomp, rshift. rewrite ih. reflexivity.
  Qed.

  Lemma rf_csub ι s (σ : list (mexpr Kt s)) me i :
    Forall (λ t, creify (cinst ι t) = inst me t) σ →
    creify (csub s (map (cinst ι) σ) i) = inst_sub s σ me i.
  Proof.
    intros h.
    induction h as [| t σ ht hσ ih] in i |- *.
    - unfold inst_sub. destruct i.
      all: cbn. all: rewrite nadd_add.
      all: rewrite rf_var. all: f_equal. all: lia.
    - destruct i as [| i].
      + assumption.
      + rewrite inst_sub_S. apply ih.
  Qed.

  Lemma rf_cinst ι k s (e : mexpr k s) :
    rfk creify k (cinst ι e) = inst (λ k _, creify (ι k)) e.
  Proof.
    revert k s e.
    apply (
      mexpr_ind (λ k s e,
        rfk creify k (cinst ι e) = inst (λ k _, creify (ι k)) e
      )
    ).
    - intros. apply rf_var.
    - intros. cbn. rewrite rf_cctor. f_equal. auto.
    - intros. reflexivity.
    - intros s ty tys a al ha hal.
      cbn. f_equal. all: eauto.
    - reflexivity.
    - cbn. intros s t ht. rewrite ht. all: eauto.
    - cbn. intros s ty a hty. rewrite hty. all: eauto.
    - intros s k σ hσ.
      cbn. destruct is_id eqn:e.
      + symmetry. etransitivity. 2: apply subst_sid.
        apply substitute_proper. 2: reflexivity.
        intros i.
        eapply is_id_sub with (j := i) in e. 2: reflexivity.
        eassumption.
      + destruct σ as [| t σ].
        * rewrite rf_rename, ren_is_subst.
          apply substitute_proper. 2: reflexivity.
          intro i. unfold rscomp, ren_to_subst. cbn.
          rewrite rshifts_add. replace (i - 0 + s) with (s + i) by lia.
          destruct i. all: reflexivity.
        * rewrite rf_substitute.
          apply substitute_proper. 2: reflexivity.
          intro i. rewrite lmap_map. apply rf_csub. assumption.
  Qed.

  Lemma rf_cinst_t ι s (e : mexpr Kt s) :
    creify (cinst ι e) = inst (λ k _, creify (ι k)) e.
  Proof.
    apply rf_cinst.
  Qed.

  Lemma rf_cinst_tuple ι l s (j : tuple l (mexpr Kt s)) :
    tuple_map l creify (tuple_map l (cinst ι) j) =
    tuple_map l (inst (λ k _, creify (ι k))) j.
  Proof.
    apply tuple_map_comp_ext.
    intro t. apply rf_cinst_t.
  Qed.

  Lemma rf_cinst_ctx ι n (Δ : hctx n) :
    ctx_rf (cinst_ctx ι Δ) = inst_ctx (λ k _, creify (ι k)) Δ.
  Proof.
    induction Δ as [| n d Δ ih].
    - reflexivity.
    - cbn. unfold fmap, FMap_tuple.
      rewrite rf_cinst_tuple. f_equal. apply ih.
  Qed.

  Lemma rf_shift d :
    dmap creify (dmap (crename rshift) d) =
    dmap (rename rshift) (dmap creify d).
  Proof.
    rewrite 2!tuple_map_comp. apply tuple_map_ext.
    intro t. apply rf_rename.
  Qed.

  Lemma cinctx_inctx Γ n d :
    cinctx (dmap (crename rshift)) Γ n d →
    @inctx sig declF _ (ctx_rf Γ) n (dmap creify d).
  Proof.
    induction 1 as [d Γ | d d' Γ n h ih].
    - cbn. eapply conv_in_d. 1: econstructor.
      rewrite rf_shift. reflexivity.
    - cbn. eapply conv_in_d. 1:{ econstructor. eassumption. }
      rewrite rf_shift. reflexivity.
  Qed.

  Lemma sound_var i vr :
    In vr (sh_var i) →
    var_rule_type J i vr.
  Proof.
    intros hin Γ n.
    rewrite v_pred_rel. intros d j hr h.
    unfold J. rewrite capply_curry.
    unfold Pf.
    eapply tvar.
    - eapply cinctx_inctx. eassumption.
    - exists vr. split. 1: assumption.
      eapply v_rel_nat with (f := creify) in hr.
      2:{ eapply on_all_vrs_in. all: eassumption. }
      rewrite rf_var in hr.
      assumption.
  Qed.

  Definition wf_jdg {i s} ar m (j : mjdgd i s) :=
    tuple_allb (wf_mexpr ar m) j.

  Fixpoint wf_ctx ar m {n} (Δ : hctx n) : bool :=
    match Δ with
    | mnil => true
    | mcons d Δ => tuple_allb (wf_mexpr ar m) d && wf_ctx ar m Δ
    end.

  Definition wf_prem ar m (pd : premise_desc (T := T)) :=
    match pd with
    | pd_jdg _ Δ j => wf_ctx ar m Δ && wf_jdg ar m j
    | pd_pred _ _ => true
    end.

  Definition wf_rule_at {i} (rd : rule_desc (sh_at i)) x :=
    let ar := rd_arity rd in
    let m := rd_nterms rd in
    forallb (wf_prem ar m) (rd.(rd_premises) x) &&
    wf_jdg ar m (rd.(rd_conclusion) x).

  Definition wf_rule {i} rd :=
    ∀ x, wf_rule_at (i := i) rd x = true.

  Definition wf_desc :=
    Forall_rec (λ i, Forall_idx (λ _, wf_rule) (desc_rules desc i)) (fin_all _).

  Lemma wf_desc_rule i rd :
    wf_desc →
    In rd (desc_rules desc i) →
    wf_rule rd.
  Proof.
    intros h hin.
    eapply Forall_rec_fin_all in h.
    apply In_nth_error in hin as [k e].
    eapply Forall_idx_nth in h. 2: exact e.
    assumption.
  Qed.

  Lemma map_nvar_seq (vs : list T) :
    map (nvar vs) (seq 0 (List.length vs)) = vs.
  Proof.
    unfold nvar.
    induction vs as [| v vs ih].
    - reflexivity.
    - cbn. f_equal.
      rewrite <- seq_shift, map_map.
      apply ih.
  Qed.

  Lemma ev_ctx_rf (Γ : ctx T) :
    cmap ceval (ctx_rf Γ) = Γ.
  Proof.
    unfold ctx_rf. rewrite map_map.
    erewrite map_ext. 1: apply map_id.
    intros d. rewrite tuple_map_comp.
    erewrite tuple_map_ext. 1: apply tuple_map_id.
    intros t. apply ev_rf.
  Qed.

  Lemma sound_step i rd Γ :
    In rd (desc_rules desc i) →
    rule_desc_type J rd Γ.
  Proof.
    intros h.
    red. rewrite <- under_iff. intros vs x hvs. cbn.
    rewrite <- fold_impl_iff. intros hF.
    rewrite lmap_map, Forall_map in hF.
    unfold conc_jdg, J.
    rewrite capply_curry. unfold Pf.
    rewrite rf_cinst_tuple.
    eapply conv_proof_j.
    - eapply step
      with (r := to_rule rd) (m := λ k _, creify (nvar vs k)) (x := x).
      + apply in_to_rules. assumption.
      + intros i' n Δ j hin. cbn in hin.
        rewrite in_map_iff in hin. destruct hin as [pd [hp hp']].
        destruct pd as [n' Δ' j' | ]. 2: discriminate.
        noconf hp.
        rewrite Forall_forall in hF. specialize (hF _ hp').
        unfold conc_prem, conc_jdg, J in hF. rewrite capply_curry in hF.
        unfold Pf, ctx_rf in hF.
        rewrite map_app, rf_cinst_ctx in hF.
        rewrite rf_cinst_tuple in hF.
        exact hF.
      + intros P hin. cbn in hin.
        rewrite in_map_iff in hin. destruct hin as [pd [hpd hin]].
        destruct pd as [| n' P']. 1: discriminate.
        noconf hpd.
        rewrite Forall_forall in hF. specialize (hF _ hin).
        unfold conc_prem in hF.
        rewrite ev_ctx_rf. unfold ev_vals, ev_vs.
        erewrite map_ext.
        2:{ intro. rewrite ev_rf. reflexivity. }
        rewrite <- hvs, map_nvar_seq.
        exact hF.
    - reflexivity.
  Qed.

  (** Statements about a concrete judgment *)

  (* Well-formed renamings *)
  Inductive crtyping (Rs : jdg_types T) | (Δ : ctx T) ρ : ctx T → Prop :=
  | crtyping_nil : crtyping Δ ρ []
  | crtyping_cons Γ d :
    crtyping Δ (rcomp rshift ρ) Γ →
    cinctx (dmap (crename rshift)) Δ (ρ 0) (dmap (crename (rcomp rshift ρ)) d) →
    crtyping Δ ρ (d :: Γ).

  Definition rscomp' {A} (r : ren) (s : nat → A) :=
    λ i, s (r i).

  (* [σ] is a well-typed substitution from [Δ] to [Γ] *)
  Inductive cstyping (Rs : jdg_types T) | : ctx T → (nat → T) → ctx T → Prop :=
  | cstyping_nil Δ σ : cstyping Δ σ []
  | cstyping_cons Δ σ Γ d :
      cstyping Δ (rscomp' rshift σ) Γ →
      Forall_rec (λ i,
        Forall_rec (λ vr,
          v_pred vr (σ 0) (λ d' j,
            eq_tuple_k d' (dmap (csubstitute (rscomp' rshift σ)) d) (
              capply (jdg_at Rs i Δ) j
            )
          )
        ) (sh_var i)
      ) (fin_all _) →
      cstyping Δ σ (d :: Γ).

  Section Statements.

    Context (R : ∀ i, jdg_type T i).

    Definition rules_type :=
      Forall_rec (λ i,
        Forall_idx (λ _, rule_type R) (desc_rules desc i)
      ) (fin_all _).

    Lemma rules_type_rule i rd Γ :
      rules_type →
      In rd (desc_rules desc i) →
      rule_desc_type R rd Γ.
    Proof.
      intros h hin.
      eapply Forall_rec_fin_all in h.
      eapply In_nth_error in hin as [k e].
      eapply Forall_idx_nth in h. 2: eassumption.
      apply h.
    Qed.

    Definition sound_jdg :=
      ∀ i Γ, under_tuple (λ j, capply (R i Γ) j → capply (J i Γ) j).

    Definition complete_jdg :=
      ∀ i Γ j,
        proof (jsig := to_jdg_sig desc) i Γ j →
        capply (R i (cmap ceval Γ)) (jmap ceval j).

    (** We prove now prove things about the packed version instead of [R]

      The thing is that [cstyping] is otherwise very ugly to look at because
      [R] is unfolded to a big [match].

    *)
    Context (Rs : jdg_types T).

    Definition preserve_ren_jdg i :=
      ∀ Γ Δ ρ,
        under_tuple (λ j,
          capply (jdg_at Rs i Γ) j →
          crtyping Rs Δ ρ Γ →
          capply (jdg_at Rs i Δ) (jmap (crename ρ) j)
        ).

    Definition preserve_subst_jdg i :=
      ∀ Γ Δ σ,
        under_tuple (λ j,
          capply (jdg_at Rs i Γ) j →
          cstyping Rs Δ σ Γ →
          capply (jdg_at Rs i Δ) (jmap (csubstitute σ) j)
        ).

    (** Obligations for [preserve_subst_jdg]

      Every predicate premise must be stable under well-typed substitutions.

    *)

    Definition subst_vals ar nt (σ : nat → T) (vs : list T) : list T :=
      lmap (λ k, csubstitute (cups_subst (ar k) σ) (nvar vs k)) (lseq 0 nt).

    Definition pred_stable ar nt Γ Δ σ vs (pd : premise_desc (T := T)) :=
      match pd with
      | pd_jdg _ _ _ => True
      | pd_pred n P =>
        napply (nvar vs) n 0 P Γ →
        napply (nvar (subst_vals ar nt σ vs)) n 0 P Δ
      end.

    Fixpoint stable_at ar nt Γ Δ σ vs (l : list (premise_desc (T := T))) i :=
      match l with
      | [] => True
      | pd :: l =>
        match i with
        | 0 => pred_stable ar nt Γ Δ σ vs pd
        | S i => stable_at ar nt Γ Δ σ vs l i
        end
      end.

    Lemma stable_at_nth_error ar nt Γ Δ σ vs l i pd :
      nth_error l i = Some pd →
      stable_at ar nt Γ Δ σ vs l i = pred_stable ar nt Γ Δ σ vs pd.
    Proof.
      induction l as [| pd' l ih] in i |- *.
      - destruct i. all: discriminate.
      - destruct i as [| i].
        + cbn. intro e. injection e as ->. reflexivity.
        + cbn. apply ih.
    Qed.

    (* Obligation for the [k]-th premise of a rule *)
    Definition pred_obl {i} (rd : rule_desc (sh_at i)) k : Prop :=
      let ar := rd_arity rd in
      let nt := rd_nterms rd in
      under rd.(rd_params) [] (λ vs x,
        ∀ Γ Δ σ,
          cstyping Rs Δ σ Γ →
          stable_at ar nt Γ Δ σ vs (rd.(rd_premises) x) k
      ).

    (** Obligation references for the plugin *)
    Inductive ob :=
    | ob_pred (j : Idx) (r i : nat).

    Definition obligation (o : ob) : Prop :=
      match o with
      | ob_pred j r i =>
        match lnth_error (desc_rules desc j) r with
        | Some rd => pred_obl rd i
        | None => True
        end
      end.

    Definition obligations (l : list ob) :=
      Forall_rec obligation l.

    Definition eqb_ob (o o' : ob) :=
      match o, o' with
      | ob_pred j r i, ob_pred j' r' i' =>
        eqb_fin j j' && (r =? r') && (i =? i')
      end.

    Definition ob_mem (o : ob) (l : list ob) :=
      existsb (eqb_ob o) l.

    Definition prem_ok i r k (pd : premise_desc (T := T)) l :=
      match pd with
      | pd_pred _ _ => ob_mem (ob_pred i r k) l
      | pd_jdg i' _ _ => true
      end.

    Fixpoint pos_ok i r k (prems : list (premise_desc (T := T))) l :=
      match prems with
      | [] => true
      | pd :: prems => prem_ok i r k pd l && pos_ok i r (S k) prems l
      end.

    Definition obls_ok_rule i l r (rd : rule_desc (sh_at i)) : Prop :=
      ∀ x, pos_ok i r 0 (rd.(rd_premises) x) l = true.

    Definition obls_ok l : Prop :=
      Forall_rec
        (λ i, Forall_idx (obls_ok_rule i l) (desc_rules desc i))
        (fin_all _).

    Lemma eqb_ob_spec x y :
      eqb_ob x y = true ↔ x = y.
    Proof.
      destruct x, y. cbn.
      rewrite !andb_true_iff. rewrite eqb_fin_eq.
      rewrite !PeanoNat.Nat.eqb_eq.
      intuition congruence.
    Qed.

    Lemma ob_mem_in o l :
      ob_mem o l = true ↔ In o l.
    Proof.
      unfold ob_mem.
      rewrite existsb_exists.
      split.
      - intros (o' & hin & e).
        rewrite eqb_ob_spec in e. subst. assumption.
      - intros hin.
        eexists. intuition eauto.
        rewrite eqb_ob_spec. reflexivity.
    Qed.

    Lemma pos_ok_nth i r k prems l j pd :
      pos_ok i r k prems l = true →
      nth_error prems j = Some pd →
      prem_ok i r (k + j) pd l = true.
    Proof.
      induction prems as [| pd' prems ih] in k, j |- *.
      - destruct j. all: discriminate.
      - cbn. intros h e. rewrite andb_true_iff in h.
        destruct h as [h1 h2].
        destruct j as [| j].
        + injection e as ->. rewrite PeanoNat.Nat.add_0_r. assumption.
        + rewrite <- PeanoNat.Nat.add_succ_comm. eapply ih. all: eassumption.
    Qed.

    Lemma obls_ok_at l j r rd x :
      obls_ok l →
      nth_error (desc_rules desc j) r = Some rd →
      pos_ok j r 0 (rd.(rd_premises) x) l = true.
    Proof.
      intros h e.
      eapply Forall_rec_fin_all in h.
      eapply Forall_idx_nth in h. 2: exact e.
      apply h.
    Qed.

    Lemma prem_ok_at l j r rd x k pd :
      obls_ok l →
      nth_error (desc_rules desc j) r = Some rd →
      nth_error (rd.(rd_premises) x) k = Some pd →
      prem_ok j r k pd l = true.
    Proof.
      intros hok hr hk.
      eapply obls_ok_at in hok. 2: eassumption.
      eapply pos_ok_nth in hok. 2: eassumption.
      assumption.
    Qed.

    Lemma obligations_in o l :
      obligations l →
      In o l →
      obligation o.
    Proof.
      intros h hin.
      unfold obligations in h.
      rewrite Forall_rec_iff, Forall_forall in h.
      eauto.
    Qed.

    Lemma obligation_at l j r rd x k n P :
      obls_ok l →
      obligations l →
      nth_error (desc_rules desc j) r = Some rd →
      nth_error (rd.(rd_premises) x) k = Some (pd_pred n P) →
      pred_obl rd k.
    Proof.
      intros hok ho hr hk.
      eapply prem_ok_at in hok. 2,3: eassumption.
      cbn in hok. rewrite ob_mem_in in hok.
      eapply obligations_in in ho. 2: eassumption.
      cbn in ho. rewrite lnth_error_def in ho. rewrite hr in ho.
      exact ho.
    Qed.

  End Statements.

  (** Proving soundness from induction principle *)

  Lemma fold_cases_elim {X} (C : X → Prop) (B : Prop) (l : list X) :
    Forall C l →
    fold_right (λ x K, C x → K) B l →
    B.
  Proof.
    intros hF h. induction hF as [| x l hx hl ih]. 1: exact h.
    cbn in h. auto.
  Qed.

  Lemma rule_ind_case_of_type {i} R P rd Γ :
    rule_desc_type P rd Γ →
    rule_ind_case (i := i) R P rd Γ.
  Proof.
    unfold rule_desc_type, rule_ind_case.
    rewrite <- !under_iff. intros h vs x hl. specialize (h vs x hl).
    cbn in *.
    induction (rd_premises rd) as [| pd l ih] in h |- *.
    - exact h.
    - cbn in *. destruct pd as [i' n Δ j | n Q].
      + cbn. intros _ hj. apply ih. apply h. exact hj.
      + cbn in *. eauto.
  Qed.

  Lemma ind_cases_elim R P (B : Prop) l :
    (∀ i vr, In vr (sh_var i) → var_rule_type P i vr) →
    (∀ i rd, In rd (desc_rules desc i) → ∀ Γ, rule_ind_case R P rd Γ) →
    lfold_right (λ i K,
      lfold_right
        (λ vr K, var_rule_type P i vr → K)
        (lfold_right
          (λ rd K, (∀ Γ, rule_ind_case R P rd Γ) → K) K
          (desc_rules desc i))
        (sh_var i)
    ) B l →
    B.
  Proof.
    intros hv hr h.
    induction l as [| i l ih] in h |- *.
    - exact h.
    - cbn in h. eapply fold_cases_elim in h.
      2:{ rewrite Forall_forall. eauto. }
      apply ih. eapply fold_cases_elim. 2: exact h.
      rewrite Forall_forall. intros rd hin Γ.
      apply hr. assumption.
  Qed.

  Lemma sound_of_ind R :
    ind_type desc R →
    sound_jdg R.
  Proof.
    intros hind.
    specialize (hind J).
    eapply ind_cases_elim in hind. 2: exact sound_var.
    2:{
      intros i rd hin Γ.
      apply rule_ind_case_of_type. apply sound_step.
      assumption.
    }
    refine (Forall_rec_fin_all _ hind).
  Qed.

  (** Completeness against an abstract "concrete" judgment *)

  Lemma ev_var n : ceval (E_var n) = cvar n.
  Proof.
    rewrite <- rf_var. apply ev_rf.
  Qed.

  Lemma ev_rename r e : ceval (ParamSyntax.rename r e) = crename r (ceval e).
  Proof.
    rewrite <- (rf_ev e) at 1. rewrite <- rf_rename. apply ev_rf.
  Qed.

  Lemma inst_ext_wf ar m (me me' : menv) k s (e : mexpr k s) :
    (∀ k, k < m → me k (ar k) = me' k (ar k)) →
    wf_mexpr ar m e = true →
    inst me e = inst me' e.
  Proof.
    intros hme. revert k s e.
    apply (mexpr_ind (λ k s e, wf_mexpr ar m e = true → inst me e = inst me' e)).
    - intros. reflexivity.
    - intros s c al ih h. cbn in h. cbn. f_equal. auto.
    - intros. reflexivity.
    - intros s ty tys a al ha hal h.
      cbn in h. rewrite andb_true_iff in h. destruct h as [ea eal].
      cbn. f_equal. all: auto.
    - intros. reflexivity.
    - intros s t ih h. cbn in h. cbn. f_equal. auto.
    - intros s ty a ih h. cbn in h. cbn. f_equal. auto.
    - intros s k σ ih h. cbn - ["<?"] in h.
      rewrite !andb_true_iff in h. destruct h as [[hk hl] hσ].
      rewrite PeanoNat.Nat.ltb_lt in hk.
      rewrite PeanoNat.Nat.eqb_eq in hl.
      cbn. rewrite hl. rewrite hme. 2: assumption.
      erewrite map_ext_Forall. 1: reflexivity.
      rewrite forallb_forall in hσ.
      rewrite Forall_forall in *.
      intros t ht. apply ih. all: auto.
  Qed.

  Lemma ev_vs_ext ar m (me me' : menv) :
    me =₂ me' →
    ev_vs ar m me = ev_vs ar m me'.
  Proof.
    intros h. unfold ev_vs. apply map_ext.
    intro k. f_equal. apply h.
  Qed.

  Lemma ev_inst ar m me s (e : mexpr Kt s) :
    wf_mexpr ar m e = true →
    ceval (inst me e) = cinst (ev_vals ar m me) e.
  Proof.
    intros h.
    rewrite <- ev_rf.
    rewrite rf_cinst_t.
    f_equal. eapply inst_ext_wf. 2: eassumption.
    intros k hk.
    unfold ev_vals, ev_vs, nvar.
    rewrite nth_map_seq. 2: assumption.
    rewrite rf_ev. reflexivity.
  Qed.

  Lemma ev_inst_tuple ar m me l s (j : tuple l (mexpr Kt s)) :
    tuple_allb (wf_mexpr ar m) j = true →
    tuple_map l ceval (tuple_map l (inst me) j) =
    tuple_map l (cinst (ev_vals ar m me)) j.
  Proof.
    intros h. rewrite tuple_map_comp.
    eapply tuple_map_ext_all. 2: eassumption.
    intros t ht. apply ev_inst. assumption.
  Qed.

  Lemma ev_inst_ctx ar m me n (Δ : hctx n) :
    wf_ctx ar m Δ = true →
    cmap ceval (inst_ctx me Δ) = cinst_ctx (ev_vals ar m me) Δ.
  Proof.
    intros h.
    induction Δ as [| n d Δ ih].
    - reflexivity.
    - cbn in h. rewrite andb_true_iff in h. destruct h as [hd hΔ].
      cbn. unfold fmap, Sig_FMapDecl, FMap_tuple.
      erewrite ev_inst_tuple. 2: eassumption.
      f_equal. apply ih. assumption.
  Qed.

  Lemma ev_shift d :
    dmap ceval (dmap (rename rshift) d) =
    dmap (crename rshift) (dmap ceval d).
  Proof.
    rewrite 2!tuple_map_comp. apply tuple_map_ext.
    intro t. apply ev_rename.
  Qed.

  Lemma inctx_cinctx Γ n d :
    @inctx sig declF _ Γ n d →
    cinctx (dmap (crename rshift)) (cmap ceval Γ) n (dmap ceval d).
  Proof.
    induction 1 as [d Γ | d d' Γ n h ih].
    all: cbn. all: unfold fmap, Sig_FMapDecl, FMap_tuple.
    all: rewrite ev_shift.
    - constructor.
    - constructor. assumption.
  Qed.

  Section Completeness.

    Context (R : ∀ i, jdg_type T i).
    Context (hvar : var_rules R).
    Context (hrules : rules_type R).
    Context (hwf : wf_desc).

    Theorem jdg_complete : complete_jdg R.
    Proof.
      intros i Γ j.
      induction 1 as [i me Γ r x hin hind ih hpred | i Γ n d j hd hj].
      - cbn in hin. apply in_to_rules_inv in hin as (rd & hin & ->). cbn.
        eapply wf_desc_rule in hwf. 2: exact hin.
        eapply rules_type_rule with (Γ := cmap ceval Γ) in hrules.
        2: eassumption.
        specialize (hwf x). unfold wf_rule, wf_rule_at, wf_jdg in hwf.
        rewrite !andb_true_iff in hwf.
        destruct hwf as (hwp & hwc).
        destruct rd as [name ps prems concl]. cbn in *.
        rewrite <- under_iff in hrules.
        specialize hrules
        with (x := x) (1 := ev_vs_length (CS := CS) (arity ps) (nterms ps) me).
        rewrite <- fold_impl_iff in hrules. cbn in hrules.
        unfold conc_jdg in hrules.
        unfold inst_jdg, fmap, Sig_FMapJdg, FMap_tuple.
        erewrite ev_inst_tuple. 2: eassumption.
        apply hrules.
        rewrite lmap_map, Forall_map, Forall_forall.
        intros pd hp.
        rewrite forallb_forall in hwp. specialize (hwp _ hp).
        destruct pd as [i' n Δ j | n P].
        + unfold wf_prem, wf_jdg in hwp. cbn in hwp.
          rewrite !andb_true_iff in hwp. destruct hwp as (hΔ & hwj).
          specialize (ih i' _ Δ j).
          specialize ih with (1 := in_map _ _ _ hp).
          cbn in ih. unfold inst_jdg, fmap, Sig_FMapJdg, FMap_tuple in ih.
          rewrite map_app in ih.
          erewrite ev_inst_ctx in ih. 2: eassumption.
          erewrite ev_inst_tuple in ih. 2: eassumption.
          exact ih.
        + eapply in_map in hp. specialize (hpred _ hp). assumption.
      - destruct hj as (vr & hin & hr).
        eapply var_rules_all in hin as hh. 2: eauto.
        red in hh.
        specialize (hh (cmap ceval Γ) n).
        rewrite v_pred_rel in hh.
        eapply hh.
        2:{ eapply inctx_cinctx. eassumption. }
        eapply v_rel_nat with (f := ceval) in hr.
        2:{ eapply on_all_vrs_in. all: eassumption. }
        rewrite ev_var in hr. assumption.
    Qed.

  End Completeness.

  (** Facts proven by the plugin, soundness and completeness follow *)

  Record facts (R : ∀ i, jdg_type T i) := {
    facts_wf : wf_desc ;
    facts_vars : var_rules R ;
    facts_rules : rules_type R ;
    facts_ind : ind_type desc R
  }.

  Lemma facts_sound R :
    facts R →
    sound_jdg R.
  Proof.
    intros [].
    apply sound_of_ind.
    assumption.
  Qed.

  Lemma facts_complete R :
    facts R →
    complete_jdg R.
  Proof.
    intros [].
    apply jdg_complete. all: assumption.
  Qed.

  (** Preservation of substitution from soundness and completeness *)

  Lemma ev_up_substs k σ i :
    ceval (up_substs k σ i) = cups_subst k (λ i, ceval (σ i)) i.
  Proof.
    induction k as [| k ih] in i |- *.
    - reflexivity.
    - cbn. destruct i as [| i].
      + cbn. apply ev_var.
      + cbn. unfold srcomp. rewrite ev_rename, ih. reflexivity.
  Qed.

  (* The values of the meta-variables after a substitution *)
  Lemma ev_vs_subst ar nt me σ :
    ev_vs ar nt (λ k s, substitute (up_substs s σ) (me k s)) =
    subst_vals ar nt (λ i, ceval (σ i)) (ev_vs ar nt me).
  Proof.
    unfold subst_vals, ev_vs. rewrite lmap_map at 1.
    apply map_ext_in. intros k hk. rewrite in_seq in hk.
    unfold nvar. rewrite nth_map_seq. 2: lia.
    rewrite ev_substitute. apply csubstitute_ext.
    intro i. apply ev_up_substs.
  Qed.

  Section Preservation.

    Context (Rs : jdg_types T).
    Let R := (jdg_at Rs).
    Context (hfacts : facts R).
    Context obs (hok : obls_ok obs) (hobls : obligations Rs obs).

    Let hsound : sound_jdg R := facts_sound R hfacts.
    Let hcomplete : complete_jdg R := facts_complete R hfacts.

    Lemma rf_subst_tuple σ l (j : tuple l T) :
      tuple_map l creify (tuple_map l (csubstitute σ) j) =
      tuple_map l (substitute (λ i, creify (σ i))) (tuple_map l creify j).
    Proof.
      rewrite 2!tuple_map_comp. apply tuple_map_ext.
      intro t. apply rf_substitute.
    Qed.

    Lemma ev_subst_tuple σ l (j : tuple l (expr Kt)) :
      tuple_map l (csubstitute (λ i, ceval (σ i))) (tuple_map l ceval j) =
      tuple_map l ceval (tuple_map l (substitute σ) j).
    Proof.
      rewrite 2!tuple_map_comp. apply tuple_map_ext.
      intro t. symmetry. apply ev_substitute.
    Qed.

    Lemma injective_creify :
      injective creify.
    Proof.
      intros x y e.
      apply (f_equal ceval) in e.
      rewrite !ev_rf in e. assumption.
    Qed.

    Lemma crtyping_rtyping Δ ρ Γ :
      crtyping Rs Δ ρ Γ →
      rtyping (ctx_rf Δ) ρ (ctx_rf Γ).
    Proof.
      induction 1 as [ | ρ Γ d h ih hd].
      - constructor.
      - cbn. constructor. 1: exact ih.
        unfold fmap, Sig_FMapDecl, FMap_tuple.
        eapply cinctx_inctx in hd.
        rewrite tuple_map_comp in hd. rewrite tuple_map_comp.
        erewrite tuple_map_ext in hd. 1: eassumption.
        intros x. apply rf_rename.
    Qed.

    Lemma cstyping_styping Δ σ Γ :
      cstyping Rs Δ σ Γ →
      styping (jsig := to_jdg_sig desc) (ctx_rf Δ) (λ k, creify (σ k)) (ctx_rf Γ).
    Proof.
      induction 1 as [Δ σ | Δ σ Γ d h ih hd].
      - constructor.
      - cbn. constructor. 1: exact ih.
        intros i j hj.
        pose proof (hsound i Δ) as hs. rewrite under_tuple_iff in hs.
        rewrite Forall_rec_iff, Forall_forall in hd.
        specialize hd with (1 := In_fin_all i).
        rewrite Forall_rec_iff, Forall_forall in hd.
        destruct hj as (vr & hin & hr).
        specialize hd with (1 := hin).
        rewrite v_pred_rel in hd.
        unfold fmap, Sig_FMapDecl, FMap_tuple in hr.
        rewrite <- (rf_subst_tuple (rscomp' rshift σ)) in hr.
        eapply v_rel_refl in hr as (j' & hj' & ->).
        2:{ eapply on_all_vrs_in. all: eassumption. }
        2: apply injective_creify.
        specialize hd with (1 := hj').
        rewrite eq_tuple_k_iff in hd.
        specialize (hd eq_refl).
        apply hs in hd.
        unfold J in hd. rewrite capply_curry in hd.
        exact hd.
    Qed.

    Lemma injective_ceval :
      injective ceval.
    Proof.
      intros x y e.
      apply (f_equal creify) in e.
      rewrite !rf_ev in e. assumption.
    Qed.

    Lemma styping_cstyping Δ σ Γ :
      styping (jsig := to_jdg_sig desc) Δ σ Γ →
      cstyping Rs (cmap ceval Δ) (λ i, ceval (σ i)) (cmap ceval Γ).
    Proof.
      induction 1 as [Δ σ | Δ σ Γ d h ih hd].
      - constructor.
      - cbn. constructor. 1: exact ih.
        rewrite Forall_rec_iff, Forall_forall.
        intros i hin.
        rewrite Forall_rec_iff, Forall_forall.
        intros vr hvr.
        rewrite v_pred_rel. intros d' j hj.
        rewrite eq_tuple_k_iff. intros ->.
        rewrite (ev_subst_tuple (rscomp rshift σ)) in hj.
        eapply v_rel_refl in hj as (j' & hj' & ->).
        2:{ eapply on_all_vrs_in. all: eassumption. }
        2: apply injective_ceval.
        apply hcomplete. apply hd.
        exists vr. intuition auto.
    Qed.

    Lemma rf_ev_ctx Γ :
      ctx_rf (cmap ceval Γ) = Γ.
    Proof.
      unfold ctx_rf. rewrite map_map.
      erewrite map_ext. 1: apply map_id.
      intro d. erewrite tuple_map_comp_ext. 1: apply tuple_map_id.
      intro t. apply rf_ev.
    Qed.

    Lemma subst_sig : SubstJSig (to_jdg_sig desc).
    Proof.
      constructor.
      - intros i r x P hr hP Γ σ Δ m hs h. cbn in hr.
        apply in_to_rules_inv in hr as (rd & hr & ->).
        cbn in hP. rewrite in_map_iff in hP.
        destruct hP as (pd & e & hin).
        destruct pd as [| n Q]. 1: discriminate.
        noconf e.
        apply In_nth_error in hin as [k hi].
        apply In_nth_error in hr as [ri hr].
        eapply obligation_at in hok as ho. 2-4: eassumption.
        unfold pred_obl in ho. rewrite <- under_iff in ho.
        specialize ho with (x := x) (1 :=
          ev_vs_length (CS := CS) (rd_arity rd) (rd_nterms rd) m
        ).
        cbn in ho.
        apply styping_cstyping in hs.
        specialize ho with (1 := hs).
        erewrite stable_at_nth_error in ho. 2: eassumption.
        cbn in ho. specialize (ho h).
        unfold ev_vals. rewrite ev_vs_subst. exact ho.
      - intros i r x P hr hP. cbn in hr.
        apply in_to_rules_inv in hr as (rd & hr & ->).
        cbn in hP. rewrite in_map_iff in hP.
        destruct hP as (pd & e & hin).
        destruct pd as [| n Q]. 1: discriminate.
        noconf e.
        intros Γ m m' h hm.
        unfold ev_vals in *. erewrite <- ev_vs_ext. 1: exact h.
        apply hm.
    Qed.

    Lemma ren_sig : RenJSig (to_jdg_sig desc).
    Proof.
      apply SubstJdg_RenJdg. apply subst_sig.
    Qed.

    Lemma gen_preserve_ren i : preserve_ren_jdg Rs i.
    Proof.
      intros Γ Δ ρ.
      rewrite under_tuple_iff. intros j hj hr.
      pose proof (hsound i Γ) as hsΓ. rewrite under_tuple_iff in hsΓ.
      apply hsΓ in hj. unfold J in hj. rewrite capply_curry in hj.
      unfold Pf in hj.
      apply crtyping_rtyping in hr.
      eapply (preserve_renaming (HRenSig := ren_sig)) in hj. 2: eassumption.
      apply hcomplete in hj.
      rewrite ev_ctx_rf in hj.
      unfold rename_jdg in hj.
      unfold fmap, Sig_FMapJdg, FMap_tuple in hj.
      rewrite 2!tuple_map_comp in hj.
      erewrite tuple_map_ext in hj. 1: exact hj.
      intro t. rewrite ev_rename, ev_rf. reflexivity.
    Qed.

    Theorem gen_preserve_subst i : preserve_subst_jdg Rs i.
    Proof.
      intros Γ Δ σ.
      rewrite under_tuple_iff. intros j hj hs.
      pose proof (hsound i Γ) as hsΓ. rewrite under_tuple_iff in hsΓ.
      apply hsΓ in hj. unfold J in hj. rewrite capply_curry in hj.
      unfold Pf in hj.
      apply cstyping_styping in hs.
      eapply (preserve_subst (HSubstSig := subst_sig)) in hj. 2: eassumption.
      apply hcomplete in hj.
      rewrite ev_ctx_rf in hj.
      unfold substitute_jdg in hj.
      unfold fmap, Sig_FMapJdg, FMap_tuple in hj.
      rewrite 2!tuple_map_comp in hj.
      erewrite tuple_map_ext in hj. 1: exact hj.
      intro t. cbn. rewrite ev_substitute, ev_rf.
      apply csubstitute_ext. intro k. apply ev_rf.
    Qed.

  End Preservation.

End ConcreteFacts.
