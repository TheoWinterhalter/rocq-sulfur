(** MLTT with typed conversion (mutual judgments) and let-bindings *)

From Stdlib Require Import Utf8.
From Sulfur Require Import Prelude Sig Renamings All.
From Sulfur Require Import ParamSyntax Judgments.
From Sulfur Require Import ConcreteSyntax JdgDesc.

Sulfur Syntax tm :=
| tTy : nat → tm
| tPi : tm → (tm → tm) → tm
| tlam : tm → (tm → tm) → tm
| tapp : tm → tm → tm
| tlet : tm → tm → (tm → tm) → tm.

Sulfur Judgment conv : tm → tm → tm → Prop
  with context Γ of tm * option tm
  with variable x A (Some b) ↦ conv x b A
:=
| beta A (B b : tm → tm) u :
    ⟨ x ↦ (A, None) ⊢ typing (b x) (B x) ⟩ ;
    typing u A
    ────────────────────────────────────────
    conv (tapp (tlam A b) u) (b u) (B u)

| eta A (B : tm → tm) f :
    typing f (tPi A B)
    ─────────────────────────────────────────
    conv f (tlam A (λ x, tapp f x)) (tPi A B)

| zeta A b (B t : tm → tm) :
    typing b A ;
    ⟨ x ↦ (A, Some b) ⊢ typing (t x) (B x) ⟩
    ────────────────────────────────────────
    conv (tlet A b t) (t b) (B b)

| cong_Pi (i j : nat) A A' (B B' : tm → tm) :
    conv A A' (tTy i) ;
    ⟨ x ↦ (A, None) ⊢ conv (B x) (B' x) (tTy j) ⟩
    ─────────────────────────────────────────────
    conv (tPi A B) (tPi A' B') (tTy (max i j))

| cong_lam (n : nat) A A' (B b b' : tm → tm) :
    conv A A' (tTy n) ;
    ⟨ x ↦ (A, None) ⊢ conv (b x) (b' x) (B x) ⟩
    ───────────────────────────────────────────
    conv (tlam A b) (tlam A' b') (tPi A B)

| cong_app A (B : tm → tm) f f' u u' :
    conv f f' (tPi A B) ;
    conv u u' A
    ─────────────────────────────────────
    conv (tapp f u) (tapp f' u') (B u)

| conv_refl u A :
    typing u A
    ─────────────────────────────────────
    conv u u A

| conv_sym u v A :
    conv u v A
    ─────────────────────────────────────
    conv v u A

| conv_trans u v w A :
    conv u v A ;
    conv v w A
    ─────────────────────────────────────
    conv u w A

with typing : tm → tm → Prop
  with context Γ
  with variable(type_var) x A body ↦ typing x A
:=
| type_Ty (i : nat) :
    ─────────────────────────────────────
    typing (tTy i) (tTy (S i))

| type_Pi (i j : nat) A (B : tm → tm) :
    typing A (tTy i) ;
    ⟨ x ↦ (A, None) ⊢ typing (B x) (tTy j) ⟩
    ────────────────────────────────────────
    typing (tPi A B) (tTy (max i j))

| type_lam (i j : nat) A (B t : tm → tm) :
    typing A (tTy i) ;
    ⟨ x ↦ (A, None) ⊢ typing (B x) (tTy j) ⟩ ;
    ⟨ x ↦ (A, None) ⊢ typing (t x) (B x) ⟩
    ──────────────────────────────────────────
    typing (tlam A t) (tPi A B)

| type_app A (B : tm → tm) f u :
    typing f (tPi A B) ;
    typing u A
    ─────────────────────────────────────
    typing (tapp f u) (B u)

| type_let A b (B t : tm → tm) :
    typing b A ;
    ⟨ x ↦ (A, Some b) ⊢ typing (t x) (B x) ⟩
    ────────────────────────────────────────
    typing (tlet A b t) (B b)

| type_conv (i : nat) A A' t :
    typing t A ;
    conv A A' (tTy i)
    ─────────────────────────────────────
    typing t A'.

Instance: conv_reflect.
Proof.
  red. JdgTac.split_conj. 2: JdgTac.v_refl_tac.
  intros ?X ?Y ?f ?x d ?K ?hf h * e.
  JdgTac.destr_tuple d.
  inversion e. destruct d0. 2: discriminate.
  inversion H1. auto.
Qed.

Abbreviation ctx := (list (tm * option tm)).

(* Equivalent typing of substitution *)
Inductive styping (Δ : ctx) | (σ : nat → tm) : ctx → Prop :=
| styping_nil : styping σ []
| styping_assum Γ A :
    styping (λ k, σ (S k)) Γ →
    typing Δ (σ 0) (substitute (rscomp rshift σ) A) →
    styping σ ((A, None) :: Γ)
| styping_def Γ A b :
    styping (λ k, σ (S k)) Γ →
    typing Δ (σ 0) (substitute (rscomp rshift σ) A) →
    conv Δ (σ 0) (substitute (rscomp rshift σ) b) (substitute (rscomp rshift σ) A) →
    styping σ ((A, Some b) :: Γ).

Lemma styping_iff Δ σ Γ :
  styping Δ σ Γ ↔ cstyping (conv, (typing, tt)) Δ σ Γ.
Proof.
  split.
  - induction 1. 1: constructor.
    + econstructor. 1: eauto.
      cbn. split. 1: discriminate.
      intros * e. inversion e. subst. auto.
    + econstructor. 1: eauto.
      cbn. split.
      * intros * e. inversion e. subst. auto.
      * intros * e. inversion e. subst. auto.
  - induction 1 as [| Δ σ Γ [A [b |]] h ih [hc ht]]. 1: constructor.
    all: cbn in *.
    + econstructor. all: eauto.
    + econstructor. all: eauto.
Qed.
