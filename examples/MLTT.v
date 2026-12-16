(** MLTT with typed conversion (mutual judgments) *)

From Stdlib Require Import Utf8 List.
From Sulfur Require Import All.
Import ListNotations.

Sulfur Syntax tm :=
| tTy : nat → tm
| tPi : tm → (tm → tm) → tm
| tlam : tm → (tm → tm) → tm
| tapp : tm → tm → tm
| tEq : tm → tm → tm → tm
| trefl : tm → tm → tm
| tJ : tm → tm → (tm → tm → tm) → tm → tm → tm → tm.

Sulfur Judgment conv : tm → tm → tm → Prop
  with context Γ of tm
:=
| beta A (B b : tm → tm) u :
    x ↦ A ⊢ typing (b x) (B x) ;
    typing u A
    ==>
    conv (tapp (tlam A b) u) (b u) (B u)

| eta A (B : tm → tm) f :
    typing f (tPi A B)
    ==>
    conv f (tlam A (λ x, tapp f x)) (tPi A B)

| Jrefl (i j : nat) A u (P : tm → tm → tm) t v e :
    typing A (tTy i) ;
    typing u A ;
    x ↦ A, p ↦ tEq A u x ⊢ typing (P x p) (tTy j) ;
    typing t (P u (trefl A u))
    ─────────────────────────────────────
    conv (tJ A u P t u (trefl A u)) t (P u (trefl A u))

| cong_Pi (i j : nat) A A' (B B' : tm → tm) :
    conv A A' (tTy i) ;
    x ↦ A ⊢ conv (B x) (B' x) (tTy j)
    ==>
    conv (tPi A B) (tPi A' B') (tTy (max i j))

| cong_lam (n : nat) A A' (B b b' : tm → tm) :
    conv A A' (tTy n) ;
    x ↦ A ⊢ conv (b x) (b' x) (B x)
    ==>
    conv (tlam A b) (tlam A' b') (tPi A B)

| cong_app A (B : tm → tm) f f' u u' :
    conv f f' (tPi A B) ;
    conv u u' A
    ==>
    conv (tapp f u) (tapp f' u') (B u)

| cong_Eq (i : nat) A A' u u' v v' :
    conv A A' (tTy i) ;
    conv u u' A ;
    conv v v' A
    ─────────────────────────────────────
    conv (tEq A u v) (tEq A' u' v') (tTy i)

| cong_refl (i : nat) A A' u u' :
    conv A A' (tTy i) ;
    conv u u' A
    ─────────────────────────────────────
    conv (trefl A u) (trefl A' u') (tTy i)

| cong_J (i j : nat) A A' u u' (P P' : tm → tm → tm) t t' v v' e e' :
    conv A A' (tTy i) ;
    conv u u' A ;
    x ↦ A, p ↦ tEq A u x ⊢ conv (P x p) (P' x p) (tTy j) ;
    conv t t' (P u (trefl A u)) ;
    conv v v' A ;
    conv e e' (tEq A u v)
    ─────────────────────────────────────
    conv (tJ A u P t v e) (tJ A' u' P' t' v' e') (P v e)

| conv_refl u A :
    typing u A
    ==>
    conv u u A

| conv_sym u v A :
    conv u v A
    ==>
    conv v u A

| conv_trans u v w A :
    conv u v A ;
    conv v w A
    ==>
    conv u w A

with typing : tm → tm → Prop
  with variable(type_var) x A ↦ typing x A
:=
| type_Ty (i : nat) :
    ==>
    typing (tTy i) (tTy (S i))

| type_Pi (i j : nat) A (B : tm → tm) :
    typing A (tTy i) ;
    x ↦ A ⊢ typing (B x) (tTy j)
    ==>
    typing (tPi A B) (tTy (max i j))

| type_lam (i j : nat) A (B t : tm → tm) :
    typing A (tTy i) ;
    x ↦ A ⊢ typing (B x) (tTy j) ;
    x ↦ A ⊢ typing (t x) (B x)
    ==>
    typing (tlam A t) (tPi A B)

| type_app A (B : tm → tm) f u :
    typing f (tPi A B) ;
    typing u A
    ==>
    typing (tapp f u) (B u)

| type_Eq (i : nat) A u v :
    typing A (tTy i) ;
    typing u A ;
    typing v A
    ─────────────────────────────────────
    typing (tEq A u v) (tTy i)

| type_refl (i : nat) A u :
    typing A (tTy i) ;
    typing u A
    ─────────────────────────────────────
    typing (trefl A u) (tTy i)

| type_J (i j : nat) A u (P : tm → tm → tm) t v e :
    typing A (tTy i) ;
    typing u A ;
    x ↦ A, p ↦ tEq A u x ⊢ typing (P x p) (tTy j) ;
    typing t (P u (trefl A u)) ;
    typing v A ;
    typing e (tEq A u v)
    ─────────────────────────────────────
    typing (tJ A u P t v e) (P v e)

| type_conv (i : nat) A A' t :
    typing t A ;
    conv A A' (tTy i)
    ==>
    typing t A'.

Abbreviation ctx := (list tm).

(* Equivalent typing of renaming *)
Inductive rtyping (Δ : ctx) ρ : ctx → Prop :=
| rtyping_nil : rtyping Δ ρ []
| rtyping_cons Γ d :
  rtyping Δ (rcomp rshift ρ) Γ →
  cinctx (rename rshift) Δ (ρ 0) (rename (rcomp rshift ρ) d) →
  rtyping Δ ρ (d :: Γ).

Lemma rtyping_iff Δ ρ Γ :
  rtyping Δ ρ Γ ↔ crtyping (conv, (typing, tt)) Δ ρ Γ.
Proof.
  split.
  - induction 1. 1: constructor.
    econstructor. all: eauto.
  - induction 1. 1: constructor.
    econstructor. all: eauto.
Qed.

Lemma type_ren Γ Δ ρ t A :
  typing Γ t A →
  rtyping Δ ρ Γ →
  typing Δ (rename ρ t) (rename ρ A).
Proof.
  intros ht hr.
  rewrite rtyping_iff in hr.
  eapply typing_ren. all: eassumption.
Qed.

(* Equivalent typing of substitution *)
Inductive styping (Δ : ctx) | (σ : nat → tm) : ctx → Prop :=
| styping_nil : styping σ []
| styping_cons Γ A :
    styping (λ k, σ (S k)) Γ →
    typing Δ (σ 0) (csubstitute (λ k, σ (S k)) A) →
    styping σ (A :: Γ).

Lemma styping_iff Δ σ Γ :
  styping Δ σ Γ ↔ cstyping (conv, (typing, tt)) Δ σ Γ.
Proof.
  split.
  - induction 1. 1: constructor.
    econstructor. 1: eauto.
    cbn. split. 1: constructor.
    intros ? ->. assumption.
  - induction 1. 1: constructor.
    econstructor. 1: eauto.
    cbn in *. intuition eauto.
Qed.

Lemma type_subst Γ Δ σ t A :
  typing Γ t A →
  styping Δ σ Γ →
  typing Δ (substitute σ t) (substitute σ A).
Proof.
  intros ht hs.
  rewrite styping_iff in hs.
  eapply typing_subst. all: eassumption.
Qed.
