(** Test using two syntaxes *)

From Stdlib Require Import Utf8.
From Sulfur Require Import All.

Sulfur Syntax atm(avar) :=
| aLam : (atm → atm) → atm
| aApp : atm → atm → atm.

#[naming(prefix=b)]
Sulfur Syntax btm(bvar) :=
| bLam : (btm → btm) → btm
| bApp : btm → btm → btm.

(* Test goal is a syntactic equality *)
Ltac assert_refl :=
  lazymatch goal with
  | |- ?x = ?x => idtac
  end.

Goal ∀ σ θ (t u : atm) (v w : btm),
  (substitute σ (aApp t u), b_substitute (b_up_subst θ) (bApp v w)) =
  (aApp (substitute σ t) (substitute σ u),
   bApp (b_substitute (b_up_subst θ) v) (b_substitute (b_up_subst θ) w)).
Proof.
  intros.
  ssimpl.
  assert_refl.
  reflexivity.
Qed.

Sulfur Judgment astep : atm → option atm → Prop
  with context Γ of unit
:=
| abeta (b : atm → atm) u :
    ─────────────────────────────────────
    astep (aApp (aLam b) u) (Some (b u))

| app_l t t' u :
    astep t (Some t')
    ─────────────────────────────────────
    astep (aApp t u) (Some (aApp t' u))

| val_lam (b : atm → atm) :
    ─────────────────────────────────────
    astep (aLam b) None.

Sulfur Judgment bnothing : btm → Prop
  with context Γ of btm
:=.
