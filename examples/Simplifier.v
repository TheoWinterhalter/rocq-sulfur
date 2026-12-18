(** Tests of the simplifier [ssimpl] *)

From Stdlib Require Import Utf8.
From Sulfur Require Import All.

Sulfur Syntax tm :=
| tlam : (tm → tm) → tm
| tapp : tm → tm → tm.

Goal ∀ σ t u,
  substitute σ (tapp t u) = tapp (substitute σ t) (substitute σ u).
Proof.
  intros.
  ssimpl.
  reflexivity.
Qed.

Goal ∀ σ t,
  substitute (up_subst σ) (rename rshift t) = rename rshift (substitute σ t).
Proof.
  intros.
  ssimpl.
  reflexivity.
Abort.

Goal ∀ σ t,
  rename (up_ren rshift) (substitute (up_subst σ) t) =
  substitute (up_subst (up_subst σ)) (rename (up_ren rshift) t).
Proof.
  intros.
  ssimpl.
  reflexivity.
Qed.

From SulfurUtils Require Import Generalities.
From Ltac2 Require Ltac2.

Goal ∀ σ, scomp σ sid =₁ σ.
Proof.
  intros σ.
  let (rhs, prf) := simpl_term_zero lhs in
  exact ($rhs).
Abort.

(** It fails when there is nothing to simplify. *)
Goal ∀ (n : nat) (t : tm), n = n.
Proof. intros. Fail ssimpl. reflexivity. Qed.

(** In a hypothesis *)
Goal ∀ σ t u,
  substitute σ (tapp t u) = tapp u t →
  tapp (substitute σ t) (substitute σ u) = tapp u t.
Proof.
  intros σ t u h.
  ssimpl in h.
  exact h.
Qed.

(** User definitions need to be added to the [ssimpl_unfold] database. *)

Definition up2 (σ : subst) := up_subst (up_subst σ).

Goal ∀ σ t,
  substitute (up2 σ) (rename (up_ren rshift) t) =
  rename (up_ren rshift) (substitute (up_subst σ) t).
Proof.
  intros.
  ssimpl.
  Fail reflexivity.
Abort.

#[export] Hint Unfold up2 : ssimpl_unfold.

Goal ∀ σ t,
  substitute (up2 σ) (rename (up_ren rshift) t) =
  rename (up_ren rshift) (substitute (up_subst σ) t).
Proof.
  intros.
  ssimpl.
  reflexivity.
Qed.
