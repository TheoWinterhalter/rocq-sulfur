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

Goal ∀ σ θ (t u : atm) (v w : btm),
  (substitute σ (aApp t u), b_substitute (b_up_subst θ) (bApp v w)) =
  (aApp (substitute σ t) (substitute σ u),
   bApp (b_substitute (b_up_subst θ) v) (b_substitute (b_up_subst θ) w)).
Proof.
  intros.
  ssimpl.
  (* For now, only the btm is simplified *)
  reflexivity.
Qed.
