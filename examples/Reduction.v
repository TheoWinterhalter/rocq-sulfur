(** Weak head call-by-name reduction

  This example shows a use case that doesn't involve typing at all.

  [step_subst] is a proof (for free!) that this reduction is stable by
  substitution.

*)

From Stdlib Require Import Utf8.
From Sulfur Require Import Prelude Sig Renamings All.
From Sulfur Require Import ParamSyntax Judgments.
From Sulfur Require Import ConcreteSyntax JdgDesc.

Sulfur Syntax tm :=
| tlam : tm → (tm → tm) → tm
| tapp : tm → tm → tm.

Sulfur Judgment step : tm → option tm → Prop
  with context Γ of unit
:=
| beta A (b : tm → tm) u :
    ─────────────────────────────────────
    step (tapp (tlam A b) u) (Some (b u))

| app_l t t' u :
    step t (Some t')
    ─────────────────────────────────────
    step (tapp t u) (Some (tapp t' u))

| val_lam A (b : tm → tm) :
    ─────────────────────────────────────
    step (tlam A b) None.

(* A neutral term neither steps nor is a value *)
Lemma step_var Γ n o :
  ¬ step Γ (var n) o.
Proof.
  intro h. inversion h.
Qed.
