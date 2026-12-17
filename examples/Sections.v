(** Testing Sulfur's behaviour with sections *)

From Stdlib Require Import Utf8 List.
From Sulfur Require Import All.
Import ListNotations.

Section C.

  Context (A : Type) (B : Set).

  Sulfur Syntax tm :=
  | tax : A → tm
  | tb : B → tm
  | tlam : (tm → tm) → tm
  | tapp : tm → tm → tm.

  Sulfur Judgment nf : tm → Prop :=
  | nf_lam (b : tm → tm) :
    ==>
    nf (tlam b)

  | nf_ax (a : A) :
    ==>
    nf (tax a)

  | nf_b (b : B) :
    ==>
    nf (tb b).

End C.
