From Stdlib Require Import Utf8 String.
From Sulfur Require Import Prelude Sig Renamings.
From Sulfur Require Import ParamSyntax Judgments ConcreteSyntax.
From Sulfur Require Import JdgShape JdgDesc.
From SulfurUtils Require Import Functor Copies.

(** Tactics for the plugin *)

(** Split a conjunction *)
Ltac split_conj :=
  hnf ;
  lazymatch goal with
  | |- True => exact I
  | |- _ ∧ _ => refine (conj _ _) ; split_conj
  | |- _ => idtac
  end.

(** Prove [wf_desc] and [obls_ok] *)
Ltac wf_desc_tac :=
  split_conj ;
  intro ; exact_no_check (@eq_refl bool true).

(** Start proving [facts] *)
Ltac facts_tac :=
  constructor ; [ wf_desc_tac | split_conj | split_conj | ].
