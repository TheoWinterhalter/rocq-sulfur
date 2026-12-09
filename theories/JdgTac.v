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

(** Destruct a tuple *)
Ltac destr_tuple d :=
  let t := type of d in
  let t := eval cbn in t in
  let rec aux ty d :=
    lazymatch ty with
    | unit => destruct d
    | prod _ ?ty' =>
      let d' := fresh "d" in
      destruct d as [? d'] ;
      aux ty' d'
    | _ => idtac
    end
  in
  aux t d.

(** Prove [var_law] *)
Ltac var_law_tac :=
  let h := fresh "h" in
  let hK := fresh "hK" in
  intros ?X ?x ?K h ;
  cbn ; intros ;
  apply h ;
  intros ?K hK ;
  cbn in hK ; apply hK ;
  assumption.

(** Naturality of a variable rule *)
Ltac v_nat_tac :=
  let h := fresh "h" in
  intros ?X ?Y ?f ?x ?K h ;
  intros ;
  apply h.

(** Reflect for a variable rule *)

Ltac intro_inv :=
  lazymatch goal with
  | |- _ = match ?x with _ => _ end → _ =>
    destruct x ; intros [= ->]
  | |- _ => intros ->
  | |- _ => intros ?
  end.

Ltac v_refl_tac :=
  let h := fresh "h" in
  intros ?X ?Y ?f ?x ?K ?hf * h * ;
  repeat intro_inv ;
  eauto.

(** Prove [R_natural] *)
Ltac natural_tac :=
  split_conj ; v_nat_tac.

(** Prove [R_reflect] *)
Ltac reflect_tac :=
  split_conj ; v_refl_tac.
