From Stdlib Require Import Utf8 List Lia.
From Stdlib Require Export Morphisms Relations.

Import ListNotations.

Definition eq1 {A B} : relation (A -> B) := pointwise_relation _ eq.
Notation "f =₁ g" := (eq1 f g) (at level 75).

Definition eq2 {A B C} : relation (A -> B -> C) := pointwise_relation _ (pointwise_relation _ eq).
Notation "f =₂ g" := (eq2 f g) (at level 75).

Fixpoint comp_n {X : Type} (f : X -> X) (n : nat) (x : X) := match n with
| 0 => x
| S n => f (comp_n f n x)
end.

Lemma fold_impl_iff (Ps : list Prop) (C : Prop) :
  (Forall (λ P, P) Ps → C) ↔ fold_right (λ P Q, P → Q) C Ps.
Proof.
  split.
  - intros h. induction Ps as [| P Ps ih] in h |- *.
    + cbn. eauto using Forall.
    + cbn. eauto using Forall.
  - intros h hF. induction Ps as [| P Ps ih] in h, hF |- *.
    + cbn in h. assumption.
    + cbn in h. inversion hF. eauto.
Qed.

Lemma Forall_filter [A : Type] P (p : A → bool) l :
  Forall P (filter p l) ↔ Forall (λ x, p x = true → P x) l.
Proof.
  induction l as [| a l ih].
  - cbn. rewrite !Forall_nil_iff. reflexivity.
  - cbn. rewrite Forall_cons_iff.
    destruct (p a).
    + rewrite Forall_cons_iff. firstorder.
    + firstorder discriminate.
Qed.

Lemma Forall_ext [A : Type] (P Q : A → Prop) l :
  (∀ x, P x ↔ Q x) →
  Forall P l ↔ Forall Q l.
Proof.
  intros h.
  split. all: apply Forall_impl. all: firstorder.
Qed.

Lemma nth_map_seq {X} (f : nat → X) n k d :
  k < n →
  nth k (map f (seq 0 n)) d = f k.
Proof.
  intros h.
  rewrite nth_indep with (d' := f 0). 2: rewrite length_map, length_seq. 2: lia.
  rewrite map_nth, seq_nth. 2: lia. reflexivity.
Qed.

Fixpoint Forall_rec [A : Type] (P : A → Prop) l :=
  match l with
  | [] => True
  | [ a ] => P a
  | a :: l => P a ∧ Forall_rec P l
  end.

Fixpoint Forall_rec_alt [A : Type] (P : A → Prop) l :=
  match l with
  | [] => True
  | a :: l => P a ∧ Forall_rec_alt P l
  end.

Lemma Forall_rec_alt_iff A P l :
  @Forall_rec A P l ↔ Forall_rec_alt P l.
Proof.
  split.
  - intros h. induction l as [| a [|b l] ih].
    + constructor.
    + cbn in *. intuition auto.
    + cbn in *. intuition auto.
  - intros h. induction l as [| a [|b l] ih].
    + constructor.
    + cbn in *. intuition auto.
    + cbn in *. intuition auto.
Qed.

Lemma Forall_rec_iff A P l :
  @Forall_rec A P l ↔ Forall P l.
Proof.
  rewrite Forall_rec_alt_iff.
  split.
  - intros h. induction l as [| a l ih].
    + constructor.
    + cbn in h. constructor. all: intuition auto.
  - induction 1 as [| a l ha hl ih].
    + constructor.
    + cbn. intuition auto.
Qed.

Fixpoint length_acc [A : Type] (l : list A) n :=
  match l with
  | [] => n
  | _ :: l => length_acc l (S n)
  end.

Lemma length_acc_length A (l : list A) n :
  length_acc l n = n + length l.
Proof.
  induction l as [| a l ih] in n |- *.
  - cbn. lia.
  - cbn. rewrite ih. lia.
Qed.

(** Variant of [Forall_rec] which behaves better with respect to [constructor] *)
Definition Forall_idx [A : Type] (P : nat → A → Prop) (l : list A) :=
  Forall_rec
    (λ k, match nth_error l k with Some a => P k a | None => True end)
    (seq 0 (length_acc l 0)).

Lemma Forall_idx_nth A P (l : list A) k a :
  Forall_idx P l →
  nth_error l k = Some a →
  P k a.
Proof.
  intros h e.
  unfold Forall_idx in h. rewrite Forall_rec_iff, Forall_forall in h.
  specialize (h k). rewrite e in h. apply h.
  rewrite length_acc_length. apply in_seq. cbn.
  split. 1: lia.
  apply nth_error_Some. rewrite e. discriminate.
Qed.

Lemma nth_error_Some_length [A : Type] (l : list A) n a :
  nth_error l n = Some a →
  n < length l.
Proof.
  rewrite <- nth_error_Some.
  congruence.
Qed.

Lemma nth_error_None_eq [A : Type] (l : list A) n :
  length l ≤ n →
  nth_error l n = None.
Proof.
  apply nth_error_None.
Qed.

Lemma in_ext A (a : A) l l' :
  In a l →
  l = l' →
  In a l'.
Proof.
  congruence.
Qed.

(** n-ary (non-dependent) functions

  A pattern we reuse several times in this file.
  [nary n A B] is [A → … → A → B] with [n] times [A].

*)
Fixpoint nary n A B :=
  match n with
  | 0 => B
  | S n => A → nary n A B
  end.

(** n-ary application *)
Fixpoint napply {A B} (f : nat → A) n i : nary n A B → B :=
  match n with
  | 0 => λ b, b
  | S n => λ g, napply f n (S i) (g (f i))
  end.


(** option util *)

Lemma option_map_id [A] (a : option A) :
  option_map (λ x, x) a = a.
Proof.
  destruct a. all: reflexivity.
Qed.

Lemma option_map_ext [A B] (f g : A → B) a :
  (∀ x, f x = g x) →
  option_map f a = option_map g a.
Proof.
  intros h.
  destruct a. all: cbn ; congruence.
Qed.

Lemma option_map_comp [A B C] (f : A → B) (g : B → C) a :
  option_map g (option_map f a) = option_map (λ x, g (f x)) a.
Proof.
  destruct a. all: cbn ; congruence.
Qed.

Definition option_allb [A] (p : A → bool) o :=
  match o with
  | Some x => p x
  | None => true
  end.

Inductive option_all [A] (P : A → Prop) : option A → Prop :=
| option_all_some a : P a → option_all P (Some a)
| option_all_none : option_all P None.

Lemma option_map_ext_all [A B] (f g : A → B) a :
  option_all (λ x, f x = g x) a →
  option_map f a = option_map g a.
Proof.
  intros []. all: cbn. all: congruence.
Qed.

Lemma option_all_forall [A] P o :
  @option_all A P o ↔ (∀ a, o = Some a → P a).
Proof.
  split.
  - intros [] ?. all: congruence.
  - destruct o. all: eauto using option_all.
Qed.

Lemma option_allb_forall [A] p o :
  (@option_allb A p o = true) ↔ (∀ a, o = Some a → p a = true).
Proof.
  destruct o. all: cbn.
  - split. 2: eauto.
    intros h ? [= ->]. assumption.
  - split. 2: auto.
    discriminate.
Qed.

Definition option_all_rec [A] (P : A → Prop) (o : option A) : Prop :=
  match o with
  | Some a => P a
  | None => True
  end.

Lemma option_all_rec_iff [A] P o :
  @option_all_rec A P o ↔ option_all P o.
Proof.
  destruct o as [a |]. all: cbn.
  2: intuition eauto using option_all.
  split. 1: eauto using option_all.
  intros h. inversion h. assumption.
Qed.

(* In OCaml this is called [filter_map], a name already taken by a lemma *)
Fixpoint map_opt [A B] (f : A → option B) (l : list A) : list B :=
  match l with
  | a :: l =>
    match f a with
    | Some b => b :: map_opt f l
    | None => map_opt f l
    end
  | [] => []
  end.

Lemma map_map_opt [A B C] f g l :
  @map B C f (map_opt (A := A) g l) = map_opt (λ a, option_map f (g a)) l.
Proof.
  induction l as [| a l ih].
  - reflexivity.
  - cbn. destruct (g a).
    + cbn. congruence.
    + cbn. eauto.
Qed.

Lemma map_opt_ext [A B] (f g : A → option B) l :
  (∀ x, f x = g x) →
  map_opt f l = map_opt g l.
Proof.
  intros e.
  induction l as [| a l ih].
  - reflexivity.
  - cbn. rewrite e. destruct (g a).
    + cbn. congruence.
    + cbn. eauto.
Qed.

Lemma map_opt_ext_all [A B] (f g : A → option B) l :
  Forall (λ x, f x = g x) l →
  map_opt f l = map_opt g l.
Proof.
  intros h.
  induction h as [| a l ha hl ih].
  - reflexivity.
  - cbn. rewrite ha. destruct (g a).
    + congruence.
    + eauto.
Qed.

Lemma in_map_opt [A B] f l a b :
  In a l →
  f a = Some b →
  In b (@map_opt A B f l).
Proof.
  intros hin e.
  induction l as [| x l ih]. 1: contradiction.
  cbn in *. destruct hin as [-> | hin].
  - rewrite e. cbn. auto.
  - destruct (f x). all: cbn. all: eauto.
Qed.

Lemma in_map_opt_iff [A B] f l b :
  In b (@map_opt A B f l) ↔ ∃ a, f a = Some b ∧ In a l.
Proof.
  induction l as [| x l ih].
  - cbn. firstorder eauto.
  - cbn. destruct (f x) as [y |] eqn: e.
    + cbn. split.
      * intros [-> | hin]. all: firstorder.
      * intros (a & ea & [-> | hin]). 2: firstorder.
        left. congruence.
    + split. 1: firstorder.
      intros (a & ea & [-> | hin]). 2: firstorder.
      congruence.
Qed.

Definition injective [A B] (f : A → B) :=
  ∀ a b, f a = f b → a = b.

Lemma forall_iff [A B B'] :
  (∀ x, B x ↔ B' x) →
  (∀ (x : A), B x) ↔ (∀ (x : A), B' x).
Proof.
  firstorder.
Qed.

Lemma forall_swap_iff A B C :
  (∀ (a : A) (b : B), C a b) ↔ (∀ b a, C a b).
Proof.
  firstorder.
Qed.

Lemma impl_iff P Q P' Q' :
  P ↔ P' →
  Q ↔ Q' →
  (P → Q) ↔ (P' → Q').
Proof.
  firstorder.
Qed.
