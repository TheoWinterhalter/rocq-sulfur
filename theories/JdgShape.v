(** Shapes of judgments and declarations

  Judgments and context declarations are a combination of terms and base values.
  These are recorded in shapes.

  They can be used to build [declF] and [jdgF] functors.

*)

From Stdlib Require Import Utf8 List Bool.
From SulfurUtils Require Import Functor Generalities Copies.
Import ListNotations.

Set Default Goal Selector "!".

(** Shapes as tuples of terms and base types *)

Inductive type :=
| t_term
| t_base (B : Type)
| t_func F `{MemFunctor F} (t : type).

Abbreviation shape := (list type).

Fixpoint El (t : type) tm : Type :=
  match t with
  | t_term => tm
  | t_base B => B
  | t_func F t => F (El t tm)
  end.

Fixpoint tuple1 (t : type) (sh : shape) tm : Type :=
  match sh with
  | [] => El t tm
  | u :: sh => El t tm * tuple1 u sh tm
  end.

(* The argument [tm] is at the end for the [FMap] class *)
Definition tuple (sh : shape) tm : Type :=
  match sh with
  | [] => unit
  | t :: sh => tuple1 t sh tm
  end.

Fixpoint Elmap {X Y} t (f : X → Y) : El t X → El t Y :=
  match t with
  | t_term => f
  | t_base B => idfun
  | t_func F t => fmap F (Elmap t f)
  end.

Fixpoint tuple1_map {X Y} t sh (f : X → Y) : tuple1 t sh X → tuple1 t sh Y :=
  match sh with
  | [] => Elmap t f
  | u :: sh => λ '(x,xs), (Elmap t f x, tuple1_map u sh f xs)
  end.

Definition tuple_map {X Y} sh (f : X → Y) : tuple sh X → tuple sh Y :=
  match sh with
  | [] => idfun
  | t :: sh => tuple1_map t sh f
  end.

#[export]
Instance FMap_tuple sh : FMap (tuple sh) :=
  λ X Y, tuple_map sh.

Lemma Elmap_id t X (x : El t X) :
  Elmap t (λ x, x) x = x.
Proof.
  induction t. 1,2: reflexivity.
  cbn. erewrite rew_eq1. 1: apply func_id.
  eauto.
Qed.

Lemma Elmap_comp a X Y Z (f : X → Y) (g : Y → Z) (x : El a X) :
  Elmap a g (Elmap a f x) = Elmap a (λ x, g (f x)) x.
Proof.
  induction a. 1,2: reflexivity.
  cbn. rewrite func_comp. apply rew_eq1. eauto.
Qed.

Lemma Elmap_ext a X Y (f g : X → Y) (x : El a X) :
  f =₁ g →
  Elmap a f x = Elmap a g x.
Proof.
  intros e.
  induction a. all: cbn. 1,2: auto.
  apply rew_eq1. eauto.
Qed.

Lemma tuple1_map_id a l X (x : tuple1 a l X) :
  tuple1_map a l (λ x, x) x = x.
Proof.
  induction l as [| b l ih] in a, x |- *. all: cbn.
  - apply Elmap_id.
  - destruct x as [x xs]. rewrite Elmap_id, ih. reflexivity.
Qed.

Lemma tuple1_map_comp a l X Y Z (f : X → Y) (g : Y → Z) (x : tuple1 a l X) :
  tuple1_map a l g (tuple1_map a l f x) = tuple1_map a l (λ x, g (f x)) x.
Proof.
  induction l as [| b l ih] in a, x |- *. all: cbn.
  - apply Elmap_comp.
  - destruct x as [x xs]. rewrite Elmap_comp, ih. reflexivity.
Qed.

Lemma tuple1_map_ext a l X Y (f g : X → Y) (x : tuple1 a l X) :
  f =₁ g →
  tuple1_map a l f x = tuple1_map a l g x.
Proof.
  intro h. induction l as [| b l ih] in a, x |- *. all: cbn.
  - apply Elmap_ext. assumption.
  - destruct x as [x xs]. rewrite ih. erewrite Elmap_ext. all: eauto.
Qed.

Lemma tuple_map_id sh X (x : tuple sh X) :
  tuple_map sh (λ x, x) x = x.
Proof.
  destruct sh.
  - reflexivity.
  - apply tuple1_map_id.
Qed.

Lemma tuple_map_comp sh X Y Z (f : X → Y) (g : Y → Z) (x : tuple sh X) :
  tuple_map sh g (tuple_map sh f x) = tuple_map sh (λ x, g (f x)) x.
Proof.
  destruct sh.
  - reflexivity.
  - apply tuple1_map_comp.
Qed.

Lemma tuple_map_ext sh X Y (f g : X → Y) (x : tuple sh X) :
  f =₁ g →
  tuple_map sh f x = tuple_map sh g x.
Proof.
  intro h. destruct sh.
  - reflexivity.
  - apply tuple1_map_ext. assumption.
Qed.

Lemma tuple_map_comp_ext sh X Y Z (f : X → Y) (g : Y → Z) (h : X → Z)
  (x : tuple sh X) :
  (∀ x, g (f x) = h x) →
  tuple_map sh g (tuple_map sh f x) = tuple_map sh h x.
Proof.
  intro e. rewrite tuple_map_comp. apply tuple_map_ext. exact e.
Qed.

#[export]
Instance Functor_tuple sh : Functor (tuple sh).
Proof.
  constructor.
  - intros X x. apply tuple_map_id.
  - intros X Y Z f g x. apply tuple_map_comp.
Qed.

#[export]
Instance Eq1Functor_tuple sh : Eq1Functor (tuple sh).
Proof.
  constructor.
  - apply Functor_tuple.
  - intros X Y f g h x. apply tuple_map_ext. assumption.
Defined.

(** A Boolean predicate holds on all members of a tuple *)

Fixpoint onEl {t X} (p : X → bool) : El t X → bool :=
  match t with
  | t_term => p
  | t_base _ => λ _, true
  | t_func F t => allb (onEl p)
  end.

Fixpoint tuple1_allb (a : type) (sh : shape) {X} (p : X → bool) :
  tuple1 a sh X → bool :=
  match sh with
  | [] => onEl p
  | b :: sh => λ '(x, xs), onEl p x && tuple1_allb b sh p xs
  end.

Definition tuple_allb {sh : shape} {X} (p : X → bool) : tuple sh X → bool :=
  match sh with
  | [] => λ _, true
  | a :: sh => tuple1_allb a sh p
  end.

Lemma Elmap_ext_all a X Y (p : X → bool) (f g : X → Y) (x : El a X) :
  (∀ x, p x = true → f x = g x) →
  onEl p x = true →
  Elmap a f x = Elmap a g x.
Proof.
  intros e h.
  induction a. all: cbn. 1,2: auto.
  cbn in *. apply fmap_ext_mem.
  rewrite allb_forall in h. eauto.
Qed.

Lemma tuple1_map_ext_all a sh X Y (p : X → bool) (f g : X → Y)
  (x : tuple1 a sh X) :
  (∀ x, p x = true → f x = g x) →
  tuple1_allb a sh p x = true →
  tuple1_map a sh f x = tuple1_map a sh g x.
Proof.
  intros h. induction sh as [| b sh ih] in a, x |- *. all: cbn.
  - apply Elmap_ext_all. assumption.
  - destruct x as [x xs]. intro e.
    rewrite andb_true_iff in e. destruct e as [hx hxs].
    erewrite Elmap_ext_all with (p := p). 2,3: eassumption.
    rewrite ih. 2: assumption.
    reflexivity.
Qed.

Lemma tuple_map_ext_all sh X Y (p : X → bool) (f g : X → Y) (x : tuple sh X) :
  (∀ x, p x = true → f x = g x) →
  tuple_allb p x = true →
  tuple_map sh f x = tuple_map sh g x.
Proof.
  intros h e. destruct sh. all: cbn.
  - reflexivity.
  - eapply tuple1_map_ext_all. all: eassumption.
Qed.

(** Curried functions over tuples *)

Section Curried.

  Context {X : Type}.

  Fixpoint cfun1 (a : type) (sh : shape) (R : Type) : Type :=
    match sh with
    | [] => El a X → R
    | b :: sh => El a X → cfun1 b sh R
    end.

  Definition cfun (sh : shape) (R : Type) : Type :=
    match sh with
    | [] => R
    | a :: sh => cfun1 a sh R
    end.

  Fixpoint capply1 {R} a sh : cfun1 a sh R → tuple1 a sh X → R :=
    match sh with
    | [] => λ f x, f x
    | b :: sh => λ f '(x, xs), capply1 b sh (f x) xs
    end.

  Definition capply {R sh} : cfun sh R → tuple sh X → R :=
    match sh with
    | [] => λ r _, r
    | a :: sh => capply1 a sh
    end.

  Fixpoint curry1 {R} a sh : (tuple1 a sh X → R) → cfun1 a sh R :=
    match sh with
    | [] => λ f x, f x
    | b :: sh => λ f x, curry1 b sh (λ xs, f (x, xs))
    end.

  Definition curry {R sh} : (tuple sh X → R) → cfun sh R :=
    match sh with
    | [] => λ f, f tt
    | a :: sh => curry1 a sh
    end.

  Lemma capply1_curry1 {R} a sh (f : tuple1 a sh X → R) x :
    capply1 a sh (curry1 a sh f) x = f x.
  Proof.
    induction sh as [| b sh ih] in a, f, x |- *.
    - reflexivity.
    - cbn in *. destruct x as [x xs]. apply ih.
  Qed.

  Lemma capply_curry {R} sh (f : tuple sh X → R) x :
    capply (curry f) x = f x.
  Proof.
    destruct sh.
    - destruct x. reflexivity.
    - cbn. apply capply1_curry1.
  Qed.

  (** [∀ x1 ... xn, K (x1, ..., xn)] *)
  Fixpoint under_tuple1 a sh : (tuple1 a sh X → Prop) → Prop :=
    match sh with
    | [] => λ K, ∀ x, K x
    | b :: sh => λ K, ∀ x, under_tuple1 b sh (λ xs, K (x, xs))
    end.

  Definition under_tuple {sh} : (tuple sh X → Prop) → Prop :=
    match sh with
    | [] => λ K, K tt
    | a :: sh => under_tuple1 a sh
    end.

  Lemma under_tuple1_iff a sh K :
    under_tuple1 a sh K ↔ ∀ x, K x.
  Proof.
    induction sh as [| b sh ih] in a, K |- *. all: cbn.
    - reflexivity.
    - split.
      + intros h [x xs]. specialize (h x). rewrite ih in h. apply h.
      + intros h x. apply ih. auto.
  Qed.

  Lemma under_tuple_iff sh K :
    under_tuple (sh := sh) K ↔ ∀ x, K x.
  Proof.
    destruct sh. all: cbn.
    - split.
      + intros h []. exact h.
      + auto.
    - apply under_tuple1_iff.
  Qed.

End Curried.

(** Component-wise equality on tuples *)

Fixpoint eq_tuple1 {a sh X} :=
  match sh return tuple1 a sh X → tuple1 a sh X → Prop with
  | [] => λ u v, u = v
  | s :: sh => λ '(u, us) '(v, vs), u = v ∧ eq_tuple1 us vs
  end.

Definition eq_tuple {sh X} :=
  match sh return tuple sh X → tuple sh X → Prop with
  | [] => λ _ _, True
  | t :: sh => eq_tuple1
  end.

Lemma eq_tuple1_iff a sh X (u v : tuple1 a sh X) :
  eq_tuple1 u v ↔ u = v.
Proof.
  induction sh as [| t sh ih] in a, u, v |- *. all: cbn in *.
  - reflexivity.
  - destruct u as [u us], v as [v vs].
    rewrite ih. firstorder congruence.
Qed.

Lemma eq_tuple_iff sh X (u v : tuple sh X) :
  eq_tuple u v ↔ u = v.
Proof.
  destruct sh as [| t sh]. all: cbn in *.
  - destruct u, v. firstorder reflexivity.
  - apply eq_tuple1_iff.
Qed.

(** Threaded version *)

Fixpoint eq_tuple1_k {a sh X} :=
  match sh return tuple1 a sh X → tuple1 a sh X → Prop → Prop with
  | [] => λ u v K, u = v → K
  | s :: sh => λ '(u, us) '(v, vs) K, u = v → eq_tuple1_k us vs K
  end.

Definition eq_tuple_k {sh X} :=
  match sh return tuple sh X → tuple sh X → Prop → Prop with
  | [] => λ _ _ K, K
  | t :: sh => eq_tuple1_k
  end.

Lemma eq_tuple1_k_iff a sh X (u v : tuple1 a sh X) K :
  eq_tuple1_k u v K ↔ (eq_tuple1 u v → K).
Proof.
  induction sh as [| t sh ih] in a, u, v |- *. all: cbn in *.
  - reflexivity.
  - destruct u as [u us], v as [v vs].
    rewrite ih. firstorder.
Qed.

Lemma eq_tuple_k_iff sh X (u v : tuple sh X) K :
  eq_tuple_k u v K ↔ (u = v → K).
Proof.
  destruct sh as [| t sh]. all: cbn in *.
  - destruct u, v. firstorder.
  - rewrite eq_tuple1_k_iff. rewrite eq_tuple1_iff. reflexivity.
Qed.
