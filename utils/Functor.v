From SulfurUtils Require Import Generalities Copies.
From Stdlib Require Import Utf8 List Bool.
Import ListNotations.

Set Universe Polymorphism.
Set Default Goal Selector "!".

(* This files defines utils about functors *)
Class FMap (F : Type → Type) :=
  fmap : ∀ {X Y : Type}, (X → Y) → (F X → F Y).

Arguments fmap (F) {_ _ _}.

Class Functor (F : Type → Type) `{FMap F} := {
  func_id : ∀ {X}, fmap F (λ (x : X), x) =₁ (λ x, x) ;

  func_comp :
    ∀ {X Y Z} (f : X → Y) (g : Y → Z),
      (λ x, fmap F g (fmap F f x)) =₁ fmap F (λ x, g (f x))
}.

Class Eq1Functor (F : Type → Type) `{FMap F} := {
  is_func :: Functor F ;
  rew_eq1 {X Y} :: Proper (@eq1 X Y ==> eq1) (fmap F)
}.

(** Functors with membership predicates *)
Class MemFunctor (F : Type → Type) := {
  mem_fmap :: FMap F ;
  mem_functor :: Eq1Functor F ;
  mem : ∀ {X}, X → F X → Prop ;
  allb : ∀ {X}, (X → bool) → F X → bool ;
  allb_forall :
    ∀ X p (x : F X), allb p x = true ↔ (∀ y, mem y x → p y = true) ;
  fmap_ext_mem :
    ∀ X Y (f g : X → Y) x, (∀ y, mem y x → f y = g y) → fmap F f x = fmap F g x
}.

(** Examples of functors (some using copies) *)

(** Identity functor *)
#[export] Instance FMapId : FMap (λ (X : Type), X) :=
  λ _ _ f, f.

#[export] Instance FId : Eq1Functor (λ X, X).
Proof.
  constructor.
  - constructor. all: cbv. all: auto.
  - cbv. auto.
Qed.

(** Constant functor *)
#[export] Instance FMapConst (C : Type) : FMap (λ _, C) :=
  λ _ _ _ c, c.

#[export] Instance FConst (C : Type) : Eq1Functor (λ _, C).
Proof.
  constructor.
  - constructor. all: cbv. all: auto.
  - cbv. auto.
Qed.

(** Composition of functors *)
#[export] Instance FMapComp {F G} `{Functor F} `{Functor G} :
  FMap (λ X, F (G X)) :=
  λ X Y f x, fmap F (fmap G f) x.

#[export] Instance FComp {F G} `{Eq1Functor F} `{Eq1Functor G} :
  Eq1Functor (λ X, F (G X)).
Proof.
  constructor.
  - constructor.
    + intros X x. unfold fmap, FMapComp.
      erewrite rew_eq1. 2: apply func_id.
      apply func_id.
    + intros X Y Z f g x. unfold fmap, FMapComp.
      rewrite func_comp. apply rew_eq1. intros y.
      apply func_comp.
  - intros X Y f g e x. unfold fmap, FMapComp.
    apply rew_eq1. apply rew_eq1. assumption.
Qed.

(* At one point, we need a natural transformation but from a product functor,
  which makes everything not curryfied. We express what is a natural
  transformation from a product functor but with a curryfied version
*)
Class NatFromProd {F G H : Type → Type}
  `{Functor F} `{Functor G} `{Functor H}
  (η : forall X, F X → G X → H X) :=
{
  naturality_prod : ∀ {X Y} (f : X → Y) (xF : F X) (xG :  G X),
    fmap H f (η X xF xG) = η Y (fmap F f xF) (fmap G f xG)
}.

(* Maybe at some point it will be interesting to make the general definition of
  a natural transformation and say that this is a particular case?
*)

(** Lists *)
#[export] Instance FMapList : FMap list := lmap.
#[export] Instance Flist : Eq1Functor list.
Proof.
  constructor. 1: constructor.
  all: cbv - [ lmap ].
  - apply map_id.
  - apply map_map.
  - apply map_ext.
Qed.

#[export, refine]
Instance MemFunctorList : MemFunctor list := {
  mem := lin ;
  allb := lforallb
}.
Proof.
  - apply forallb_forall.
  - intros. apply map_ext_Forall. rewrite Forall_forall. assumption.
Defined.

#[export] Instance FMapOption : FMap option := omap.
#[export] Instance FOption : Eq1Functor option.
Proof.
  constructor. 1: constructor.
  all: cbv - [ omap ].
  - apply option_map_id.
  - apply option_map_comp.
  - intros. apply option_map_ext. assumption.
Qed.

#[export, refine]
Instance MemFunctorOption : MemFunctor option := {
  mem := λ X y o, o = Some y ;
  allb := oallb
}.
Proof.
  - apply option_allb_forall.
  - intros. apply option_map_ext_all. rewrite option_all_forall. assumption.
Defined.

(** Product of functors *)
#[export] Instance FMapProd F G `{FMap F} `{FMap G} :
  FMap (λ X, (F X * G X)%type) :=
  λ X Y (f : X → Y) '(xf, xg), (fmap F f xf, fmap G f xg).

#[export] Instance FProd F G `{Functor F} `{Functor G} :
  Functor (λ X, (F X * G X)%type).
Proof.
  constructor. all: unfold fmap, FMapProd.
  - intros X [x y]. rewrite 2!func_id. reflexivity.
  - intros X Y Z f g [x y]. rewrite 2!func_comp. reflexivity.
Qed.

#[export] Instance Eq1FProd F G `{Eq1Functor F} `{Eq1Functor G} :
  Eq1Functor (λ X, (F X * G X)%type).
Proof.
  constructor. 1: typeclasses eauto.
  intros X Y f g e [x y].
  unfold fmap, FMapProd.
  f_equal. all: apply rew_eq1. all: assumption.
Qed.
