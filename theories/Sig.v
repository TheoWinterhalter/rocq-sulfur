From Stdlib Require Import Utf8.
From Sulfur Require Import Prelude.

(** This file defines the notion of abstract signature of a language. *)

(** Argument types over a set of base types and a set of functors. *)
Inductive arg_ty {base} :=
| AT_base (b : base)
| AT_term
| AT_list (t : arg_ty)
| AT_bind (t : arg_ty).

Derive NoConfusion NoConfusionHom for arg_ty.

(** Kind of an expression (this is used in both parameterized syntax and
    explicit syntax). *)
Inductive kind {base} :=
| (** Term. *)
  Kt : kind
| (** Constructor argument. *)
  Ka : @arg_ty base -> kind
| (** List of constructor arguments. *)
  Kal : list (@arg_ty base) -> kind.

Derive NoConfusion NoConfusionHom for kind.

(** Signatures for abstract grammars. *)
Record signature :=
{ (** The set of base types,
      e.g. [Inductive base := BUnit | BBool | BNat]. *)
  base : Type
; (** [base] is enumarable. *)
  base_Enum : Enum base
; (** The actual type that each base type represents,
      e.g. a mapping BNat => nat ; BBool => bool ; BUnit => unit. *)
  eval_base : base -> Type

; (** The set of _non variable_ constructors,
      e.g. [Inductive ctor := CApp | CLam]. *)
  ctor : Type
; (** Enumartion for [ctor]. *)
  ctor_Enum : Enum ctor
; (** The number and types of the arguments of each constructor. *)
  ctor_type : ctor -> list (@arg_ty base) }.

Arguments base {s}.
Arguments base_Enum {s}.
Arguments eval_base {s}.
Arguments ctor {s}.
Arguments ctor_Enum {s}.
Arguments ctor_type {s}.

Existing Class signature.

Instance base_EqDec {s} : EqDec (base (s := s)).
Proof.
  unshelve eapply enum_eqdec.
  apply base_Enum.
Qed.

Instance ctor_EqDec {s} : EqDec (ctor (s := s)).
Proof.
  unshelve eapply enum_eqdec.
  apply ctor_Enum.
Qed.
