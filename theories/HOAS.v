(** Higher-order presentation of rules

  Meta-variables are abstracted as functions.

*)

From Stdlib Require Import Utf8 String.
From Sulfur Require Import Prelude Sig Renamings.
From Sulfur Require Import ParamSyntax Judgments ConcreteSyntax.
From Sulfur Require Import JdgShape JdgDesc.
From SulfurUtils Require Import Functor Copies.

Set Default Goal Selector "!".

Section Main.

  Context {sig : signature} {T : Type} {sh : Shapes}.

  (* Term in any scope *)
  Definition hterm := ∀ s, mexpr Kt s.

  (* [n]-ary [hterm] *)
  Definition hterm_n n :=
    nary n hterm hterm.

  Fixpoint hmvar_aux (k : mvar) n (l : list hterm) : hterm_n n :=
    match n with
    | 0 => λ s, M_mvar s k (lmap (λ t, t s) l)
    | S n => λ x, hmvar_aux k n (x :: l)
    end.

  (* Meta-variable [k], arity [n] *)
  Definition hmvar (k : mvar) n : hterm_n n :=
    hmvar_aux k n [].

  Fixpoint harg (a : arg_ty) :=
    match a with
    | AT_base b => eval_base b
    | AT_term => hterm
    | AT_bind a => hterm → harg a
    end.

  Fixpoint curry (l : list arg_ty) :=
    match l with
    | [] => hterm
    | a :: l => harg a → curry l
    end.

  (** [hvar_idx d s] is [Some (s - S d)] when [d < s]: the index, at scope
    [s], of the variable bound at depth [d]. By recursion rather than
    [Nat.sub], which the plugin keeps folded (see [csub]).
  *)
  Fixpoint hvar_idx (d s : nat) : option nat :=
    match s with
    | 0 => None
    | S s =>
      match d with
      | 0 => Some s
      | S d => hvar_idx d s
      end
    end.

  Lemma hvar_idx_lt {d s i} :
    hvar_idx d s = Some i →
    i < s.
  Proof.
    induction d as [| d ih] in s, i |- *.
    all: destruct s as [| s]. all: cbn. all: intro h.
    all: try discriminate.
    - injection h as <-. lia.
    - apply ih in h. lia.
  Qed.

  Definition hdummy {s} : mexpr Kt s :=
    M_mvar s 0 [].

  (** The variable bound at depth [d], as a term: index [s - S d] at any
    scope [s > d], a dummy below (well-scoped HOAS never gets there).
    A binder entered at scope [s] binds the variable of depth [s].
  *)
  Definition hvar (d : nat) : hterm :=
    λ s,
      match hvar_idx d s as o return hvar_idx d s = o → mexpr Kt s with
      | Some i => λ h, M_var s i (hvar_idx_lt h)
      | None => λ _, hdummy
      end eq_refl.

  Fixpoint harg_inst s (a : arg_ty) : harg a → mexpr (Ka a) s :=
    match a with
    | AT_base b => λ x, M_abase _ _ x
    | AT_term => λ t, M_aterm _ (t s)
    | AT_bind a => λ b, M_abind _ (harg_inst _ a (b (hvar s)))
    end.

  Fixpoint hctor_aux (l : list arg_ty) : ((∀ s, mexpr (Kal l) s) → hterm) → curry l :=
    match l with
    | [] => λ f, f (λ s, M_al_nil _)
    | a :: l =>
      λ f x, hctor_aux l (λ al, f (λ s, M_al_cons _ (harg_inst _ _ x) (al s)))
    end.

  (* Constructor applied to its arguments *)
  Definition hctor (c : ctor) : curry (ctor_type c) :=
    hctor_aux _ (λ f s, M_ctor _ c (f s)).

  Definition rp_ty p :=
    match p with
    | rp_term n => hterm_n n
    | rp_param A => A
    end.

  Fixpoint hfun ps R :=
    match ps with
    | [] => R
    | p :: ps => rp_ty p → hfun ps R
    end.

  (* Apply an [hfun] to meta-variables starting from [k] *)
  Fixpoint happly {R} ps (k : mvar) : hfun ps R → params ps → R :=
    match ps with
    | [] => λ x _, x
    | rp_term n :: ps => λ f, happly ps (S k) (f (hmvar k n))
    | rp_param A :: ps => λ f x, happly ps k (f (pfst x)) (psnd x)
    end.

  Definition hjdg_ty i : Type :=
    tuple (sh_jdg i) hterm.

  Definition hdecl : Type :=
    tuple sh_decl hterm.

  Definition hjdg {i} : cfun (sh_jdg i) (hjdg_ty i) :=
    JdgShape.curry idfun.

  Definition hprem :=
    ∀ s, hctx s → premise_desc (T := T).

  Definition hjp {i} (j : hjdg_ty i) : hprem :=
    λ s Δ, pd_jdg i Δ (jmap (λ t, t s) j).

  Definition hext (d : hdecl) (P : hterm → hprem) : hprem :=
    λ s Δ, P (hvar s) (S s) (mcons (dmap (λ t, t (s +' 0)) d) Δ).

  Definition hpred n (P : nary n T (ctx T → Prop)) : hprem :=
    λ _ _, pd_pred n P.

  Definition hrule {i} name ps (pr_cl : hfun ps (list hprem * hjdg_ty i))
  : rule_desc (sh_at i) := {|
    rd_name := name ;
    rd_params := ps ;
    rd_premises := λ x, lmap (λ p, p 0 mnil) (pfst (happly ps 0 pr_cl x)) ;
    rd_conclusion := λ x, jmap (λ t, t 0) (psnd (happly ps 0 pr_cl x))
  |}.

End Main.

Coercion hjp : hjdg_ty >-> hprem.
