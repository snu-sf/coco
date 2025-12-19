Require Import sflib.

Definition copairing_gen {T} {E} {D : E -> Type} (f : forall e : E, (D e) -> T) :
    ({ e : E & D e }) -> T :=
  fun x => match x with
    | existT _ e d => f e d
  end.
Definition copairing {T} {D1 D2} (f1: D1 -> T) (f2: D2 -> T) :
    (D1 + D2) -> T :=
  fun x => match x with
    | inl x' => f1 x'
    | inr x' => f2 x'
  end.
Notation "p <cp> q" := (copairing p q) (at level 71, left associativity).

Definition unique_fx {A : Type} (f: A -> A) : Prop := forall
  (a1 a2 : A)
  (fx1 : f a1 = a1)
  (fx2 : f a2 = a2),
  a1 = a2.

Definition unique_fxP {A : Type} (P: A -> Prop) (f: A -> A) : Prop := forall
  (a1 a2 : A)
  (Pa1 : P a1)
  (Pa2 : P a2)
  (fx1 : f a1 = a1)
  (fx2 : f a2 = a2),
  a1 = a2.

Theorem incl_preserves_unique_fx {X X'} : forall
  (F : X -> X)
  (F': X' -> X')
  (incl : X' -> X)
  (incl_inj : forall x1 x2, incl x1 = incl x2 -> x1 = x2)
  (commute : forall x',
    incl (F' x') = F (incl x')
  )
  (UniqueFx : unique_fx F),
  unique_fx F'.
Proof.
  i. unfold unique_fx in *.
  i. apply incl_inj. apply UniqueFx.
  { rewrite <- (commute a1). rewrite fx1. eauto. }
  { rewrite <- (commute a2). rewrite fx2. eauto. }
Qed.

Theorem incl_preserves_unique_fxP {X X'} : forall
  (P : X -> Prop)
  (F : X -> X)
  (F': X' -> X')
  (incl : X' -> X)
  (incl_P : forall x, P (incl x))
  (incl_inj : forall x1 x2, incl x1 = incl x2 -> x1 = x2)
  (commute : forall x',
    incl (F' x') = F (incl x')
  )
  (UniqueFx : unique_fxP P F),
  unique_fx F'.
Proof.
  i. unfold unique_fx, unique_fxP in *.
  i. apply incl_inj. apply UniqueFx; auto.
  { rewrite <- (commute a1). rewrite fx1. eauto. }
  { rewrite <- (commute a2). rewrite fx2. eauto. }
Qed.

Theorem proof_irrl_proj_incl {A} {P:Prop} : forall
  (proof_irrl : forall p1 p2 : P, p1 = p2)
  (x x' : {x : A | P} )
  (proj_eq : proj1_sig x = proj1_sig x'),
  x = x'.
Proof.
  i. destruct x, x'.
  ss. subst. rewrite (proof_irrl p p0).
  ss.
Qed.