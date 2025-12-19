Require Import class auxtactics.
Require Import spbase.
From Coq Require Import RelationClasses Lia.
Require Import sflib.
(* Axioms *)
From Coq Require Import FunctionalExtensionality.

(* Ale *)

Definition Ale {D} {T: D -> Type}
  {tle: forall d, T d -> T d -> Prop}
  {PT: forall d, PreOrder (tle d)}
  {A : (D -> Type) -> Type}
  {SA: SPFunctor A}
  (a1 a2: A T) : Prop :=
  rel tle a1 a2.

Open Scope arity_scope.

Theorem eq_ar {D} {T: D -> Type}
  {A : (D -> Type) -> Type}
  {SA: SPFunctor A} :
  forall (a1 a2: A T),
  a1 = a2 <-> a1 == a2.
Proof.
  split; i.
  - subst. rj2. destruct (NT _ a2). econs. auto.
  - rj2 H; depdes_ H. apnt. rewrite <- x0. rewrite <- x. f_equal.
    apply functional_extensionality_dep. i. apply functional_extensionality. i. auto.
Qed.

#[export] Program Instance Aeq_Reflexive {D} {T: D -> Type}
  {A : (D -> Type) -> Type}
  {SA: SPFunctor A} :
  Reflexive (@Aeq _ T _ _).
Next Obligation.
  apply eq_ar. auto.
Qed.

#[export] Program Instance Aeq_Symmetric {D} {T: D -> Type}
  {A : (D -> Type) -> Type}
  {SA: SPFunctor A} :
  Symmetric (@Aeq _ T _ _).
Next Obligation.
  apply eq_ar in H. apply eq_ar. auto.
Qed.

#[export] Program Instance Aeq_Transitive {D} {T: D -> Type}
  {A : (D -> Type) -> Type}
  {SA: SPFunctor A} :
  Transitive (@Aeq _ T _ _).
Next Obligation.
  apply eq_ar in H, H0. apply eq_ar. subst. auto.
Qed.

#[export] Program Instance Ale_Reflexive {D} {T: D -> Type}
  {tle: forall d, T d -> T d -> Prop}
  {PT: forall d, PreOrder (tle d)}
  {A : (D -> Type) -> Type}
  {SA: SPFunctor A} :
  Reflexive Ale.
Next Obligation.
  unfold Ale. rj2. destruct (NT _ x). econs. i.
  apply (PT i).
Qed.

#[export] Program Instance Ale_Transitive {D} {T: D -> Type}
  {tle: forall d, T d -> T d -> Prop}
  {PT: forall d, PreOrder (tle d)}
  {A : (D -> Type) -> Type}
  {SA: SPFunctor A} :
  Transitive Ale.
Next Obligation.
  eapply rel_preserves_transitivity_nv. intro.
  - apply (PT j).
  - apply H.
  - apply H0.
Qed.

#[export] Program Instance Ale_PreOrder {D} {T: D -> Type}
  {tle: forall d, T d -> T d -> Prop}
  {PT: forall d, PreOrder (tle d)}
  {A : (D -> Type) -> Type}
  {SA: SPFunctor A} :
  PreOrder Ale.

#[export] Program Instance Ale_Poset {D} {T: D -> Type}
  {tle: forall d, T d -> T d -> Prop}
  {PT: forall d, Poset (tle d)}
  {A : (D -> Type) -> Type}
  {SA: SPFunctor A} :
  Poset (@Ale _ T _ _ _ _).
Next Obligation.
  rj2 H H0. depdes_ H H0. elimex.
  apnt. rewrite <- x. rewrite <- x2. elimex1.
  apply (PT x0); auto.
Qed.

Close Scope arity_scope.