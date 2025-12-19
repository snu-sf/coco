Require Import general_def.
From Coq Require Import Lia.
Require Import sflib.
(* Axioms *)
From Coq Require Import FunctionalExtensionality.

Fixpoint applyn {A} (f : A -> A) (n: nat) x :=
  match n with
  | 0 => x
  | S m => f (applyn f m x)
  end.

Lemma applyn_add {A} (f : A -> A) :
  forall n m s, (applyn f n) (applyn f m s) = applyn f (n + m) s.
Proof.
  induction n; i; ss.
  rewrite <- IHn. ss.
Qed.
Lemma applyn_comm {A} (f : A -> A) :
  forall n m s, (applyn f n) (applyn f m s) = (applyn f m) (applyn f n s).
Proof.
  i. do 2 rewrite applyn_add. f_equal. nia.
Qed.
Lemma applyn_prepost {A} (f : A -> A) :
  forall n s, f (applyn f n s) = applyn f n (f s).
Proof.
  i. pose proof (applyn_add f n 1). ss. rewrite H. clear H.
  replace (n+1) with (S n) by nia. ss.
Qed.

Definition applyn_fx {A} (f : A -> A) :
  forall (n : nat) a (FIX : f a = a), applyn f n a = a.
Proof.
  induction n; ss. i. rewrite <- FIX. rewrite IHn; rewrite FIX; auto.
Qed.
Definition applyn_unique_fx {A} (f : A -> A) :
  forall (n : nat) (UNIQUE_FX : unique_fx (applyn f n)), unique_fx f.
Proof.
  induction n; unfold unique_fx; i; ss.
  - apply UNIQUE_FX; ss.
  - pose proof (applyn_fx f (S n) _ fx1). pose proof (applyn_fx f (S n) _ fx2). auto.
Qed.