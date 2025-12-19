From Coq Require Import Program.Equality.

Definition decidable_eq {A : Type}
  (a1 a2 : A) : Set :=
  { a1 = a2 } + { a1 <> a2 }.

Definition unit_decidable_eq :
  forall (a1 a2 : unit), decidable_eq a1 a2.
Proof.
  intros. destruct a1, a2; left; reflexivity.
Qed.
Definition bool_decidable_eq :
  forall (a1 a2 : bool), decidable_eq a1 a2.
Proof.
  intros. destruct a1, a2; try solve [left; reflexivity]; right; intro; inversion H.
Qed.

Definition sum_decidable_eq {A1 A2 : Type}
  (DEC_EQ1 : forall (a11 a12 : A1), decidable_eq a11 a12)
  (DEC_EQ2 : forall (a21 a22 : A2), decidable_eq a21 a22) :
  forall (a1 a2 : A1 + A2), decidable_eq a1 a2.
Proof.
  intros. destruct a1, a2; try solve [right; intro; inversion H].
  - specialize (DEC_EQ1 a a0). destruct DEC_EQ1.
    * subst. left. reflexivity.
    * right. intro. apply n. inversion H. reflexivity.
  - specialize (DEC_EQ2 a a0). destruct DEC_EQ2.
    * subst. left. reflexivity.
    * right. intro. apply n. inversion H. reflexivity.
Qed.
Definition sigma_decidable_eq {A : Type} {A1 : A -> Type}
  (DEC_EQ : forall (a1 a2 : A), decidable_eq a1 a2)
  (DEC_EQ1 : forall (a : A) (a11 a12 : A1 a), decidable_eq a11 a12) :
  forall (a1 a2 : { a : A & A1 a }), decidable_eq a1 a2.
Proof.
  intros. destruct a1, a2.
  specialize (DEC_EQ x x0). destruct DEC_EQ.
  - subst.
    specialize (DEC_EQ1 x0 a a0). destruct DEC_EQ1.
    * subst. left. reflexivity.
    * right. intro. apply n. clear n. dependent destruction H. reflexivity.
  - right. intro. apply n. inversion H. reflexivity.
Qed.
Definition prod_decidable_eq {A1 A2 : Type}
  (DEC_EQ1 : forall (a11 a12 : A1), decidable_eq a11 a12)
  (DEC_EQ2 : forall (a21 a22 : A2), decidable_eq a21 a22) :
  forall (a1 a2 : A1 * A2), decidable_eq a1 a2.
Proof.
  intros. destruct a1, a2.
  specialize (DEC_EQ1 a a1). specialize (DEC_EQ2 a0 a2).
  destruct DEC_EQ1, DEC_EQ2; subst; try solve [left; reflexivity]; right;
  intro; apply n; inversion H; reflexivity.
Qed.