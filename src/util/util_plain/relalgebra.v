From Coq Require Import RelationClasses Lia.
Require Import sflib.

Definition Rel1 (A : Type) : Type := A -> Prop.
Definition Rel2 (A B : Type) : Type := A -> B -> Prop.
Definition Rel3 (A B C : Type) : Type := A -> B -> C -> Prop.
Definition Rel4 (A B C D : Type) : Type := A -> B -> C -> D -> Prop.
Definition Rel5 (A B C D E : Type) : Type := A -> B -> C -> D -> E -> Prop.

Definition rel_composition {A B C}
  (R1 : Rel2 A B)
  (R2 : Rel2 B C) :
  Rel2 A C :=
  fun a c =>
    exists (b : B), R1 a b /\ R2 b c.

Fixpoint rel_power {A}
  (R1 : Rel2 A A) (n : nat) : Rel2 A A :=
  match n with
  | O => eq
  | S n' => rel_composition (rel_power R1 n') R1
  end.
Fixpoint rel_power_1 {A}
  (R1 : Rel2 A A) (n : nat) : Rel2 A A :=
  match n with
  | O => R1
  | S n' => rel_composition (rel_power_1 R1 n') R1
  end.
Definition compn {A}
  (R1 : Rel2 A A) (n : nat) : Rel2 A A :=
  match n with
  | O => eq
  | S n' => rel_power_1 R1 n'
  end.

Lemma rel_power_iff_compn {A}
  (R1 : Rel2 A A) (n : nat) :
  forall a b, rel_power R1 n a b <-> compn R1 n a b.
Proof.
  induction n; split; i; ss.
  - destruct n; ss.
    + destruct H as [c [H1 H2]]. subst. auto.
    + destruct H as [c [H1 H2]].
      eexists. split; eauto. apply IHn. auto.
  - destruct n; ss.
    + eexists. split; eauto.
    + destruct H as [c [H1 H2]].
      eexists. split; eauto. apply IHn. auto.
Qed.

Lemma rel_power_prepost {A} (R1 : Rel2 A A) :
  forall n a b, (rel_composition R1 (rel_power R1 n)) a b <-> (rel_composition (rel_power R1 n) R1) a b.
Proof.
  induction n; split; i; ss; unfold rel_composition in *;
  try solve [des; subst; eauto].
  - des. exists b1. split; ss. apply IHn. eauto.
  - destruct H. destruct H. apply IHn in H. des; eauto.
Qed.
Lemma rel_power_add {A} (R1 : Rel2 A A) :
  forall n m a b, (rel_composition (rel_power R1 n) (rel_power R1 m)) a b <-> (rel_power R1 (m + n)) a b.
Proof.
  induction n; i; ss.
  - replace (m + 0) with m by nia.
    split; i; unfold rel_composition in *; des; subst; eauto.
  - split; i.
    + destruct H as [c [H1 H2]].
      apply rel_power_prepost in H1. destruct H1 as [d [H11 H12]].
      replace (m + S n) with ((S m) + n) by nia. ss.
      apply rel_power_prepost. eexists. split; eauto.
      apply IHn. eexists. eauto.
    + replace (m + S n) with ((S m) + n) in H by nia. ss.
      apply rel_power_prepost in H. destruct H as [c [H1 H2]].
      apply IHn in H2. destruct H2 as [d [H21 H22]].
      eexists. split; eauto.
      apply rel_power_prepost. eexists. eauto.
Qed.
Lemma rel_power_comm {A} (R1 : Rel2 A A) :
  forall n m a b, (rel_composition (rel_power R1 n) (rel_power R1 m)) a b <-> (rel_composition (rel_power R1 m) (rel_power R1 n)) a b.
Proof.
  i. do 2 rewrite rel_power_add.
  split; i;
  replace (m+n) with (n+m) in * by nia; auto.
Qed.

Lemma compn_add {A} (R1 : Rel2 A A) :
  forall n m a b, (rel_composition (compn R1 n) (compn R1 m)) a b <-> (compn R1 (m + n)) a b.
Proof.
  i. rewrite <-rel_power_iff_compn. rewrite <-rel_power_add.
  split; i;
  destruct H as [c [H1 H2]]; eexists;
  split; apply rel_power_iff_compn; eauto.
Qed.
Lemma compn_comm {A} (R1 : Rel2 A A) :
  forall n m a b, (rel_composition (compn R1 n) (compn R1 m)) a b <-> (rel_composition (compn R1 m) (compn R1 n)) a b.
Proof.
  i. do 2 rewrite compn_add.
  split; i;
  replace (m+n) with (n+m) in * by nia; auto.
Qed.
Lemma compn_prepost {A} (R1 : Rel2 A A) :
  forall n a b, (rel_composition R1 (compn R1 n)) a b <-> (rel_composition (compn R1 n) R1) a b.
Proof.
  i. destruct (compn_comm R1 1 n a b) as [COMM1 COMM2].
  split; i.
  - hexploit COMM1. { destruct H as [c [H1 H2]]; eexists; split; eauto. }
    i. destruct H0 as [c [H1 H2]]; eexists; split; eauto.
  - hexploit COMM2. { destruct H as [c [H1 H2]]; eexists; split; eauto. }
    i. destruct H0 as [c [H1 H2]]; eexists; split; eauto.
Qed.

Definition rel_or {A B}
  (R1 R2 : Rel2 A B) : Rel2 A B :=
  fun a b => R1 a b \/ R2 a b.
Definition rel_ors {A B C}
  (R : C -> Rel2 A B) : Rel2 A B :=
  fun a b => exists c, R c a b.
Definition rel_and {A B}
  (R1 R2 : Rel2 A B) : Rel2 A B :=
  fun a b => R1 a b /\ R2 a b.
Definition rel_ands {A B C}
  (R : C -> Rel2 A B) : Rel2 A B :=
  fun a b => forall c, R c a b.
Definition rel_if {A B}
  (R1 R2 : Rel2 A B) : Rel2 A B :=
  fun a b => R1 a b -> R2 a b.
Definition rel_iff {A B}
  (R1 R2 : Rel2 A B) : Rel2 A B :=
  fun a b => R1 a b <-> R2 a b.
Definition rel_cond {A B} (Cond : bool)
  (R1 R2 : Rel2 A B) : Rel2 A B :=
  if Cond then R1 else R2.
Definition rel_imply {A B}
  (R1 R2 : Rel2 A B) : Prop :=
  forall (a : A) (b : B) (R1ab : R1 a b),
  R2 a b.
Definition rel_equiv {A B}
  (R1 R2 : Rel2 A B) : Prop :=
  rel_imply R1 R2 /\ rel_imply R2 R1.
Definition rel_inv {A B}
  (R : Rel2 A B) : Rel2 B A :=
  fun a b => R b a.

Notation "R1 /R\ R2" := (rel_and R1 R2) (at level 76, left associativity).
Notation "R1 \R/ R2" := (rel_or R1 R2) (at level 77, left associativity).
Notation "R1 -R> R2" := (rel_if R1 R2) (at level 78, right associativity).
Notation "R1 <-R> R2" := (rel_iff R1 R2) (at level 78, right associativity).
Notation "/Rs\ R" := (rel_ands R) (at level 0, no associativity).
Notation "\Rs/ R" := (rel_ors R) (at level 0, no associativity).
Notation "R1 =R> R2" := (rel_imply R1 R2) (at level 79, no associativity).
Notation "R1 <=R> R2" := (rel_equiv R1 R2) (at level 79, no associativity).

#[export] Program Instance rel_imply_Reflexive {A B} :
  Reflexive (@rel_imply A B).
Next Obligation.
  ss.
Qed.

#[export] Program Instance rel_imply_Transitive {A B} :
  Transitive (@rel_imply A B).
Next Obligation.
  ii. auto.
Qed.

Lemma rel_cond_imply {A B} (Cond : bool)
  (R1 R2 : Rel2 A B) :
  rel_cond Cond R1 R2 =R> R1 \R/ R2.
Proof.
  ii. unfold rel_cond, "\R/" in *. des_ifs; eauto.
Qed.

Lemma rel_composition_associative {A B C D}
  (R1 : Rel2 A B)
  (R2 : Rel2 B C)
  (R3 : Rel2 C D) :
  rel_composition (rel_composition R1 R2) R3 <=R> rel_composition R1 (rel_composition R2 R3).
Proof.
  unfold "<=R>", "=R>", rel_composition. split; i; des; eauto.
Qed.

Lemma rel_and_imply1 {A B}
  (R1 R2 : Rel2 A B) :
  R1 /R\ R2 =R> R1.
Proof.
  ii. unfold "/R\" in *. des. ss.
Qed.

Lemma rel_and_imply2 {A B}
  (R1 R2 : Rel2 A B) :
  R1 /R\ R2 =R> R2.
Proof.
  ii. unfold "/R\" in *. des. ss.
Qed.

Lemma rel_ands_imply {A B C}
  (R : C -> Rel2 A B)
  (c : C) :
  /Rs\ R =R> R c.
Proof.
  ii. unfold "/Rs\" in *. ss.
Qed.

Lemma rel_or_imply1 {A B}
  (R1 R2 : Rel2 A B) :
  R1 =R> R1 \R/ R2.
Proof.
  ii. unfold "\R/" in *. eauto.
Qed.

Lemma rel_or_imply2 {A B}
  (R1 R2 : Rel2 A B) :
  R2 =R> R1 \R/ R2.
Proof.
  ii. unfold "\R/" in *. eauto.
Qed.

Lemma rel_ors_imply {A B C}
  (R : C -> Rel2 A B)
  (c : C) :
  R c =R> \Rs/ R.
Proof.
  ii. unfold "\Rs/" in *. eauto.
Qed.

Lemma rel_inv_involutive {A B}
  (R : Rel2 A B) :
  rel_inv (rel_inv R) = R.
Proof.
  unfold rel_inv. eauto.
Qed.