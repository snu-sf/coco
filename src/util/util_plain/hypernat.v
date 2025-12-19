Require Import class strong_em_def.
From Coq Require Import RelationClasses Lia PeanoNat ConstructiveEpsilon ClassicalFacts.
Require Import sflib.

Declare Scope hnat_scope.
Delimit Scope hnat_scope with hnat.

(* hnat for hypernatural numbers *)
Inductive hnat : Set :=
  | fnt (n : nat) : hnat
  | infinity : hnat.
Definition nat_to_hnat (n : nat) : hnat :=
  fnt n.
Coercion nat_to_hnat : nat >-> hnat.

Definition ffnt {A: Type} (f : A -> nat) (a : A) : hnat :=
  fnt (f a).

Definition Hnle (a1 a2: hnat) : Prop :=
  match a1, a2 with
  | _, infinity => True
  | infinity, fnt _ => False
  | fnt t1, fnt t2 => (t1 <= t2)%nat
end.

Notation "o1 <= o2" := (Hnle o1 o2) (at level 70, no associativity) : hnat_scope.

Theorem Hnle_nle :
  forall (a1 a2 : nat), a1 <= a2 <-> Hnle (fnt a1) (fnt a2).
Proof.
  ss.
Qed.
#[export] Hint Resolve Hnle_nle : core.

Theorem Hnle_top :
  forall (a : hnat), Hnle a infinity.
Proof.
  i. destruct a; ss.
Qed.
#[export] Hint Resolve Hnle_top : core.

Theorem Hnle_bot :
  forall (a : hnat), Hnle 0 a.
Proof.
  i. destruct a; ss. nia.
Qed.
#[export] Hint Resolve Hnle_bot : core.

Theorem Hnle_bot_rev :
  forall (a : hnat), Hnle a 0 -> a = fnt 0.
Proof.
  i. destruct a; ss. destruct n; ss; nia.
Qed.
#[export] Hint Resolve Hnle_bot_rev : core.

Theorem Hnle_top_rev :
  forall (a : hnat), Hnle infinity a -> a = infinity.
Proof.
  i. destruct a; ss.
Qed.
#[export] Hint Resolve Hnle_bot_rev : core.

#[export] Program Instance Hnle_Reflexive :
  Reflexive Hnle.
Next Obligation.
  destruct x; ss.
Qed.

#[export] Program Instance Hnle_Transitive :
  Transitive Hnle.
Next Obligation.
  destruct x; destruct y; destruct z; ss.
  etransitivity. apply H. apply H0.
Qed.

#[export] Program Instance Hnle_PreOrder :
  PreOrder Hnle.

#[export] Program Instance Hnle_Poset :
  Poset Hnle.
Next Obligation.
  destruct a; destruct b; ss.
  apply f_equal. apply antisymmetry; auto.
Qed.

#[export] Program Instance Hnle_Toset :
  Toset Hnle.
Next Obligation.
  destruct a; destruct b; ss; auto.
  apply PeanoNat.Nat.le_ge_cases.
Qed.

#[export] Program Instance Hnle_Pointed :
  Pointed Hnle := {
    bot := fnt 0;
  }.
Next Obligation.
  destruct a; ss. apply PeanoNat.Nat.le_0_l.
Qed.

Theorem hnat_diff (c1 c2 : nat) :
  c1 <> c2 <-> fnt c1 <> fnt c2.
Proof.
  split; ii; inv H0; ss.
Qed.

Definition Hnlt (a1 a2: hnat) : Prop :=
  match a1, a2 with
  | infinity, _ => False
  | fnt _, infinity => True
  | fnt t1, fnt t2 => (t1 < t2)%nat
end.

Notation "o1 < o2" := (Hnlt o1 o2) (at level 70, no associativity) : hnat_scope.

Theorem Hnlt_top :
  forall (a : hnat), ~(Hnlt infinity a).
Proof.
  i. destruct a; ss.
Qed.
#[export] Hint Resolve Hnlt_top : core.

Theorem Hnlt_bot :
  forall (a : hnat), ~(Hnlt a 0).
Proof.
  i. destruct a; ss. nia.
Qed.
#[export] Hint Resolve Hnlt_bot : core.

Theorem Hnlt_nlt :
  forall (a1 a2 : nat), a1 < a2 <-> Hnlt (fnt a1) (fnt a2).
Proof.
  ss.
Qed.

Theorem Hnlt_le :
  forall (a1 a2 : hnat), Hnlt a1 a2 <-> Hnle a1 a2 /\ a1 <> a2.
Proof.
  split; i; destruct a1, a2; ss.
  - split. nia. apply hnat_diff. nia.
  - des. apply hnat_diff in H0. nia.
  - des. ss.
  - des. ss.
Qed.

Theorem Hnlt_not :
  forall (a1 a2 : hnat), Hnlt a1 a2 <-> ~(Hnle a2 a1).
Proof.
  split; i; destruct a1, a2; ss; nia.
Qed.

Theorem Hnlt_trans1 :
  forall (a1 a2 a3 : hnat) (LE: Hnle a1 a2) (LT: Hnlt a2 a3), Hnlt a1 a3.
Proof.
  i. destruct a1, a2, a3; ss. nia.
Qed.
Theorem Hnlt_trans2 :
  forall (a1 a2 a3 : hnat) (LE: Hnlt a1 a2) (LT: Hnle a2 a3), Hnlt a1 a3.
Proof.
  i. destruct a1, a2, a3; ss. nia.
Qed.

Definition heqb (a1 a2 : hnat) : bool :=
  match a1, a2 with
  | fnt n1, fnt n2 => Nat.eqb n1 n2
  | infinity, infinity => true
  | _, _ => false
  end.

Lemma heqb_heq n m : (heqb n m) = true <-> n = m.
Proof.
  split; i.
  - destruct n, m; ss. apply PeanoNat.Nat.eqb_eq in H. rewrite H. ss.
  - subst. destruct m; ss. apply PeanoNat.Nat.eqb_eq. ss.
Qed.

Lemma heq_dec (n m : hnat) : {n = m} + {n <> m}.
Proof.
  remember (heqb n m) as b; destruct b; [left | right].
  - apply heqb_heq. ss.
  - ii. apply heqb_heq in H. rewrite H in Heqb. ss.
Qed.

Definition hleb (a1 a2 : hnat) : bool :=
  match a1, a2 with
  | fnt n1, fnt n2 => Nat.leb n1 n2
  | _, infinity => true
  | _, _ => false
  end.

Lemma hleb_hle n m : (hleb n m) = true <-> (n <= m)%hnat.
Proof.
  split; i.
  - destruct n, m; ss. apply PeanoNat.Nat.leb_le in H. rewrite H. ss.
  - destruct n, m; ss. apply PeanoNat.Nat.leb_le. ss.
Qed.

Lemma hle_dec (n m : hnat) : {(n <= m)%hnat} + {~ (n <= m)%hnat}.
Proof.
  remember (hleb n m) as b; destruct b; [left | right].
  - apply hleb_hle. ss.
  - ii. apply hleb_hle in H. rewrite H in Heqb. ss.
Qed.

Definition hltb (a1 a2 : hnat) : bool :=
  match a1, a2 with
  | fnt n1, fnt n2 => Nat.ltb n1 n2
  | fnt _, infinity => true
  | _, _ => false
  end.

Lemma hltb_hlt n m : (hltb n m) = true <-> (n < m)%hnat.
Proof.
  split; i.
  - destruct n, m; ss. apply PeanoNat.Nat.leb_le in H. nia.
  - destruct n, m; ss. apply PeanoNat.Nat.leb_le. ss.
Qed.

Lemma hlt_dec (n m : hnat) : {(n < m)%hnat} + {~ (n < m)%hnat}.
Proof.
  remember (hltb n m) as b; destruct b; [left | right].
  - apply hltb_hlt. ss.
  - ii. apply hltb_hlt in H. rewrite H in Heqb. ss.
Qed.

Lemma not_hle_hlt (n m : hnat) : ~ (n <= m)%hnat -> (m < n)%hnat.
Proof.
  i. destruct n, m; ss. nia.
Qed.

Lemma not_hle_hle (n m : hnat) : ~ (n <= m)%hnat -> (m <= n)%hnat.
Proof.
  i. destruct n, m; ss. nia.
Qed.

Lemma not_hlt_hle (n m : hnat) : ~ (n < m)%hnat -> (m <= n)%hnat.
Proof.
  i. destruct n, m; ss. nia.
Qed.

Require Import DecidableClass.

#[global]
Instance Decidable_eq_Z : forall (x y : hnat), DecidableClass.Decidable (x = y) := {
  Decidable_spec := heqb_heq x y
}.
#[global]
Instance Decidable_le_Z : forall (x y : hnat), DecidableClass.Decidable (x <= y)%hnat := {
  Decidable_spec := hleb_hle x y
}.
#[global]
Instance Decidable_lt_Z : forall (x y : hnat), DecidableClass.Decidable (x < y)%hnat := {
  Decidable_spec := hltb_hlt x y
}.

Definition hnat_add (a1 a2 : hnat) := match a1, a2 with
  | fnt n1, fnt n2 => fnt (n1 + n2)
  | _, _ => infinity
end.
Definition hnat_subtract (a1 a2 : hnat) := match a1, a2 with
  | fnt n1, fnt n2 => fnt (n1 - n2)
  | infinity, fnt _ => infinity
  | _, infinity => fnt 0
end.

Lemma hnat_add_comm :
  forall (a1 a2 : hnat), hnat_add a1 a2 = hnat_add a2 a1.
Proof.
  i. destruct a1, a2; ss. replace (n + n0) with (n0 + n) by nia. ss.
Qed.
Lemma hnat_add_assoc :
  forall (a1 a2 a3 : hnat), hnat_add (hnat_add a1 a2) a3 = hnat_add a1 (hnat_add a2 a3).
Proof.
  i. destruct a1, a2, a3; ss. replace (n + n0 + n1) with (n + (n0 + n1)) by nia. ss.
Qed.
Lemma hnat_add_subtract :
  forall (a1 a2 a3 : hnat), hnat_subtract a1 (hnat_add a2 a3) = hnat_subtract (hnat_subtract a1 a2) a3.
Proof.
  i. destruct a1, a2, a3; ss. replace (n - (n0 + n1)) with (n - n0 - n1) by nia. ss.
Qed.

Notation "o1 + o2" := (hnat_add o1 o2) (at level 50, left associativity) : hnat_scope.
Notation "o1 - o2" := (hnat_subtract o1 o2) (at level 50, left associativity) : hnat_scope.

Lemma hnat_add_monotone :
  forall (a1 a2 a3 : hnat), (a1 <= a2)%hnat -> (a1+a3 <= a2+a3)%hnat.
Proof.
  i. destruct a1,a2,a3; ss. nia.
Qed.

Definition pfnt (a : hnat) : Prop :=
  match a with
  | infinity => False
  | fnt _ => True
  end.

Definition fpfnt {X} (f : X -> hnat) : Prop :=
  forall x, pfnt (f x).

Definition lift_fntP (P : nat -> Prop) (a : hnat) : Prop :=
  match a with
  | infinity => False
  | fnt b => P b
  end.

Lemma lift_fntP_pdf (P : nat -> Prop) (a : hnat)
  (LFT: lift_fntP P a) : pfnt a.
Proof.
  destruct a; ss.
Qed.

Lemma lift_fntP_mon (P Q : nat -> Prop)
  (SUB: forall (a : nat), P a -> Q a) :
  forall a (LFT: lift_fntP P a), lift_fntP Q a.
Proof.
  i. destruct a; ss. auto.
Qed.

(* hnat induction principle *)
Lemma hnat_induction1 (P : hnat -> Prop)
  (HIND : forall (n : hnat), (forall (m : hnat) (LT : (m < n)%hnat), P m) -> P n) :
  forall (n : hnat), P n.
Proof.
  assert (forall (n : nat) (m : hnat) (LT : (m < fnt n)%hnat), P m).
  {
    induction n; i.
    { exfalso. apply Hnlt_bot in LT. ss. }
    apply HIND. i. apply IHn. destruct m, m0; try solve [ss]. ss. nia.
  }
  assert (forall (n : nat), P (fnt n)).
  {
    i. eapply H. instantiate (1 := S n). ss.
  }
  clear H.
  i. destruct n. { auto. }
  apply HIND. i. destruct m; ss.
Qed.

Lemma hnat_induction2 (P : hnat -> Prop)
  (HIND_N : forall (n : nat), (forall (m : nat) (LT : (m < n)%nat), P m) -> P n)
  (HIND_INF : (forall (n : nat), P n) -> P infinity) :
  forall (n : hnat), P n.
Proof.
  apply hnat_induction1. i. destruct n; [apply HIND_N | apply HIND_INF].
  - i. apply HIND_N. i. apply H. destruct m0, m; ss; nia.
  - i. apply H. ss.
Qed.

Definition hlub (EXMID : classic_informative) (P : hnat -> Prop) : hnat :=
  match (EXMID (exists n : nat, forall (m : hnat) (P_m : P m), (m <= n)%hnat)) with
  | left e =>
    (proj1_sig (epsilon_smallest_direct (fun n => forall (m : hnat) (P_m : P m), (m <= n)%hnat) (fun n => EXMID _) e))
  | right _ =>
    infinity
  end.

Theorem hlub_thm1 (EXMID : classic_informative)
  (P : hnat -> Prop) :
  forall (n : hnat) (P_n : P n), (n <= hlub EXMID P)%hnat.
Proof.
  i. unfold hlub. des_ifs. remember (epsilon_smallest_direct _ _ _). destruct s. ss.
  des. eauto.
Qed.

Theorem hlub_thm2 (EXMID : classic_informative)
  (P : hnat -> Prop) :
  forall (n : hnat) (BDD : forall (m : hnat) (P_m : P m), (m <= n)%hnat), (hlub EXMID P <= n)%hnat.
Proof.
  i. unfold hlub. des_ifs.
  - remember (epsilon_smallest_direct _ _ _). destruct s. ss. des. des_ifs. auto.
  - destruct n; ss. apply n0. exists n. auto.
Qed.