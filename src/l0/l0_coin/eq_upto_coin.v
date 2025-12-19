Require Import l0catall.
From Coq Require Import RelationClasses Lia.
Require Import sflib.
From Paco Require Import paco.
(* Axioms *)

Fixpoint eq_upto_coin {C : SPE}
  {i : C.(speI)}
  (n : nat) (c1 c2: <[ C | i ]>) : Prop
  := match n with
    | 0 => True
    | S m => (C.(speSPF) i).(Fn).(rel) (fun j => @eq_upto_coin C j m) (coin_unfold c1) (coin_unfold c2)
  end.

#[export] Program Instance eq_upto_coin_Equivalence {C}
  {i : C.(speI)} {n : nat} :
  Equivalence (@eq_upto_coin C i n).
Next Obligation.
  ii. depgen i. induction n; i; ss.
  rj2.
  match goal with |- container_rel _ ?y _ => destruct y end.
  econs. i. ss.
Qed.
Next Obligation.
  depgen i. induction n; try solve [econs].
  ii. ss.
  rj2 H. inv H. rj2. rewrite <- H0. rewrite <- H1.
  econs. i. apply IHn. ss.
Qed.
Next Obligation.
  depgen i. induction n; try econs.
  ii. ss.
  rj2 H H0. inv H. inv H0. elimex. rj2. rewrite <- H1. rewrite <- H4. econs. i.
  eapply IHn; eauto.
Qed.

Theorem eq_upto_coin_monotone_n {C : SPE}
  {i : C.(speI)} : forall
  (n m : nat)
  (LE : n <= m)
  (w1 w2 : <[ C | i ]>)
  (EQ_UPTO : eq_upto_coin m w1 w2),
  eq_upto_coin n w1 w2.
Proof.
  intro n. depgen i.
  induction n; try econs.
  i. destruct m; try nia. ss.
  rj2 EQ_UPTO. inv EQ_UPTO. rj2. rewrite <- H. rewrite <- H0. econs. i.
  assert (n <= m) as LE2 by nia.
  eapply IHn; eauto.
Qed.

Theorem eq_upto_coin_max {C : SPE}
  {i : C.(speI)} : forall
  (n m : nat)
  (w1 w2 : <[ C | i ]>),
  (eq_upto_coin n w1 w2 /\ eq_upto_coin m w1 w2) <-> eq_upto_coin (Nat.max n m) w1 w2.
Proof.
  split; i; [des | split].
  - destruct (PeanoNat.Nat.max_dec n m); rewrite e; ss.
  - eapply eq_upto_coin_monotone_n. 2 : apply H. nia.
  - eapply eq_upto_coin_monotone_n. 2 : apply H. nia.
Qed.

Theorem fulleq_eq_nat {C : SPE}
  {i : C.(speI)} : forall
  (w1 w2 : <[ C | i ]>)
  (ALLEQ : forall n, eq_upto_coin n w1 w2),
  w1 = w2.
Proof.
  i. bisim_eq.
  depgen i. pcofix CIH. i.
  pfold. econs. econs.
  rj2. pose proof (ALLEQ 1) as H. ss. rj2 H. inv H.
  econs. i. right. apply CIH. i.
  pose proof (ALLEQ (S n)) as H. ss. rj2 H. rewrite <- H0 in H. rewrite <- H1 in H. inv H. elimex.
Qed.

Definition eq_upto_coin_hnat {C : SPE}
  {i : C.(speI)}
  (n : hnat) (c1 c2: <[ C | i ]>) : Prop :=
  match n with
  | fnt n' => eq_upto_coin n' c1 c2
  | infinity => c1 = c2
  end.
#[export] Program Instance eq_upto_coin_hnat_Equivalence {C}
  {i : C.(speI)} {n : hnat} :
  Equivalence (@eq_upto_coin_hnat C i n).
Next Obligation.
  ii. destruct n; ss.
  reflexivity.
Qed.
Next Obligation.
  ii. destruct n; ss. symmetry; auto.
Qed.
Next Obligation.
  ii. destruct n; ss; etransitivity; eauto.
Qed.

Definition eq_upto_coin_nat_hnat {C : SPE}
  {i : C.(speI)}
  (n : nat) (c1 c2: <[ C | i ]>)
  (EQ_UPTO : eq_upto_coin n c1 c2) :
  eq_upto_coin_hnat n c1 c2.
Proof.
  ss.
Qed.

Theorem eq_upto_coin_hnat_monotone_n {C : SPE}
  {i : C.(speI)} : forall
  (n m : hnat)
  (LE : (n <= m)%hnat)
  (w1 w2 : <[ C | i ]>)
  (EQ_UPTO : eq_upto_coin_hnat m w1 w2),
  eq_upto_coin_hnat n w1 w2.
Proof.
  i. unfold "<="%hnat in LE. des_ifs; ss.
  - eapply eq_upto_coin_monotone_n; eauto.
  - subst. reflexivity.
Qed.

Theorem eq_upto_coin_hnat_lub (EXMID : classic_informative) {C : SPE}
  {i : C.(speI)} : forall
  (Pr : hnat -> Prop)
  (w1 w2 : <[ C | i ]>)
  (EQ_UPTO : forall m (Pr_m : Pr m), eq_upto_coin_hnat m w1 w2),
  eq_upto_coin_hnat (hlub EXMID Pr) w1 w2.
Proof.
  i. destruct (hlub EXMID Pr) eqn:EQh.
  - destruct (EXMID (Pr n)); auto.
    destruct n; ss.
    exfalso. hexploit (hlub_thm2 EXMID Pr n).
    + i. pose proof (hlub_thm1 EXMID Pr _ P_m) as H.
      rewrite EQh in H. destruct m; ss.
      enough (n1 <> S n) by nia. ii. subst. ss.
    + i. rewrite EQh in H. ss. nia.
  - apply fulleq_eq_nat. i.
    destruct (EXMID (exists (m : hnat), ((n <= m)%hnat) /\ Pr m)) as [EM|EM].
    + des. specialize (EQ_UPTO _ EM0). eapply (eq_upto_coin_hnat_monotone_n n); eauto.
    + exfalso. hexploit (hlub_thm2 EXMID Pr n).
      * i. apply not_hle_hle. ii. eauto.
      * i. rewrite EQh in H. ss.
Qed.

Definition is_eqseries_coin {C : SPE} {i : C.(speI)}
  (es : nat -> <[ C | i ]>) : Prop :=
  forall n, eq_upto_coin n (es n) (es (S n)).

Lemma eqseries_coin_converges {C : SPE} {i : C.(speI)}
  (es : nat -> <[ C | i ]>)
  (EQSERIES : is_eqseries_coin es) :
  forall n m (LE : n <= m), eq_upto_coin n (es n) (es m).
Proof.
  ii. depgen n. induction m; i; ss.
  - replace n with 0 by nia. ss.
  - inversion LE; try reflexivity.
    subst. etransitivity.
    + apply IHm; ss.
    + specialize (EQSERIES m). eapply eq_upto_coin_monotone_n; eauto.
Qed.

Lemma eqseries_coin_converges1 {C : SPE} {i : C.(speI)}
  (es : nat -> <[ C | i ]>)
  (EQSERIES : is_eqseries_coin es) :
  forall n, eq_upto_coin 1 (es 1) (es (S n)).
Proof.
  i. apply eqseries_coin_converges; ss. nia.
Qed.