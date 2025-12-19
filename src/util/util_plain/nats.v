Require Import hypernat.
From Coq Require Import Lia ClassicalFacts.

Lemma strong_ind (P : nat -> Prop) :
  (forall m, (forall k : nat, k < m -> P k) -> P m) -> forall n, P n.
Proof.
  intro H. enough (forall n, forall k, k < n -> P k). {
    intro. eapply (H0 (S n)). nia. }
  induction n; intros; [nia|]. apply H. intros. apply IHn. nia.
Qed.

(* See excluded_middle_entails_unrestricted_minimization from Coq.Logic.ClassicalFacts *)
Lemma wellorder_minimum_for_nat (EXMID : excluded_middle) (P : nat -> Prop)
  (EX : exists x, P x) :
  exists x, P x /\ (forall y (LT : y < x), ~P y).
Proof.
  destruct EX. generalize dependent x.
  apply (strong_ind (fun x => P x -> exists x0 : nat, P x0 /\ (forall y : nat, y < x0 -> ~P y))).
  intros. destruct m.
  - exists 0. split; auto. intros. inversion H1.
  - destruct (EXMID (exists m', m' < S m /\ P m')).
    + destruct H1. destruct H1. specialize (H _ H1). eauto.
    + exists (S m). split; auto. intros. intro. apply H1. eauto.
Qed.

Lemma wellorder_minimum_for_hnat (EXMID : excluded_middle) (P : hnat -> Prop)
  (EX : exists x, P x) :
  exists x, P x /\ (forall y (LT : (y < x)%hnat), ~P y).
Proof.
  destruct (EXMID (exists (x : nat), P x)).
  - pose proof (wellorder_minimum_for_nat EXMID (fun n => P n) H).
    destruct H0. destruct H0. exists x. split; auto.
    intros. destruct y; simpl in *; auto.
  - destruct EX. destruct x.
    + exfalso. apply H. eauto.
    + exists infinity. split; auto.
      intros. destruct y; simpl in *; auto.
      intro. apply H. eauto.
Qed.

Lemma nats_NNPP (EXMID : excluded_middle) : forall p:Prop, ~ ~ p -> p.
Proof.
  intros. specialize (EXMID p). destruct EXMID; auto. exfalso. auto.
Qed.
Lemma nats_not_all_ex_not (EXMID : excluded_middle) (U : Type) :
  forall P:U -> Prop, ~ (forall n:U, P n) -> exists n : U, ~ P n.
Proof.
  intros. apply nats_NNPP; auto. intro. apply H. intro. apply nats_NNPP; auto. intro. apply H0. eauto.
Qed.
Lemma nats_not_ex_all_not (U : Type) :
  forall P:U -> Prop, ~ (exists n : U, P n) -> forall n:U, ~ P n.
Proof.
  intros. intro. apply H. eauto.
Qed.

Lemma hlub_ex (EXMID : excluded_middle) (P : hnat -> Prop) :
  exists lb,
    (forall (n : hnat) (P_n : P n), (n <= lb)%hnat) /\
    (forall (n : hnat) (BDD : forall (m : hnat) (P_m : P m), (m <= n)%hnat), (lb <= n)%hnat).
Proof.
  destruct (EXMID (forall m, exists m', (m <= m')%hnat /\ P m')) as [EM|EM].
  - exists infinity. split; intros; auto.
    destruct n; auto. exfalso.
    destruct (EM (S n)) as [m [LE Pm']].
    specialize (BDD _ Pm'). simpl in *. destruct m; simpl in *; nia.
  - pose proof (nats_not_all_ex_not EXMID _ _ EM) as EM'.
    destruct (wellorder_minimum_for_hnat EXMID _ EM') as [x [Hyp1 Hyp2]]. clear EM EM'.
    destruct x as [x|]; swap 1 2; [| destruct x as [|x']].
    + exists infinity.
      split; intros; auto.
      destruct n; auto. exfalso.
      apply (Hyp2 (S n)); simpl in *; auto.
      intros [m [LE Pm]]. specialize (BDD _ Pm).
      destruct m; simpl in *; nia.
    + simpl in *. exists 0. split; intros.
      * destruct n as [n|]; simpl.
        --destruct n as [|n']; try nia. exfalso.
          apply Hyp1. exists (S n'). simpl. split; auto. nia.
        --apply Hyp1. exists infinity. auto.
      * simpl in *. destruct n; auto. nia.
    + specialize (Hyp2 x').
      assert (exists m : hnat, (x' <= m)%hnat /\ P m) as Hyp3. {
        apply (nats_NNPP EXMID). apply Hyp2. simpl. nia. }
      destruct Hyp3 as [m [Hyp3 Hyp4]]. exists m.
      split; intros; auto.
      destruct n as [n|].
      * simpl. destruct m as [m|]; simpl; auto.
        apply (nats_NNPP EXMID). intro N. apply Hyp1.
        exists n. split; auto. simpl in *. nia.
      * exfalso. apply Hyp1. exists infinity. auto.
Qed.