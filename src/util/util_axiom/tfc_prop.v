From Coq Require Import Init.Wf.
Require Import sflib.
(* Axioms *)
From Coq Require Import Classical.

(* useful if with pind *)

Inductive tfc_indprop {A : Type} (F : (A -> Prop) -> A -> Prop) : (A -> Prop) -> Prop :=
  | Pr_extensionality Pr1 Pr2 (EXT : forall a, Pr1 a <-> Pr2 a) (GD : tfc_indprop F Pr1) : tfc_indprop F Pr2
  | Pr_zero : tfc_indprop F (fun _ => False)
  | Pr_succ Pr (GD : tfc_indprop F Pr) : tfc_indprop F (F Pr)
  | Pr_limit (Pr2 : (A -> Prop) -> Prop) (GD : forall Pr (PR2 : Pr2 Pr), tfc_indprop F Pr)
    (PRES_F : forall Pr (PR2 : Pr2 Pr), Pr2 (F Pr)) :
    tfc_indprop F (fun a => exists Pr, Pr2 Pr /\ Pr a)
.

Definition rel1_imply {A}
  (R1 R2 : A -> Prop) : Prop :=
  forall (a : A) (R1a : R1 a),
  R2 a.
Notation "R1 '=R1>' R2" := (rel1_imply R1 R2) (at level 79, no associativity).
Definition rel1_strictly_imply {A}
  (R1 R2 : A -> Prop) : Prop :=
  rel1_imply R1 R2 /\ ~ rel1_imply R2 R1.
Notation "R1 '=R1>>' R2" := (rel1_strictly_imply R1 R2) (at level 79, no associativity).

Lemma rel1_imply_reflexive {A : Type}:
  forall Pr : A -> Prop, Pr =R1> Pr.
Proof.
  i. ss.
Qed.

Lemma rel1_imply_transitive {A : Type} :
  forall (Pr1 Pr2 Pr3 : A -> Prop) (IMP1 : Pr1 =R1> Pr2) (IMP2 : Pr2 =R1> Pr3), Pr1 =R1> Pr3.
Proof.
  ii. eauto.
Qed.

Lemma rel1_imply_accext {A : Type} :
  forall (Pr1 Pr2 : A -> Prop)
  (Pr_EXT : forall a, Pr1 a <-> Pr2 a),
  Acc (rel1_strictly_imply) Pr1 <-> Acc (rel1_strictly_imply) Pr2.
Proof.
  split; i.
  - depdes H. econs. i. apply H. unfold rel1_strictly_imply in *. des. split.
    * ii. apply H0 in R1a. apply Pr_EXT. auto.
    * ii. apply H1. ii. apply Pr_EXT in R1a. apply H2. auto.
  - depdes H. econs. i. apply H. unfold rel1_strictly_imply in *. des. split.
    * ii. apply H0 in R1a. apply Pr_EXT. auto.
    * ii. apply H1. ii. apply Pr_EXT in R1a. apply H2. auto.
Qed.

Definition rel1_imply_le_lt {A : Type} :
  forall (Pr1 Pr2 Pr3 : A -> Prop)
  (IMP1 : Pr1 =R1> Pr2) (IMP2 : Pr2 =R1>> Pr3), Pr1 =R1>> Pr3.
Proof.
  i. unfold rel1_strictly_imply in *. des. split.
  - ii. eauto.
  - ii. apply IMP0. ii. eauto.
Qed.

Definition rel1_imply_lt_le {A : Type} :
  forall (Pr1 Pr2 Pr3 : A -> Prop)
  (IMP1 : Pr1 =R1>> Pr2) (IMP2 : Pr2 =R1> Pr3), Pr1 =R1>> Pr3.
Proof.
  i. unfold rel1_strictly_imply in *. des. split.
  - ii. eauto.
  - ii. apply IMP0. ii. eauto.
Qed.

Definition monotoneF1 {A} (F : (A -> Prop) -> A -> Prop) : Prop :=
  forall Pr1 Pr2 (IMP : Pr1 =R1> Pr2), F Pr1 =R1> F Pr2.

Lemma tfc_indprop_ext {A : Type} (F1 F2 : (A -> Prop) -> A -> Prop) (EXT : forall self a, F1 self a <-> F2 self a)
  (MON : monotoneF1 F1) :
  forall (Pr : A -> Prop) (GD : tfc_indprop F1 Pr),
  tfc_indprop F2 Pr.
Proof.
  i. induction GD.
  - eapply Pr_extensionality; eauto.
  - apply Pr_zero.
  - eapply Pr_extensionality. instantiate (1 := F2 Pr).
    + split; i; apply EXT; auto.
    + apply Pr_succ; auto.
  - eapply Pr_extensionality. instantiate (1 := fun a => (exists Pr : A -> Prop, (exists Pr', Pr2 Pr' /\ forall a, Pr a <-> Pr' a) /\ Pr a)).
    + split; i; des.
      { exists Pr'. split; auto. apply H2; auto. }
      { exists Pr. split; auto. exists Pr. eauto. }
    + apply Pr_limit; auto.
      { i. des. apply H in PR2. eapply Pr_extensionality; [|apply PR2]. split; i; apply PR0; auto. }
      i. des. apply PRES_F in PR2.
      exists (F1 Pr'). split; auto.
      split; i; [apply EXT in H0|apply EXT]; depgen a; apply MON; ii; apply PR0; auto.
Qed.

Lemma rel1_imply_enlarge {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (Pr : A -> Prop) (GD : tfc_indprop F Pr),
  Pr =R1> F Pr.
Proof.
  i. induction GD.
  - ii. apply EXT in R1a. apply IHGD in R1a. eapply MON; [| apply R1a]. ii. apply EXT. eauto.
  - ss.
  - eauto.
  - ii. des. apply H in R1a as R1a'; auto.
    eapply MON; [| apply R1a'; auto]. ii. eauto.
Qed.

Lemma rel1_imply_strongly_connected {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (Pr1 Pr2 : A -> Prop) (GD1 : tfc_indprop F Pr1) (GD2 : tfc_indprop F Pr2),
  Pr1 =R1> Pr2 \/ Pr2 =R1> Pr1.
Proof.
  i. depgen Pr2. induction GD1; i.
  - specialize (IHGD1 _ GD2). des; [left | right].
    + ii. apply EXT in R1a. eauto.
    + ii. apply EXT. eauto.
  - left. ss.
  - induction GD2.
    + des; [left | right].
      * ii. apply EXT. eauto.
      * ii. apply EXT in R1a. eauto.
    + right. ss.
    + specialize (IHGD1 _ GD2).
      destruct IHGD1; [left | right]; apply MON; eauto.
    + destruct (classic (forall Pr0, Pr2 Pr0 -> Pr0 =R1> F Pr)) as [EM|EM].
      * right. ii. des. eapply EM; eauto.
      * apply (not_all_ex_not) in EM. destruct EM as [Pr' EM].
        apply (not_all_ex_not) in EM. destruct EM as [Pr'' EM].
        specialize (H _ Pr''). destruct H; ss.
        left. ii. apply H in R1a. eauto.
  - induction GD2.
    + des; [left | right].
      * ii. apply EXT. eauto.
      * ii. apply EXT in R1a. eauto.
    + right. ss.
    + destruct IHGD2 as [IHGD|IHGD].
      * left. ii. apply rel1_imply_enlarge; auto.
      * destruct (classic (exists Pr', Pr2 Pr' /\ Pr =R1> Pr')) as [EM|EM].
        --destruct EM as [Pr' [PR2 Imp]]. right. ii. exists (F Pr'). split.
          ++apply PRES_F. auto.
          ++apply MON in Imp. auto.
        --epose proof (not_ex_all_not _ _ EM) as EM'. ss. left.
          enough ((fun a : A => exists (Pr0 : A -> Prop), Pr2 Pr0 /\ Pr0 a) =R1> Pr) as G. {
            ii. apply G in R1a. apply rel1_imply_enlarge; auto. }
          ii. des.
          depgen a. specialize (H _ R1a _ GD2). des; ss.
          exfalso. apply (EM' Pr0). ss.
    + destruct (classic ((fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a) =R1>
        (fun a : A => exists (Pr : A -> Prop), Pr0 Pr /\ Pr a))) as [EM|EM]; [eauto|].
      right. ii. des.
      destruct (H0 _ R1a) as [H3|H3].
      * exfalso. apply EM. ii. eauto.
      * eauto.
Qed.

Lemma rel1_imply_strongly_connected' {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (Pr1 Pr2 : A -> Prop) (GD1 : tfc_indprop F Pr1) (GD2 : tfc_indprop F Pr2),
  Pr1 =R1> Pr2 \/ Pr2 =R1>> Pr1.
Proof.
  i. destruct (classic (Pr1 =R1> Pr2)); eauto. right.
  pose proof (rel1_imply_strongly_connected F MON _ _ GD1 GD2).
  des; ss.
Qed.

Lemma cancel_F {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (Pr1 Pr2 : A -> Prop) (GD1 : tfc_indprop F Pr1) (GD2 : tfc_indprop F Pr2)
  (IMP1 : F Pr1 =R1>> F Pr2), Pr1 =R1>> Pr2.
Proof.
  i. unfold rel1_strictly_imply in IMP1.
  pose proof (rel1_imply_strongly_connected' F MON _ _ GD2 GD1). des; ss.
  exfalso. apply IMP0. apply MON. ss.
Qed.

Lemma F_is_succ_pre {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (Pr1 Pr2 : A -> Prop) (GD1 : tfc_indprop F Pr1) (GD2 : tfc_indprop F Pr2)
  (IMP1 : Pr1 =R1>> F Pr2) (IMP2 : Pr2 =R1>> Pr1), False.
Proof.
  i. depgen Pr1. induction GD2; i.
  - eapply IHGD2; eauto.
    + eapply rel1_imply_lt_le; eauto. apply MON. ii. apply EXT. auto.
    + eapply rel1_imply_le_lt; eauto. ii. apply EXT. auto.
  - depgen Pr1. intros Pr1 GD1. induction GD1; i.
    + apply IHGD1.
      * eapply rel1_imply_le_lt; eauto. ii. apply EXT. auto.
      * eapply rel1_imply_lt_le; eauto. ii. apply EXT. auto.
    + destruct IMP2 as [IMP21 IMP22]. apply IMP22. ss.
    + apply IHGD1.
      * eapply rel1_imply_le_lt; eauto. apply rel1_imply_enlarge; auto.
      * unfold rel1_strictly_imply in *. des. split; ii; ss. apply IMP3. apply MON. ss.
    + rename H into PRES_IMP. destruct IMP2 as [IMP21 IMP22].
      enough (exists Pr, Pr2 Pr /\ (fun _ : A => False) =R1>> Pr) as H. {
        destruct H as [Pr [H1 H2]]. eapply PRES_IMP; eauto.
        eapply rel1_imply_le_lt; eauto. ii. eauto. }
      apply NNPP. intro N. pose proof (not_ex_all_not _ _ N) as N'. ss.
      apply IMP22. ii. des. apply (N' Pr). split; ss.
      split; intros IMP3; ss. eauto.
  - depgen Pr1. intros Pr1 GD1. induction GD1; i.
    + apply IHGD1.
      * eapply rel1_imply_le_lt; eauto. ii. apply EXT. auto.
      * eapply rel1_imply_lt_le; eauto. ii. apply EXT. auto.
    + destruct IMP2 as [IMP21 IMP22]. apply IMP22. ss.
    + apply cancel_F in IMP1; auto; [|apply Pr_succ; auto].
      apply cancel_F in IMP2; auto. eauto.
    + rename H into PRES_IMP. destruct IMP2 as [IMP21 IMP22].
      enough (exists Pr', Pr2 Pr' /\ F Pr =R1>> Pr') as H. {
        destruct H as [Pr' [H1 H2]]. eapply PRES_IMP; eauto.
        eapply rel1_imply_le_lt; eauto. ii. eauto. }
      apply NNPP. intro N. pose proof (not_ex_all_not _ _ N) as N'. ss.
      apply IMP22. ii. des. specialize (N' Pr0). depgen a.
      assert (~(F Pr =R1>> Pr0)) as H2. {
        ii. apply N'. ss. }
      hexploit (rel1_imply_strongly_connected' F MON Pr0 (F Pr)).
      * apply GD. auto.
      * apply Pr_succ. auto.
      * intro. des; ss.
  - depgen Pr1. intros Pr1 GD1. induction GD1; i.
    + apply IHGD1.
      * eapply rel1_imply_le_lt; eauto. ii. apply EXT. auto.
      * eapply rel1_imply_lt_le; eauto. ii. apply EXT. auto.
    + destruct IMP2 as [IMP21 IMP22]. apply IMP22. ss.
    + apply cancel_F in IMP1; auto; [|apply Pr_limit; auto].
      assert (exists Pr', Pr2 Pr' /\ Pr =R1>> Pr') as H0. {
        apply NNPP. intro N. pose proof (not_ex_all_not _ _ N) as N'. ss.
        assert ((fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a) =R1> Pr) as IMP4. {
          ii. des. depgen a.
          assert (F Pr0 =R1>> F Pr) as IMP3. {
            eapply rel1_imply_le_lt; eauto. ii. exists (F Pr0). eauto. }
          apply cancel_F in IMP3; auto. destruct IMP3. eauto. }
        destruct IMP1. ss. }
      destruct H0 as [Pr' [H01 H02]]. assert (F Pr' =R1>> F Pr) as IMP3. {
        eapply rel1_imply_le_lt; eauto. ii. exists (F Pr'). eauto. }
      apply cancel_F in IMP3; auto.
      destruct H02, IMP3. ss.
    + assert (exists Pr', Pr2 Pr' /\ (fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a) =R1>> Pr') as HH. {
        apply NNPP. intro N. pose proof (not_ex_all_not _ _ N) as N'. ss.
        assert ((fun a : A => exists (Pr : A -> Prop), Pr0 Pr /\ Pr a) =R1>
          (fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a)) as IMP4. {
          ii. des. depgen a.
          assert (F Pr =R1>> F (fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a)) as IMP3. {
            eapply rel1_imply_le_lt; eauto. ii. exists (F Pr). eauto. }
          apply cancel_F in IMP3; auto.
          - destruct IMP3; eauto.
          - apply Pr_limit; auto. }
        destruct IMP2. ss. }
      des.
      enough (F (fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a) =R1>>
        (fun a : A => exists (Pr : A -> Prop), Pr0 Pr /\ Pr a)) as IMP3. {
        destruct IMP3, IMP1. ss. }
      eapply rel1_imply_le_lt; [ |apply IMP2].
      destruct HH0 as [HH01 HH02].
      apply MON in HH01.
      ii. apply HH01 in R1a. exists (F Pr'). eauto.
Qed.

Lemma F_is_succ {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (Pr1 Pr2 : A -> Prop) (GD1 : tfc_indprop F Pr1) (GD2 : tfc_indprop F Pr2)
  (IMP1 : Pr1 =R1>> F Pr2), Pr1 =R1> Pr2.
Proof.
  i. pose proof (rel1_imply_strongly_connected' F MON _ _ GD1 GD2). des; ss.
  exfalso. pose proof (F_is_succ_pre F MON _ _ GD1 GD2). auto.
Qed.

Lemma F_is_succ2 {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (Pr1 Pr2 : A -> Prop) (GD1 : tfc_indprop F Pr1) (GD2 : tfc_indprop F Pr2)
  (IMP1 : Pr1 =R1> F Pr2) (IMP2 : Pr2 =R1>> Pr1), F Pr2 =R1> Pr1.
Proof.
  i. pose proof (rel1_imply_strongly_connected' F MON (F Pr2) Pr1).
  hexploit H; auto. {
    apply Pr_succ. auto. }
  i. des; ss.
  apply F_is_succ in H0; auto.
  destruct IMP2. ss.
Qed.

Definition rel1_strictly_imply' {A} (F : (A -> Prop) -> A -> Prop)
  (R1 R2 : A -> Prop) : Prop :=
  rel1_strictly_imply R1 R2 /\ tfc_indprop F R1 /\ tfc_indprop F R2.

Lemma rel1_imply_accext' {A : Type} (F : (A -> Prop) -> A -> Prop) :
  forall (Pr1 Pr2 : A -> Prop)
  (Pr_EXT : forall a, Pr1 a <-> Pr2 a),
  Acc (rel1_strictly_imply' F) Pr1 <-> Acc (rel1_strictly_imply' F) Pr2.
Proof.
  split; i.
  - depdes H. econs. intros Pr3 Hyp. apply H.
    unfold rel1_strictly_imply', rel1_strictly_imply in *. des. splits; auto.
    * ii. apply Pr_EXT. auto.
    * intro IMP1. apply Hyp2. ii. apply Pr_EXT in R1a. apply IMP1. auto.
    * eapply Pr_extensionality; [|apply Hyp1]. i. rewrite Pr_EXT. auto.
  - depdes H. econs. intros Pr3 Hyp. apply H.
    unfold rel1_strictly_imply', rel1_strictly_imply in *. des. splits; auto.
    * ii. apply Hyp in R1a. apply Pr_EXT. auto.
    * intro IMP1. apply Hyp2. ii. apply Pr_EXT in R1a. apply IMP1. auto.
    * eapply Pr_extensionality; [|apply Hyp1]. i. rewrite Pr_EXT. auto.
Qed.

Lemma rel1_imply_wf_help {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (Pr1 Pr2 : A -> Prop) (GD1 : tfc_indprop F Pr1) (GD2 : tfc_indprop F Pr2)
  (IMP : Pr1 =R1> Pr2)
  (ACC : Acc (rel1_strictly_imply' F) Pr2), Acc (rel1_strictly_imply' F) Pr1.
Proof.
  i. depgen Pr1. depgen ACC. induction GD2; i.
  - apply IHGD2; auto.
    * eapply rel1_imply_accext'; eauto.
    * ii. apply EXT. eauto.
  - econs. i. unfold rel1_strictly_imply', "=R1>>" in H. des.
    exfalso. apply H2. ii. apply IMP in R1a. ss.
  - econs. intros Pr2 Hyp. destruct Hyp as [Hyp1 [Hyp2 Hyp3]].
    apply IHGD2; auto.
    + pose proof (rel1_imply_strongly_connected' F MON (F Pr) Pr) as SC.
      hexploit SC; auto; [apply Pr_succ; auto|]. intros [IMP1 |IMP1].
      * eapply rel1_imply_accext'; [|apply ACC].
        split; i; eauto. apply rel1_imply_enlarge; auto.
      * depdes ACC. apply H. unfold rel1_strictly_imply'. splits; auto. apply Pr_succ; auto.
    + destruct (rel1_imply_strongly_connected' F MON _ _ Hyp2 GD2) as [Imp1| Imp1]; ss.
      assert (Pr2 =R1> F Pr) as Imp2. { eapply rel1_imply_lt_le; eauto. }
      pose proof (F_is_succ2 F MON Pr2 Pr Hyp2 GD2 Imp2 Imp1) as FSUCC.
      hexploit (rel1_imply_strongly_connected' F MON (F Pr) Pr); auto; [apply Pr_succ; auto|].
      intros [Imp3|Imp3]; [ii; eauto|].
      destruct (rel1_imply_strongly_connected' F MON _ _ GD1 GD2) as [SC1|SC1].
      * ii. apply SC1. eapply Hyp1. eauto.
      * assert (F Pr =R1>> Pr1) as Imp4. {
          eapply rel1_imply_le_lt; eauto. }
        exfalso. destruct Imp4 as [Imp4 Imp4']. ss.
  - econs. intros Pr3 [Imp1 [Imp2 Imp3]].
    assert (Pr3 =R1>> (fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a)) as Imp4. {
      eapply rel1_imply_lt_le; eauto. }
    enough (exists Pr', Pr2 Pr' /\ Pr3 =R1>> Pr') as G. {
      destruct G as [Pr4 [G1 G2]]. depdes ACC. apply H0.
      unfold rel1_strictly_imply'. splits; auto; eapply Pr_limit; eauto.
    }
    apply NNPP. intro N. pose proof (not_ex_all_not _ _ N) as N'. ss.
    assert ((fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a) =R1> Pr3) as Imp5. {
      ii. des. depgen a. specialize (N' Pr).
      assert (~(Pr3 =R1>> Pr)) as NImp. { ii. apply N'. ss. }
      hexploit (rel1_imply_strongly_connected' F MON Pr Pr3); auto.
      intro. des; ss. }
    destruct Imp4. ss.
Qed.

Lemma rel1_imply_wf {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (Pr : A -> Prop) (GD : tfc_indprop F Pr),
  Acc (rel1_strictly_imply' F) Pr.
Proof.
  i. induction GD.
  - depdes IHGD. econs. i. apply H.
    unfold rel1_strictly_imply', "=R1>>" in *. des. splits; auto.
    + ii. apply EXT. auto.
    + ii. apply H3. ii. apply EXT in R1a. auto.
  - econs. i. unfold rel1_strictly_imply', "=R1>>" in *. des. exfalso. apply H2. ii. inv R1a.
  - econs. i. depdes IHGD. destruct H0 as [SC1 [SC2 SC3]].
    econs. i. destruct H0 as [SC4 [SC5 SC6]].
    apply H. unfold rel1_strictly_imply'. splits; auto.
    eapply rel1_imply_lt_le; eauto. apply F_is_succ in SC1; auto.
  - econs. intros Pr3 [Imp1 [Imp2 Imp3]].
    enough (exists Pr', Pr2 Pr' /\ Pr3 =R1>> Pr') as G. {
      des. eapply rel1_imply_wf_help; auto; [| apply G0 |]; auto. }
    apply NNPP. intro N. pose proof (not_ex_all_not _ _ N) as N'. ss.
    enough ((fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a) =R1> Pr3) as G. {
      destruct Imp1. ss. }
    ii. des. depgen a. specialize (N' Pr).
    assert (~(Pr3 =R1>> Pr)). { ii. apply N'. ss. }
    hexploit (rel1_imply_strongly_connected' F MON Pr Pr3); auto.
    intro. des; ss.
Qed.

Lemma rel1_imply_max {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (Pr1 Pr2 : A -> Prop) (GD1 : tfc_indprop F Pr1) (GD2 : tfc_indprop F Pr2)
  (FEQ : F Pr2 =R1> Pr2), Pr1 =R1> Pr2.
Proof.
  i. depgen Pr2. induction GD1.
  - i. enough (Pr1 =R1> Pr0). { ii. apply EXT in R1a. eauto. }
    apply IHGD1; auto.
  - i. ss.
  - i. enough (F Pr =R1> F Pr2). { ii. eauto. }
    apply MON. apply IHGD1; auto.
  - ii. des. depgen a. apply H; auto.
Qed.

Inductive tfc_indprop2 {A : Type} (F : (A -> Prop) -> A -> Prop) : (A -> Prop) -> Prop :=
  | Pr2_extensionality Pr1 Pr2 (EXT : forall a, Pr1 a <-> Pr2 a) (GD : tfc_indprop2 F Pr1) : tfc_indprop2 F Pr2
  | Pr2_succ Pr (GD : tfc_indprop F Pr) : tfc_indprop2 F (F Pr)
  | Pr2_join (Pr2 : (A -> Prop) -> Prop) (GD : forall Pr (PR2 : Pr2 Pr), tfc_indprop2 F Pr) :
    tfc_indprop2 F (fun a => exists Pr, Pr2 Pr /\ Pr a)
.

(* Equivalence between tfc_indprop and tfc_indprop2 *)
Lemma tfc_indprop_then_tfc_indprop2 {A : Type} (F : (A -> Prop) -> A -> Prop) :
  forall Pr (GI : tfc_indprop F Pr), tfc_indprop2 F Pr.
Proof.
  i. induction GI.
  - eapply Pr2_extensionality; eauto.
  - eapply Pr2_extensionality; swap 1 2.
    + unshelve eapply Pr2_join.
      * exact (fun _ => False).
      * ss.
    + i. split; i; ss. des. ss.
  - apply Pr2_succ. auto.
  - eapply Pr2_join; eauto.
Qed.

Lemma tfc_indprop2_then_tfc_indprop {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall Pr (GI : tfc_indprop2 F Pr), tfc_indprop F Pr.
Proof.
  i. induction GI.
  - eapply Pr_extensionality; eauto.
  - apply Pr_succ. auto.
  - destruct (classic (exists Pr', Pr2 Pr')) as [EM1 | EM1].
    2 : { eapply Pr_extensionality. 2 : now apply Pr_zero. split; i; ss.
      des. apply EM1. eauto. }
    rename H into EXIS.
    destruct (classic (exists Pr', Pr2 Pr' /\ (fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a) =R1> Pr'))
      as [EM2|EM2].
    + destruct EM1 as [Pr EM1]. destruct EM2 as [Pr' [EM21 EM22]].
      eapply Pr_extensionality; eauto. i. split; eauto.
    + pose proof (not_ex_all_not _ _ EM2) as EM2'. clear EM2. ss.
      remember (fun Pr'' => (tfc_indprop F Pr'' /\ (exists Pr''', Pr2 Pr''' /\ Pr'' =R1> Pr'''))) as Pr2'.
      eapply Pr_extensionality; [| eapply (Pr_limit _ Pr2')]; subst.
      * ss. split; i; des; eauto.
        exists Pr. unshelve eexists; eauto.
        split; auto. exists Pr. split; auto. ii. auto.
      * ss. i. des; ss.
      * ss. destruct EM1 as [Pr' HPr']. intros Pr [TIP [Pr'' [HPr'' Imp1]]].
        splits; [apply Pr_succ; auto|].
        apply NNPP. intro N. pose proof (not_ex_all_not _ _ N) as N'. ss.
        apply (EM2' Pr''). split; ss.
        ii. des. apply Imp1.
        assert (~(F Pr =R1> Pr0)) as NImp2. { ii. eapply (N' Pr0). eauto. }
        hexploit (rel1_imply_strongly_connected' F MON (F Pr) Pr0); auto.
        --apply Pr_succ; auto.
        --i. des; ss. unshelve eapply (F_is_succ F _ Pr0 Pr); eauto.
Qed.

Lemma tfc_indprop2_iff_tfc_indprop {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall Pr, tfc_indprop F Pr <-> tfc_indprop2 F Pr.
Proof.
  split; i.
  - apply tfc_indprop_then_tfc_indprop2. auto.
  - apply tfc_indprop2_then_tfc_indprop; auto.
Qed.

Lemma tfc_indprop_preserve_union {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (Pr2 : (A -> Prop) -> Prop)
  (GD : forall Pr (PR2 : Pr2 Pr), tfc_indprop F Pr),
  tfc_indprop F (fun a => exists Pr, Pr2 Pr /\ Pr a).
Proof.
  i. apply tfc_indprop2_iff_tfc_indprop; auto.
  remember (fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a) as Pr1.
  unshelve eapply (Pr2_extensionality _ Pr1); subst.
  - split; i; des; eauto.
  - apply (Pr2_join F); i. apply tfc_indprop2_iff_tfc_indprop; auto.
Qed.

Lemma rel1_imply_realmax {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  exists (Pr : A -> Prop), tfc_indprop F Pr /\
  forall (Pr' : A -> Prop) (GD : tfc_indprop F Pr'), Pr' =R1> Pr.
Proof.
  remember (fun Pr => exists a, Pr a /\ tfc_indprop F Pr) as Pr2.
  exists (fun a => exists Pr, Pr2 Pr /\ Pr a); subst. split.
  - apply tfc_indprop_preserve_union; auto.
    i. destruct PR2 as [a [HPr TIP]]. auto.
  - ii. exists Pr'. split; ss. exists a. ss.
Qed.

Definition tfc_prop {A : Type} (F : (A -> Prop) -> A -> Prop) (a : A) : Prop :=
  exists Pr, tfc_indprop F Pr /\ Pr a.
(* This will be equal to mu F. *)

Lemma rel1_imply_realmax' {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  exists (Pr : A -> Prop), tfc_indprop F Pr /\
  tfc_prop F =R1> Pr.
Proof.
  destruct (rel1_imply_realmax F MON) as [Pr [TIP IMP]]. exists Pr. split; ss.
  ii. destruct R1a as [Pr' [TIP' IMP']]. eapply IMP; eauto.
Qed.

Lemma tfc_prop_companion {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (T : A -> Prop) (PF: F T =R1> T),
  tfc_prop F =R1> T.
Proof.
  ii. induction R1a. des. depgen a.
  induction H; i.
  - apply IHtfc_indprop. apply EXT. auto.
  - ss.
  - apply PF. eapply MON; [|apply H0]. auto.
  - des. eapply H; eauto.
Qed.

Lemma tfc_prop_fixpoint_pre {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall a (PRE : F (tfc_prop F) a), tfc_prop F a.
Proof.
  i. destruct (rel1_imply_realmax' F MON) as [Pr [TIP Imp]].
  enough (F (tfc_prop F) =R1> Pr) as G. {
    apply G in PRE. unfold tfc_prop. eauto. }
  assert (F Pr =R1> Pr) as Imp2. {
    ii. apply Imp. unfold tfc_prop. exists (F Pr). split; ss.
    apply Pr_succ. auto. }
  eapply rel1_imply_transitive; eauto.
Qed.

Lemma tfc_prop_fixpoint {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall a, F (tfc_prop F) a <-> tfc_prop F a.
Proof.
  split; i.
  - apply tfc_prop_fixpoint_pre; auto.
  - destruct H as [Pr [TIP]].
    assert (F Pr a) as H1. { apply rel1_imply_enlarge; auto. }
    eapply MON; [|apply H1]. ii. unfold tfc_prop. eauto.
Qed.

(* rank in tfc_prop *)
Definition indprop_rank_lt {A : Type} (F : (A -> Prop) -> A -> Prop) (a1 a2 : A) : Prop :=
  exists Pr, tfc_indprop F Pr /\ Pr a1 /\ ~Pr a2.
Definition indprop_rank_le {A : Type} (F : (A -> Prop) -> A -> Prop) (a1 a2 : A) : Prop :=
  ~indprop_rank_lt F a2 a1.
Definition indprop_rank_equiv {A : Type} (F : (A -> Prop) -> A -> Prop) (a1 a2 : A) : Prop :=
  indprop_rank_le F a1 a2 /\ indprop_rank_le F a2 a1.

(* property of rank in tfc_prop *)
Lemma indprop_rank_le_strongly_connected {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (a1 a2 : A) (GD1 : tfc_prop F a1) (GD2 : tfc_prop F a2),
  indprop_rank_le F a1 a2 \/ indprop_rank_le F a2 a1.
Proof.
  i. unfold indprop_rank_le.
  destruct (classic (indprop_rank_lt F a1 a2)); auto.
  left. ii. unfold indprop_rank_lt in *. des.
  destruct (rel1_imply_strongly_connected F MON Pr0 Pr); auto.
Qed.

Lemma indprop_rank_le_strongly_connected' {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (a1 a2 : A) (GD1 : tfc_prop F a1) (GD2 : tfc_prop F a2),
  indprop_rank_le F a1 a2 \/ indprop_rank_lt F a2 a1.
Proof.
  i. destruct (indprop_rank_le_strongly_connected F MON _ _ GD1 GD2); eauto.
  destruct (classic (indprop_rank_le F a1 a2)); eauto.
  right. unfold indprop_rank_le in *. apply NNPP. ss.
Qed.

Lemma indprop_rank_le_trichotomy {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (a1 a2 : A) (GD1 : tfc_prop F a1) (GD2 : tfc_prop F a2),
  indprop_rank_lt F a1 a2 \/ indprop_rank_lt F a2 a1 \/ indprop_rank_equiv F a1 a2.
Proof.
  i. destruct (indprop_rank_le_strongly_connected F MON _ _ GD1 GD2).
  - unfold indprop_rank_equiv, indprop_rank_le in *.
    destruct (classic (indprop_rank_lt F a1 a2)); eauto.
  - unfold indprop_rank_equiv, indprop_rank_le in *.
    destruct (classic (indprop_rank_lt F a2 a1)); eauto.
Qed.

Lemma indprop_rank_lt_then_le {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (a1 a2 : A) (GD1 : tfc_prop F a1) (GD2 : tfc_prop F a2)
  (LT : indprop_rank_lt F a1 a2), indprop_rank_le F a1 a2.
Proof.
  ii. unfold indprop_rank_lt in *. des.
  destruct (rel1_imply_strongly_connected F MON _ _ LT H); eauto.
Qed.

Definition indprop_rank_le_lt {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (a1 a2 a3 : A) (GD1 : tfc_prop F a1) (GD2 : tfc_prop F a2) (GD3 : tfc_prop F a3)
  (LE : indprop_rank_le F a1 a2) (LT : indprop_rank_lt F a2 a3), indprop_rank_lt F a1 a3.
Proof.
  i. unfold indprop_rank_le, indprop_rank_lt in *. des. exists Pr. splits; ss. apply NNPP. ii.
  apply LE. exists Pr. splits; ss.
Qed.
Definition indprop_rank_lt_le {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (a1 a2 a3 : A) (GD1 : tfc_prop F a1) (GD2 : tfc_prop F a2) (GD3 : tfc_prop F a3)
  (LT : indprop_rank_lt F a1 a2) (LE : indprop_rank_le F a2 a3), indprop_rank_lt F a1 a3.
Proof.
  i. unfold indprop_rank_le, indprop_rank_lt in *. des. exists Pr. splits; ss.
  ii. apply LE. exists Pr. splits; ss.
Qed.
Lemma indprop_rank_lt_trans {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (a1 a2 a3 : A) (GD1 : tfc_prop F a1) (GD2 : tfc_prop F a2) (GD3 : tfc_prop F a3)
  (LT1 : indprop_rank_lt F a1 a2) (LT2 : indprop_rank_lt F a2 a3),
  indprop_rank_lt F a1 a3.
Proof.
  i. apply indprop_rank_lt_then_le in LT1; auto. eapply indprop_rank_le_lt; auto. apply GD2. all: auto.
Qed.

Lemma indprop_rank_lt_wf {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (a : A) (GD : tfc_prop F a),
  Acc (indprop_rank_lt F) a.
Proof.
  i. destruct GD as [Pr1 [GD Imp1]]. depgen a. induction GD; i.
  - apply IHGD. apply EXT. auto.
  - ss.
  - econs. intros a' [Pr' [GD2 [HPr NPr]]].
    assert (Pr' =R1>> F Pr) as IMP2. {
      hexploit (rel1_imply_strongly_connected' F MON (F Pr) Pr'); auto.
      - apply Pr_succ; auto.
      - i. des; ss. apply H in Imp1. ss. }
    apply IHGD. eapply F_is_succ in IMP2; eauto.
  - econs. intros a' [Pr [GD2 [HPr NPr]]]. destruct Imp1 as [Pr' [PR2 Imp1]].
    assert (Pr =R1>> Pr') as IMP2. {
      hexploit (rel1_imply_strongly_connected' F MON Pr' Pr); auto.
      i. des; ss. apply H0 in Imp1. ss. }
    eapply H; eauto. destruct IMP2. eauto.
Qed.

Definition indprop_rank_lt_initial_segment {A : Type} (F : (A -> Prop) -> A -> Prop) (a a' : A) : Prop :=
  indprop_rank_lt F a' a.

Lemma indprop_rank_lt_initial_segment_good {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (a : A) (GD : tfc_prop F a),
  tfc_indprop F (indprop_rank_lt_initial_segment F a).
Proof.
  i. destruct GD as [Pr [GD HPr]]. depgen a. induction GD.
  - i. apply IHGD. apply EXT. auto.
  - ss.
  - i. destruct (classic (Pr a)) as [EM1|EM1]; eauto. eapply Pr_extensionality; [|apply GD].
    split; i.
    + unfold indprop_rank_lt_initial_segment, indprop_rank_lt. eauto.
    + unfold indprop_rank_lt_initial_segment, indprop_rank_lt in H. des.
      enough (Pr0 =R1> Pr) as G. {eauto. }
      enough (Pr0 =R1>> F Pr) as G. {apply F_is_succ in G; eauto. }
      hexploit (rel1_imply_strongly_connected' F MON (F Pr) Pr0); auto.
      * apply Pr_succ; auto.
      * i. des; ss. apply H2 in HPr. ss.
  - i. des. eauto.
Qed.

Lemma indprop_rank_lt_from_initial_segment {A : Type} (F : (A -> Prop) -> A -> Prop) (MON : monotoneF1 F) :
  forall (a : A) (GD : tfc_prop F a),
  F (indprop_rank_lt_initial_segment F a) a.
Proof.
  i. destruct GD as [Pr [GD HPr]].
  unfold indprop_rank_lt_initial_segment. depgen a. induction GD.
  - i. apply IHGD. apply EXT. auto.
  - ss.
  - i. destruct (classic (Pr a)) as [EM|EM]; eauto.
    eapply MON; eauto. ii. hexploit (indprop_rank_le_strongly_connected' F MON a a0).
    + unfold tfc_prop. exists (F Pr). split; ss. apply Pr_succ; auto.
    + unfold tfc_prop. eauto.
    + i. des; ss. exfalso.
      apply H. unfold indprop_rank_lt. exists Pr. ss.
  - i. des. eapply H; eauto.
Qed.




(* X <= Cl X is assumed *)
Inductive tfc_indprop_cl {A : Type} (F Cl : (A -> Prop) -> A -> Prop) : (A -> Prop) -> Prop :=
  | Pr_extensionality_cl Pr1 Pr2 (EXT : forall a, Pr1 a <-> Pr2 a) (GD : tfc_indprop_cl F Cl Pr1) : tfc_indprop_cl F Cl Pr2
  | Pr_zero_cl : tfc_indprop_cl F Cl (Cl (fun _ => False))
  | Pr_succ_cl Pr (GD : tfc_indprop_cl F Cl Pr) : tfc_indprop_cl F Cl (Cl (F Pr))
  | Pr_limit_cl (Pr2 : (A -> Prop) -> Prop) (GD : forall Pr (PR2 : Pr2 Pr), tfc_indprop_cl F Cl Pr)
    (PRES_F : forall Pr (PR2 : Pr2 Pr), Pr2 (Cl (F Pr))) :
    tfc_indprop_cl F Cl (Cl (fun a => exists Pr, Pr2 Pr /\ Pr a))
.

Lemma tfc_indprop_cl_ext {A : Type} (F1 F2 Cl : (A -> Prop) -> A -> Prop) (EXT : forall self a, F1 self a <-> F2 self a)
  (MON_F1 : monotoneF1 F1) (MON_CL : monotoneF1 Cl) :
  forall (Pr : A -> Prop) (GD : tfc_indprop_cl F1 Cl Pr),
  tfc_indprop_cl F2 Cl Pr.
Proof.
  i. induction GD.
  - eapply Pr_extensionality_cl; eauto.
  - apply Pr_zero_cl.
  - eapply Pr_extensionality_cl. instantiate (1 := Cl (F2 Pr)).
    + split; i; depgen a; apply MON_CL; ii; apply EXT; auto.
    + apply Pr_succ_cl; auto.
  - eapply Pr_extensionality_cl. instantiate (1 := Cl (fun a => (exists Pr : A -> Prop, (exists Pr', Pr2 Pr' /\ forall a, Pr a <-> Pr' a) /\ Pr a))).
    + split; i; depgen a; apply MON_CL; ii; des.
      { exists Pr'. split; auto. apply R1a1; auto. }
      { exists Pr. split; auto. exists Pr. eauto. }
    + apply Pr_limit_cl; auto.
      { i. des. apply H in PR2. eapply Pr_extensionality_cl; [|apply PR2]. split; i; apply PR0; auto. }
      i. des. apply PRES_F in PR2.
      exists (Cl (F1 Pr')). split; auto.
      split; i; depgen a; apply MON_CL; ii; [apply EXT in R1a|apply EXT]; depgen a; apply MON_F1; ii; apply PR0; auto.
Qed.

(* property : indeed a closure *)
Definition monadF1 {A} (F : (A -> Prop) -> A -> Prop) : Prop :=
  forall Pr1, Pr1 =R1> F Pr1 /\ F (F Pr1) =R1> F Pr1.

Ltac monad_return Cl PF_CL :=
  match goal with
  | |- Cl ?f ?a => apply (proj1 (PF_CL f))
  end.
Ltac monad_join Cl PF_CL :=
  match goal with
  | |- Cl ?f ?a => apply (proj2 (PF_CL f))
  end.

Lemma rel1_imply_enlarge_cl {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (Pr : A -> Prop) (GD : tfc_indprop_cl F Cl Pr),
  Pr =R1> Cl (F Pr).
Proof.
  i. induction GD.
  - ii. apply EXT in R1a. apply IHGD in R1a. eapply MON_CL; [| apply R1a].
    apply MON_F. ii. apply EXT. eauto.
  - apply MON_CL. ss.
  - eauto.
  - ii.
    monad_join Cl PF_CL.
    eapply MON_CL; [|apply R1a].
    ii. des. apply H in R1a1 as R1a'; auto. eapply MON_CL; [|apply R1a'].
    ii. eapply MON_F; [|apply R1a2].
    ii.
    monad_return Cl PF_CL. eauto.
Qed.

Lemma rel1_imply_removecl {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (Pr : A -> Prop) (GD : tfc_indprop_cl F Cl Pr),
  Cl Pr =R1> Pr.
Proof.
  i. induction GD; try (ii; monad_join cl PF_CL; auto).
  ii. apply EXT. apply IHGD. eapply MON_CL; [|apply R1a]. ii. apply EXT. auto.
Qed.

Lemma rel1_imply_gt_zero_cl {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (Pr1 : A -> Prop) (GD1 : tfc_indprop_cl F Cl Pr1),
  Cl (fun _ : A => False) =R1> Pr1.
Proof.
  i. induction GD1.
  - ii. apply EXT. eauto.
  - ss.
  - ii. apply rel1_imply_enlarge_cl; auto.
  - ii. eapply MON_CL; eauto. ss.
Qed.

Lemma rel1_imply_strongly_connected_cl {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (Pr1 Pr2 : A -> Prop) (GD1 : tfc_indprop_cl F Cl Pr1) (GD2 : tfc_indprop_cl F Cl Pr2),
  Pr1 =R1> Pr2 \/ Pr2 =R1> Pr1.
Proof.
  i. depgen Pr2. induction GD1; i.
  - specialize (IHGD1 _ GD2). des; [left | right].
    + ii. apply EXT in R1a. eauto.
    + ii. apply EXT. eauto.
  - left. apply (rel1_imply_gt_zero_cl F Cl); auto.
  - induction GD2.
    + des; [left | right].
      * ii. apply EXT. eauto.
      * ii. apply EXT in R1a. eauto.
    + right. apply MON_CL. ss.
    + specialize (IHGD1 _ GD2).
      destruct IHGD1; [left | right]; apply MON_CL; eauto.
    + destruct (classic (forall Pr0, Pr2 Pr0 -> Pr0 =R1> Cl (F Pr))) as [EM|EM].
      * right. ii. monad_join Cl PF_CL. eapply MON_CL; [|apply R1a]. ii. des. eapply EM; eauto.
      * apply (not_all_ex_not) in EM. destruct EM as [Pr' EM].
        apply (not_all_ex_not) in EM. destruct EM as [Pr'' EM].
        specialize (H _ Pr''). destruct H; ss.
        left. ii. apply H in R1a.
        monad_return Cl PF_CL. eauto.
  - induction GD2.
    + des; [left | right].
      * ii. apply EXT. eauto.
      * ii. apply EXT in R1a. eauto.
    + right. apply MON_CL. ss.
    + destruct IHGD2 as [IHGD|IHGD].
      * left. ii. apply rel1_imply_enlarge_cl; auto.
      * destruct (classic (exists Pr', Pr2 Pr' /\ Pr =R1> Pr')) as [EM|EM].
        --destruct EM as [Pr' [PR2 Imp]]. right. apply MON_CL. exists (Cl (F Pr')). split.
          ++apply PRES_F. auto.
          ++monad_return Cl PF_CL. apply MON_F in Imp. auto.
        --epose proof (not_ex_all_not _ _ EM) as EM'. ss. left.
          enough ((fun a : A => exists (Pr0 : A -> Prop), Pr2 Pr0 /\ Pr0 a) =R1> Pr) as G. {
            ii. monad_join Cl PF_CL. eapply MON_CL; [|apply R1a]. ii. apply G in R1a0. apply rel1_imply_enlarge_cl; auto. }
          ii. des.
          depgen a. specialize (H _ R1a _ GD2). des; ss.
          exfalso. apply (EM' Pr0). ss.
    + destruct (classic ((fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a) =R1>
        (fun a : A => exists (Pr : A -> Prop), Pr0 Pr /\ Pr a))) as [EM|EM]; [eauto|].
      right. ii. monad_join Cl PF_CL. eapply MON_CL; [|apply R1a]. ii. des.
      destruct (H0 _ R1a0) as [H3|H3].
      * exfalso. apply EM. ii. exists Pr. split; auto. apply H3.
        monad_return Cl PF_CL. eauto.
      * eauto.
Qed.

Lemma rel1_imply_strongly_connected'_cl {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (Pr1 Pr2 : A -> Prop) (GD1 : tfc_indprop_cl F Cl Pr1) (GD2 : tfc_indprop_cl F Cl Pr2),
  Pr1 =R1> Pr2 \/ Pr2 =R1>> Pr1.
Proof.
  i. destruct (classic (Pr1 =R1> Pr2)); eauto. right.
  pose proof (rel1_imply_strongly_connected_cl F Cl MON_F MON_CL PF_CL _ _ GD1 GD2).
  des; ss.
Qed.

Lemma cancel_F_cl {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (Pr1 Pr2 : A -> Prop) (GD1 : tfc_indprop_cl F Cl Pr1) (GD2 : tfc_indprop_cl F Cl Pr2)
  (IMP1 : Cl (F Pr1) =R1>> Cl (F Pr2)), Pr1 =R1>> Pr2.
Proof.
  i. unfold rel1_strictly_imply in IMP1.
  pose proof (rel1_imply_strongly_connected'_cl F Cl MON_F MON_CL PF_CL _ _ GD2 GD1). des; ss.
  exfalso. apply IMP0. apply MON_CL. apply MON_F. ss.
Qed.

(* v will this be used? *)
Lemma cancel_Fonly_cl {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (Pr1 Pr2 : A -> Prop) (GD1 : tfc_indprop_cl F Cl Pr1) (GD2 : tfc_indprop_cl F Cl Pr2)
  (IMP1 : F Pr1 =R1>> F Pr2), Pr1 =R1>> Pr2.
Proof.
  i. unfold rel1_strictly_imply in IMP1.
  pose proof (rel1_imply_strongly_connected'_cl F Cl MON_F MON_CL PF_CL _ _ GD2 GD1). des; ss.
  exfalso. apply IMP0. apply MON_F. ss.
Qed.

Lemma F_is_succ_pre_cl {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (Pr1 Pr2 : A -> Prop) (GD1 : tfc_indprop_cl F Cl Pr1) (GD2 : tfc_indprop_cl F Cl Pr2)
  (IMP1 : Pr1 =R1>> Cl (F Pr2)) (IMP2 : Pr2 =R1>> Pr1), False.
Proof.
  i. depgen Pr1. induction GD2; i.
  - eapply IHGD2; eauto.
    + eapply rel1_imply_lt_le; eauto. apply MON_CL. apply MON_F. ii. apply EXT. auto.
    + eapply rel1_imply_le_lt; eauto. ii. apply EXT. auto.
  - depgen Pr1. intros Pr1 GD1. induction GD1; i.
    + apply IHGD1.
      * eapply rel1_imply_le_lt; eauto. ii. apply EXT. auto.
      * eapply rel1_imply_lt_le; eauto. ii. apply EXT. auto.
    + destruct IMP2 as [IMP21 IMP22]. apply IMP22. ss.
    + apply IHGD1.
      * eapply rel1_imply_le_lt; eauto. apply rel1_imply_enlarge_cl; auto.
      * unfold rel1_strictly_imply in *. des. split; ii; ss.
        -- eapply (rel1_imply_gt_zero_cl F Cl); eauto.
        -- apply IMP3. apply MON_CL. apply MON_F. eapply (rel1_imply_gt_zero_cl F Cl); eauto.
    + rename H into PRES_IMP. destruct IMP2 as [IMP21 IMP22].
      enough (exists Pr, Pr2 Pr /\ Cl (fun _ : A => False) =R1>> Pr) as H. {
        destruct H as [Pr [H1 H2]]. eapply PRES_IMP; eauto.
        eapply rel1_imply_le_lt; eauto. ii. monad_return Cl PF_CL. eauto. }
      apply NNPP. intro N. pose proof (not_ex_all_not _ _ N) as N'. ss.
      apply IMP22. ii. monad_join Cl PF_CL. eapply MON_CL; [|apply R1a]. ii. des.
      depgen a0.
      assert (~ (Cl (fun _ : A => False) =R1>> Pr)).
      { ii. apply (N' Pr); auto. }
      unfold rel1_strictly_imply in H.
      apply NNPP. ii. apply H. split; auto. eapply (rel1_imply_gt_zero_cl F Cl); eauto.
  - depgen Pr1. intros Pr1 GD1. induction GD1; i.
    + apply IHGD1.
      * eapply rel1_imply_le_lt; eauto. ii. apply EXT. auto.
      * eapply rel1_imply_lt_le; eauto. ii. apply EXT. auto.
    + destruct IMP2 as [IMP21 IMP22]. apply IMP22. eapply (rel1_imply_gt_zero_cl F Cl); eauto. apply Pr_succ_cl; auto.
    + apply cancel_F_cl in IMP1; auto; [|apply Pr_succ_cl; auto].
      apply cancel_F_cl in IMP2; auto. eauto.
    + rename H into PRES_IMP. destruct IMP2 as [IMP21 IMP22].
      enough (exists Pr', Pr2 Pr' /\ Cl (F Pr) =R1>> Pr') as H. {
        destruct H as [Pr' [H1 H2]]. eapply PRES_IMP; eauto.
        eapply rel1_imply_le_lt; eauto. ii. monad_return Cl PF_CL. eauto. }
      apply NNPP. intro N. pose proof (not_ex_all_not _ _ N) as N'. ss.
      apply IMP22. ii. monad_join Cl PF_CL. eapply MON_CL; [|apply R1a]. ii. des.
      depgen a0. specialize (N' Pr0).
      assert (~(Cl (F Pr) =R1>> Pr0)) as H2. {
        ii. apply N'. ss. }
      hexploit (rel1_imply_strongly_connected'_cl F Cl MON_F MON_CL PF_CL Pr0 (Cl (F Pr))).
      * apply GD. auto.
      * apply Pr_succ_cl. auto.
      * intro. des; ss.
  - depgen Pr1. intros Pr1 GD1. induction GD1; i.
    + apply IHGD1.
      * eapply rel1_imply_le_lt; eauto. ii. apply EXT. auto.
      * eapply rel1_imply_lt_le; eauto. ii. apply EXT. auto.
    + destruct IMP2 as [IMP21 IMP22]. apply IMP22. eapply (rel1_imply_gt_zero_cl F Cl); eauto. apply Pr_limit_cl; auto.
    + apply cancel_F_cl in IMP1; auto; [|apply Pr_limit_cl; auto].
      assert (exists Pr', Pr2 Pr' /\ Pr =R1>> Pr') as H0. {
        apply NNPP. intro N. pose proof (not_ex_all_not _ _ N) as N'. ss.
        assert (Cl (fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a) =R1> Pr) as IMP4. {
          ii. eapply (rel1_imply_removecl F Cl); eauto. depgen a. apply MON_CL. ii. des. depgen a.
          assert (Cl (F Pr0) =R1>> Cl (F Pr)) as IMP3. {
            eapply rel1_imply_le_lt; eauto. apply MON_CL. ii. exists (Cl (F Pr0)).
            split; eauto. monad_return Cl PF_CL. auto. }
          apply cancel_F_cl in IMP3; auto. destruct IMP3. eauto. }
        destruct IMP1. ss. }
      destruct H0 as [Pr' [H01 H02]]. assert (Cl (F Pr') =R1>> Cl (F Pr)) as IMP3. {
        eapply rel1_imply_le_lt; eauto. ii. depgen a. apply MON_CL. ii. exists (Cl (F Pr')).
        split; eauto. monad_return Cl PF_CL. auto. }
      apply cancel_F_cl in IMP3; auto.
      destruct H02, IMP3. ss.
    + assert (exists Pr', Pr2 Pr' /\ Cl (fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a) =R1>> Pr') as HH. {
        apply NNPP. intro N. pose proof (not_ex_all_not _ _ N) as N'. ss.
        assert (Cl (fun a : A => exists (Pr : A -> Prop), Pr0 Pr /\ Pr a) =R1>
          Cl (fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a)) as IMP4. {
          ii. monad_join Cl PF_CL. depgen a. apply MON_CL. ii. des. depgen a.
          assert (Cl (F Pr) =R1>> Cl (F (Cl (fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a)))) as IMP3. {
            eapply rel1_imply_le_lt; eauto. apply MON_CL. ii. exists (Cl (F Pr)).
            split; eauto. monad_return Cl PF_CL. auto. }
          apply cancel_F_cl in IMP3; auto.
          - destruct IMP3; eauto.
          - apply Pr_limit_cl; auto. }
        destruct IMP2. ss. }
      des.
      enough (Cl (F (Cl (fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a))) =R1>>
        Cl (fun a : A => exists (Pr : A -> Prop), Pr0 Pr /\ Pr a)) as IMP3. {
        destruct IMP3, IMP1. ss. }
      eapply rel1_imply_le_lt; [ |apply IMP2].
      destruct HH0 as [HH01 HH02].
      apply MON_F in HH01. apply MON_CL in HH01.
      ii. apply HH01 in R1a. monad_return Cl PF_CL. exists (Cl (F Pr')).
      split; eauto.
Qed.

Lemma F_is_succ_cl {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (Pr1 Pr2 : A -> Prop) (GD1 : tfc_indprop_cl F Cl Pr1) (GD2 : tfc_indprop_cl F Cl Pr2)
  (IMP1 : Pr1 =R1>> Cl (F Pr2)), Pr1 =R1> Pr2.
Proof.
  i. pose proof (rel1_imply_strongly_connected'_cl F Cl MON_F MON_CL PF_CL _ _ GD1 GD2). des; ss.
  exfalso. pose proof (F_is_succ_pre_cl F Cl MON_F MON_CL PF_CL _ _ GD1 GD2). auto.
Qed.

Lemma F_is_succ2_cl {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (Pr1 Pr2 : A -> Prop) (GD1 : tfc_indprop_cl F Cl Pr1) (GD2 : tfc_indprop_cl F Cl Pr2)
  (IMP1 : Pr1 =R1> Cl (F Pr2)) (IMP2 : Pr2 =R1>> Pr1), Cl (F Pr2) =R1> Pr1.
Proof.
  i. pose proof (rel1_imply_strongly_connected'_cl F Cl MON_F MON_CL PF_CL (Cl (F Pr2)) Pr1).
  hexploit H; auto. {
    apply Pr_succ_cl. auto. }
  i. des; ss.
  apply F_is_succ_cl in H0; auto.
  destruct IMP2. ss.
Qed.

Definition rel1_strictly_imply'_cl {A} (F Cl : (A -> Prop) -> A -> Prop)
  (R1 R2 : A -> Prop) : Prop :=
  rel1_strictly_imply R1 R2 /\ tfc_indprop_cl F Cl R1 /\ tfc_indprop_cl F Cl R2.

Lemma rel1_imply_accext'_cl {A : Type} (F Cl : (A -> Prop) -> A -> Prop) :
  forall (Pr1 Pr2 : A -> Prop)
  (Pr_EXT : forall a, Pr1 a <-> Pr2 a),
  Acc (rel1_strictly_imply'_cl F Cl) Pr1 <-> Acc (rel1_strictly_imply'_cl F Cl) Pr2.
Proof.
  split; i.
  - depdes H. econs. intros Pr3 Hyp. apply H.
    unfold rel1_strictly_imply'_cl, rel1_strictly_imply in *. des. splits; auto.
    * ii. apply Pr_EXT. auto.
    * intro IMP1. apply Hyp2. ii. apply Pr_EXT in R1a. apply IMP1. auto.
    * eapply Pr_extensionality_cl; [|apply Hyp1]. i. rewrite Pr_EXT. auto.
  - depdes H. econs. intros Pr3 Hyp. apply H.
    unfold rel1_strictly_imply'_cl, rel1_strictly_imply in *. des. splits; auto.
    * ii. apply Hyp in R1a. apply Pr_EXT. auto.
    * intro IMP1. apply Hyp2. ii. apply Pr_EXT in R1a. apply IMP1. auto.
    * eapply Pr_extensionality_cl; [|apply Hyp1]. i. rewrite Pr_EXT. auto.
Qed.

Lemma rel1_imply_wf_help_cl {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (Pr1 Pr2 : A -> Prop) (GD1 : tfc_indprop_cl F Cl Pr1) (GD2 : tfc_indprop_cl F Cl Pr2)
  (IMP : Pr1 =R1> Pr2)
  (ACC : Acc (rel1_strictly_imply'_cl F Cl) Pr2), Acc (rel1_strictly_imply'_cl F Cl) Pr1.
Proof.
  i. depgen Pr1. depgen ACC. induction GD2; i.
  - apply IHGD2; auto.
    * eapply rel1_imply_accext'_cl; eauto.
    * ii. apply EXT. eauto.
  - econs. i. unfold rel1_strictly_imply'_cl, "=R1>>" in H. des.
    exfalso. apply H2. ii. apply IMP in R1a. depgen a. apply (rel1_imply_gt_zero_cl F Cl); auto.
  - econs. intros Pr2 Hyp. destruct Hyp as [Hyp1 [Hyp2 Hyp3]].
    apply IHGD2; auto.
    + pose proof (rel1_imply_strongly_connected'_cl F Cl MON_F MON_CL PF_CL (Cl (F Pr)) Pr) as SC.
      hexploit SC; auto; [apply Pr_succ_cl; auto|]. intros [IMP1 |IMP1].
      * eapply rel1_imply_accext'_cl; [|apply ACC].
        split; i; eauto. apply rel1_imply_enlarge_cl; auto.
      * depdes ACC. apply H. unfold rel1_strictly_imply'_cl. splits; auto. apply Pr_succ_cl; auto.
    + destruct (rel1_imply_strongly_connected'_cl F Cl MON_F MON_CL PF_CL _ _ Hyp2 GD2) as [Imp1| Imp1]; ss.
      assert (Pr2 =R1> Cl (F Pr)) as Imp2. { eapply rel1_imply_lt_le; eauto. }
      pose proof (F_is_succ2_cl F Cl MON_F MON_CL PF_CL Pr2 Pr Hyp2 GD2 Imp2 Imp1) as FSUCC.
      hexploit (rel1_imply_strongly_connected'_cl F Cl MON_F MON_CL PF_CL (Cl (F Pr)) Pr); auto; [apply Pr_succ_cl; auto|].
      intros [Imp3|Imp3]; [ii; eauto|].
      destruct (rel1_imply_strongly_connected'_cl F Cl MON_F MON_CL PF_CL _ _ GD1 GD2) as [SC1|SC1].
      * ii. apply SC1. eapply Hyp1. eauto.
      * assert (Cl (F Pr) =R1>> Pr1) as Imp4. {
          eapply rel1_imply_le_lt; eauto. }
        exfalso. destruct Imp4 as [Imp4 Imp4']. ss.
  - econs. intros Pr3 [Imp1 [Imp2 Imp3]].
    assert (Pr3 =R1>> Cl (fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a)) as Imp4. {
      eapply rel1_imply_lt_le; eauto. }
    enough (exists Pr', Pr2 Pr' /\ Pr3 =R1>> Pr') as G. {
      destruct G as [Pr4 [G1 G2]]. depdes ACC. apply H0.
      unfold rel1_strictly_imply'_cl. splits; auto; eapply Pr_limit_cl; eauto.
    }
    apply NNPP. intro N. pose proof (not_ex_all_not _ _ N) as N'. ss.
    assert (Cl (fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a) =R1> Pr3) as Imp5. {
      ii. eapply (rel1_imply_removecl F Cl); eauto. depgen a. apply MON_CL. ii. des. depgen a. specialize (N' Pr).
      assert (~(Pr3 =R1>> Pr)) as NImp. { ii. apply N'. ss. }
      hexploit (rel1_imply_strongly_connected'_cl F Cl MON_F MON_CL PF_CL Pr Pr3); auto.
      intro. des; ss. }
    destruct Imp4. ss.
Qed.

Lemma rel1_imply_wf_cl {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (Pr : A -> Prop) (GD : tfc_indprop_cl F Cl Pr),
  Acc (rel1_strictly_imply'_cl F Cl) Pr.
Proof.
  i. induction GD.
  - depdes IHGD. econs. i. apply H.
    unfold rel1_strictly_imply'_cl, "=R1>>" in *. des. splits; auto.
    + ii. apply EXT. auto.
    + ii. apply H3. ii. apply EXT in R1a. auto.
  - econs. i. unfold rel1_strictly_imply'_cl, "=R1>>" in *. des. exfalso. apply H2. apply (rel1_imply_gt_zero_cl F Cl); auto.
  - econs. i. depdes IHGD. destruct H0 as [SC1 [SC2 SC3]].
    econs. i. destruct H0 as [SC4 [SC5 SC6]].
    apply H. unfold rel1_strictly_imply'_cl. splits; auto.
    eapply rel1_imply_lt_le; eauto. apply F_is_succ_cl in SC1; auto.
  - econs. intros Pr3 [Imp1 [Imp2 Imp3]].
    enough (exists Pr', Pr2 Pr' /\ Pr3 =R1>> Pr') as G. {
      des. eapply rel1_imply_wf_help_cl; auto; [| apply G0 |]; auto. }
    apply NNPP. intro N. pose proof (not_ex_all_not _ _ N) as N'. ss.
    enough (Cl (fun a : A => exists (Pr : A -> Prop), Pr2 Pr /\ Pr a) =R1> Pr3) as G. {
      destruct Imp1. ss. }
    ii. eapply (rel1_imply_removecl F Cl); eauto. depgen a. apply MON_CL. ii. des. specialize (N' Pr).
    assert (~(Pr3 =R1>> Pr)). { ii. apply N'. ss. }
    hexploit (rel1_imply_strongly_connected'_cl F Cl MON_F MON_CL PF_CL Pr Pr3); auto.
    intro. des; ss. auto.
Qed.

Lemma rel1_imply_max_cl {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (Pr1 Pr2 : A -> Prop) (GD1 : tfc_indprop_cl F Cl Pr1) (GD2 : tfc_indprop_cl F Cl Pr2)
  (FEQ : Cl (F Pr2) =R1> Pr2), Pr1 =R1> Pr2.
Proof.
  i. depgen Pr2. induction GD1.
  - i. enough (Pr1 =R1> Pr0). { ii. apply EXT in R1a. eauto. }
    apply IHGD1; auto.
  - i. apply (rel1_imply_gt_zero_cl F Cl); auto.
  - i. enough (Cl (F Pr) =R1> Cl (F Pr2)). { ii. eauto. }
    apply MON_CL. apply MON_F. apply IHGD1; auto.
  - ii. eapply (rel1_imply_removecl F Cl); eauto. depgen a. apply MON_CL. ii. des. depgen a. apply H; auto.
Qed.

Definition tfc_prop_cl {A : Type} (F Cl : (A -> Prop) -> A -> Prop) (a : A) : Prop :=
  exists Pr, tfc_indprop_cl F Cl Pr /\ Pr a.

(* rank in tfc_prop_cl *)
Definition indprop_cl_rank_lt {A : Type} (F Cl : (A -> Prop) -> A -> Prop) (a1 a2 : A) : Prop :=
  exists Pr, tfc_indprop_cl F Cl Pr /\ Pr a1 /\ ~Pr a2.
Definition indprop_cl_rank_le {A : Type} (F Cl : (A -> Prop) -> A -> Prop) (a1 a2 : A) : Prop :=
  ~indprop_cl_rank_lt F Cl a2 a1.
Definition indprop_cl_rank_equiv {A : Type} (F Cl : (A -> Prop) -> A -> Prop) (a1 a2 : A) : Prop :=
  indprop_cl_rank_le F Cl a1 a2 /\ indprop_cl_rank_le F Cl a2 a1.

(* property of rank in tfc_prop_cl *)
Lemma indprop_cl_rank_le_strongly_connected {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (a1 a2 : A) (GD1 : tfc_prop_cl F Cl a1) (GD2 : tfc_prop_cl F Cl a2),
  indprop_cl_rank_le F Cl a1 a2 \/ indprop_cl_rank_le F Cl a2 a1.
Proof.
  i. unfold indprop_cl_rank_le.
  destruct (classic (indprop_cl_rank_lt F Cl a1 a2)); auto.
  left. ii. unfold indprop_cl_rank_lt in *. des.
  destruct (rel1_imply_strongly_connected_cl F Cl MON_F MON_CL PF_CL Pr0 Pr); auto.
Qed.

Lemma indprop_cl_rank_le_strongly_connected' {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (a1 a2 : A) (GD1 : tfc_prop_cl F Cl a1) (GD2 : tfc_prop_cl F Cl a2),
  indprop_cl_rank_le F Cl a1 a2 \/ indprop_cl_rank_lt F Cl a2 a1.
Proof.
  i. destruct (indprop_cl_rank_le_strongly_connected F Cl MON_F MON_CL PF_CL _ _ GD1 GD2); eauto.
  destruct (classic (indprop_cl_rank_le F Cl a1 a2)); eauto.
  right. unfold indprop_cl_rank_le in *. apply NNPP. ss.
Qed.

Lemma indprop_cl_rank_le_trichotomy {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (a1 a2 : A) (GD1 : tfc_prop_cl F Cl a1) (GD2 : tfc_prop_cl F Cl a2),
  indprop_cl_rank_lt F Cl a1 a2 \/ indprop_cl_rank_lt F Cl a2 a1 \/ indprop_cl_rank_equiv F Cl a1 a2.
Proof.
  i. destruct (indprop_cl_rank_le_strongly_connected F Cl MON_F MON_CL PF_CL _ _ GD1 GD2).
  - unfold indprop_cl_rank_equiv, indprop_cl_rank_le in *.
    destruct (classic (indprop_cl_rank_lt F Cl a1 a2)); eauto.
  - unfold indprop_cl_rank_equiv, indprop_cl_rank_le in *.
    destruct (classic (indprop_cl_rank_lt F Cl a2 a1)); eauto.
Qed.

Lemma indprop_cl_rank_lt_then_le {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (a1 a2 : A) (GD1 : tfc_prop_cl F Cl a1) (GD2 : tfc_prop_cl F Cl a2)
  (LT : indprop_cl_rank_lt F Cl a1 a2), indprop_cl_rank_le F Cl a1 a2.
Proof.
  ii. unfold indprop_cl_rank_lt in *. des.
  destruct (rel1_imply_strongly_connected_cl F Cl MON_F MON_CL PF_CL _ _ LT H); eauto.
Qed.

Definition indprop_cl_rank_le_lt {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (a1 a2 a3 : A) (GD1 : tfc_prop_cl F Cl a1) (GD2 : tfc_prop_cl F Cl a2) (GD3 : tfc_prop_cl F Cl a3)
  (LE : indprop_cl_rank_le F Cl a1 a2) (LT : indprop_cl_rank_lt F Cl a2 a3), indprop_cl_rank_lt F Cl a1 a3.
Proof.
  i. unfold indprop_cl_rank_le, indprop_cl_rank_lt in *. des. exists Pr. splits; ss. apply NNPP. ii.
  apply LE. exists Pr. splits; ss.
Qed.
Definition indprop_cl_rank_lt_le {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (a1 a2 a3 : A) (GD1 : tfc_prop_cl F Cl a1) (GD2 : tfc_prop_cl F Cl a2) (GD3 : tfc_prop_cl F Cl a3)
  (LT : indprop_cl_rank_lt F Cl a1 a2) (LE : indprop_cl_rank_le F Cl a2 a3), indprop_cl_rank_lt F Cl a1 a3.
Proof.
  i. unfold indprop_cl_rank_le, indprop_cl_rank_lt in *. des. exists Pr. splits; ss.
  ii. apply LE. exists Pr. splits; ss.
Qed.
Lemma indprop_cl_rank_lt_trans {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (a1 a2 a3 : A) (GD1 : tfc_prop_cl F Cl a1) (GD2 : tfc_prop_cl F Cl a2) (GD3 : tfc_prop_cl F Cl a3)
  (LT1 : indprop_cl_rank_lt F Cl a1 a2) (LT2 : indprop_cl_rank_lt F Cl a2 a3),
  indprop_cl_rank_lt F Cl a1 a3.
Proof.
  i. apply indprop_cl_rank_lt_then_le in LT1; auto. eapply indprop_cl_rank_le_lt; auto. apply GD2. all: auto.
Qed.

Lemma indprop_cl_rank_lt_wf {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (a : A) (GD : tfc_prop_cl F Cl a),
  Acc (indprop_cl_rank_lt F Cl) a.
Proof.
  i. destruct GD as [Pr1 [GD Imp1]]. depgen a. induction GD; i.
  - apply IHGD. apply EXT. auto.
  - econs. i. exfalso. unfold indprop_cl_rank_lt in H. des.
    apply H1. clear H1. depgen a. apply (rel1_imply_gt_zero_cl F Cl); auto.
  - econs. intros a' [Pr' [GD2 [HPr NPr]]].
    assert (Pr' =R1>> Cl (F Pr)) as IMP2. {
      hexploit (rel1_imply_strongly_connected'_cl F Cl MON_F MON_CL PF_CL (Cl (F Pr)) Pr'); auto.
      - apply Pr_succ_cl; auto.
      - i. des; ss. apply H in Imp1. ss. }
    apply IHGD. eapply F_is_succ_cl in IMP2; eauto.
  - econs. intros a' [Pr [GD2 [HPr NPr]]].
    enough (exists Pr', Pr2 Pr' /\ Pr =R1> Pr').
    { des. eapply H; eauto. }
    apply NNPP. ii. pose proof (not_ex_all_not _ _ H0). ss.
    assert (forall n, Pr2 n -> n =R1>> Pr).
    { i. specialize (H1 n). apply NNPP. ii. apply H1. split; auto.
      hexploit (rel1_imply_strongly_connected'_cl F Cl MON_F MON_CL PF_CL Pr n); auto. i.
      des; ss. }
    clear H0 H1.
    assert (Pr =R1>> Cl (fun a : A => exists Pr : A -> Prop, Pr2 Pr /\ Pr a)).
    { hexploit (rel1_imply_strongly_connected'_cl F Cl MON_F MON_CL PF_CL (Cl (fun a0 : A => exists Pr0 : A -> Prop, Pr2 Pr0 /\ Pr0 a0)) Pr); auto.
      { apply Pr_limit_cl; auto. }
      i. des; ss.
      exfalso. apply NPr. eauto. }
    clear HPr NPr a'.
    enough ((Cl (fun a0 : A => exists Pr0 : A -> Prop, Pr2 Pr0 /\ Pr0 a0)) =R1> Pr).
    { destruct H0. ss. }
    clear H0 Imp1 a H.
    depgen H2. induction GD2.
    + ii. apply EXT. apply IHGD2; auto.
      i. eapply rel1_imply_lt_le; eauto. ii. apply EXT. auto.
    + i. apply MON_CL. ii. des. specialize (H2 _ R1a).
      unfold rel1_strictly_imply in H2. des. apply H0. apply (rel1_imply_gt_zero_cl F Cl); auto.
    + i. hexploit IHGD2. { i. specialize (H2 (Cl (F n))). hexploit H2; auto. i. apply cancel_F_cl in H0; auto. }
      i. eapply rel1_imply_transitive; eauto. apply rel1_imply_enlarge_cl; auto.
    + ii. monad_join Cl PF_CL. depgen a. apply MON_CL. ii. des.
      pose proof (H2 _ R1a). destruct H0.
      pose proof (H0 _ R1a0). auto.
Qed.

Definition indprop_cl_rank_lt' {A : Type} (F Cl : (A -> Prop) -> A -> Prop) (a1 a2 : A) : Prop :=
  indprop_cl_rank_lt F Cl a1 a2 \/ ~tfc_prop_cl F Cl a2.

Lemma indprop_cl_rank_lt'_wf {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (a : A) (GD : tfc_prop_cl F Cl a),
  Acc (indprop_cl_rank_lt' F Cl) a.
Proof.
  i. pose proof (indprop_cl_rank_lt_wf F Cl MON_F MON_CL PF_CL _ GD).
  depgen GD. induction H. i. econs. i. unfold indprop_cl_rank_lt' in H1. des; ss.
  specialize (H0 _ H1). apply H0. unfold indprop_cl_rank_lt in H1. des. exists Pr. auto.
Qed.

Lemma indprop_cl_rank_lt'_acc_tfc_prop {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (a : A) (GD : Acc (indprop_cl_rank_lt' F Cl) a),
  tfc_prop_cl F Cl a.
Proof.
  i. induction GD. apply NNPP. ii. specialize (H0 x).
  hexploit H0. { unfold indprop_cl_rank_lt'. right. auto. }
  i. ss.
Qed.

Definition indprop_cl_rank_lt_initial_segment {A : Type} (F Cl : (A -> Prop) -> A -> Prop) (a a' : A) : Prop :=
  indprop_cl_rank_lt F Cl a' a.

Definition rel1_or {A}
  (R1 R2 : A -> Prop) : A -> Prop :=
  fun a => R1 a \/ R2 a.
Notation "R1 \R1/ R2" := (rel1_or R1 R2) (at level 77, left associativity).
Definition rel1'_or {A B}
  (R1 R2 : B -> A -> Prop) : B -> A -> Prop :=
  fun self => R1 self \R1/ R2 self.
Notation "R1 \+/ R2" := (rel1'_or R1 R2) (at level 77, left associativity).

Lemma indprop_indprop_cl {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (Pr1 : A -> Prop),
  tfc_indprop_cl (F \+/ id) Cl Pr1 ->
  (exists (Pr3 : A -> Prop), Pr1 =R1> Pr3 /\ tfc_indprop (F \+/ Cl) Pr3).
Proof.
  i. induction H.
  - des. exists Pr3. split; auto; ii.
    apply EXT in R1a. apply IHtfc_indprop_cl. auto.
  - exists ((F \+/ Cl) (fun _ => False)). unfold rel1'_or at 1. unfold rel1_or.
    split; ii; eauto.
    apply Pr_succ. apply Pr_zero.
  - des. exists ((F \+/ Cl) ((F \+/ Cl) Pr3)).
    unfold rel1'_or at 1. unfold rel1_or. split; ii; eauto.
    + right. depgen a. apply MON_CL. ii. des; [left|right].
      { depgen a. apply MON_F. auto. } { monad_return Cl PF_CL. apply IHtfc_indprop_cl. auto. }
    + apply Pr_succ. apply Pr_succ. auto.
  - exists ((F \+/ Cl) (fun a => exists Pr : A -> Prop, (fun Pr => exists Pr', Pr2 Pr' /\ Pr' =R1> Pr /\ tfc_indprop (F \+/ Cl) Pr) Pr /\ Pr a)).
    split.
    + ii. right. depgen a. apply MON_CL. ii. des. specialize (H _ R1a). des.
      exists Pr3. split; auto. exists Pr. auto.
    + apply Pr_succ. apply Pr_limit; i; des; auto.
      exists Pr'. splits; auto.
      * ii. apply PR0 in R1a. right. monad_return Cl PF_CL. auto.
      * apply Pr_succ. auto.
Qed.

Lemma indprop_cl_indprop {A : Type} (F Cl : (A -> Prop) -> A -> Prop)
  (MON_F : monotoneF1 F) (MON_CL : monotoneF1 Cl) (PF_CL : monadF1 Cl) :
  forall (Pr1 : A -> Prop),
  tfc_indprop (F \+/ Cl) Pr1 ->
  (exists (Pr3 : A -> Prop), Pr1 =R1> Pr3 /\ tfc_indprop_cl (F \+/ id) Cl Pr3).
Proof.
  i. induction H.
  - des. exists Pr3. split; auto; ii.
    apply EXT in R1a. apply IHtfc_indprop. auto.
  - exists (Cl (fun _ => False)). unfold rel1'_or at 1. unfold rel1_or.
    split; ii; ss.
    apply Pr_zero_cl.
  - des. exists (Cl ((F \+/ id) Pr3)).
    unfold rel1'_or at 1. unfold rel1_or. split; ii; eauto.
    + des.
      * monad_return Cl PF_CL. left. depgen a. apply MON_F. auto.
      * depgen a. apply MON_CL. ii. right. apply IHtfc_indprop. auto.
    + apply Pr_succ_cl. auto.
  - exists (Cl (fun a => exists Pr : A -> Prop, (fun Pr => exists Pr', Pr2 Pr' /\ Pr' =R1> Pr /\ tfc_indprop_cl (F \+/ id) Cl Pr) Pr /\ Pr a)).
    split.
    + ii. des. specialize (H _ R1a). des. apply H in R1a0.
      monad_return Cl PF_CL. exists Pr3. split; auto. exists Pr; eauto.
    + apply Pr_limit_cl; i; des; auto.
      exists Pr'. splits; auto.
      * ii. apply PR0 in R1a. monad_return Cl PF_CL. right. auto.
      * apply Pr_succ_cl. auto.
Qed.