Require Import l0all ctt productivity function_combinator.
From Coq Require Import Arith Lia.
Require Import sflib JMeq.
(* Axioms *)
From Coq Require Import FunctionalExtensionality Eqdep.
(* strong_em below *)

Definition is_eqseries {C : CTT}
  (es : nat -> <[ C ]>) : Prop :=
  forall n, eq_upto (level_each n) (es n) (es (S n)).

Lemma eqseries_converges {C : CTT}
  (es : nat -> <[ C ]>)
  (EQSERIES : is_eqseries es) :
  forall n m (LE : n <= m), eq_upto (level_each n) (es n) (es m).
Proof.
  ii. depgen n. induction m; i; ss.
  - inversion LE. reflexivity.
  - inversion LE; try reflexivity. subst. etransitivity.
    * apply IHm; auto.
    * specialize (EQSERIES m). eapply eq_upto_mon; eauto. apply each_lord_mon. auto.
Qed.

Lemma eqseries_converges0 {C : CTT}
  (es : nat -> <[ C ]>)
  (EQSERIES : is_eqseries es) :
  forall n, eq_upto (level_each 0) (es 0) (es n).
Proof.
  i. eapply eqseries_converges; ss. nia.
Qed.

Lemma eqseries_converges0_projT1 {A : Type} {Op} {Ch : A -> CTT}
  (es : nat -> <[ cttNode A Op Ch ]>)
  (EQSERIES : is_eqseries es) :
  forall n, projT1 (Op.(aSPF).(ISO).(Tr).(NT) (es 0)) = projT1 (Op.(aSPF).(ISO).(Tr).(NT) (es n)).
Proof.
  i. pose proof (eqseries_converges0 es EQSERIES n) as EQ_C.
  rewrite_eq_upto in EQ_C. des_ifs.
  rj2 EQ_C.
  destruct (NT Tr (es 0)). destruct (NT Tr (es n)).
  fold (@cttType) in *. ss.
  depdes EQ_C. reflexivity.
Qed.

Program Fixpoint colimit_basic {C : CTT} :
  forall (ds : nat -> <[ C ]>) (EQSERIES : is_eqseries ds),
  <[ C ]> :=
  match C with
  | cttLeaf spei => fun ds EQSERIES =>
    colimit_coin_basic_pre (projT1 spei) (projT2 spei) (exist _ ds EQSERIES)
  | cttNode A Op Ch => fun ds EQSERIES =>
    Op.(aSPF).(ISO).(NTinv) (existT _ (projT1 (Op.(aSPF).(ISO).(Tr).(NT) (ds 0))) (fun a d => colimit_basic (fun n => _) _))
  end.
Next Obligation.
  apply (projT2 (Op.(aSPF).(ISO).(Tr).(NT) (ds n))).
  rewrite <-(eqseries_converges0_projT1 ds EQSERIES n).
  exact d.
Defined.
Next Obligation.
  unfold colimit_basic_obligation_1.
  intro n.
  pose proof (EQSERIES n) as AREQ.
  pose proof (eqseries_converges0_projT1 ds EQSERIES) as H.
  match type of H with | forall n, ?x = _ => pose x as s0 end.
  fold s0. fold s0 in d, H.
  match type of (H n) with _ = ?x => pose x as sn end.
  match type of (H (S n)) with _ = ?x => pose x as sSn end.
  fold sn. fold sSn.
  rewrite_eq_upto in AREQ. ss. rj2 AREQ.
  match type of AREQ with container_rel _ ?xx ?yy =>
    remember xx as x'; remember yy as y'
  end.
  match goal with |- eq_upto _ (projT2 ?xx _ _) (projT2 ?yy _ _) =>
    pose xx as x; pose yy as y;
    assert (EQx : x' = x) by ss; assert (EQy : y' = y) by ss
  end.
  destruct x as [sx fx]. destruct y as [sy fy]. fold @cttType in *.
  rewrite EQx in AREQ. rewrite EQy in AREQ.
  inversion AREQ. subst.
  match type of d with | degree ?ss a =>
    assert (EQ_shape : sy = ss)
  end. {
    specialize (H n). rewrite EQx in H. simpl in H. rewrite H. reflexivity.
  } subst.
  specialize (H1 a d).
  depdes H4. depdes H2.
  match goal with |- eq_upto _ ?xx ?yy =>
    replace xx with (fx a d); [replace yy with (fy a d)|]; ss; clear H1
  end.
  - match type of EQy with ?c = _ => pose (projT2 c) as yp2 end. ss.
    jm2eq.
    assert (EQs : degree s0 a = degree sSn a). {unfold sSn. rewrite <-H. reflexivity. }
    unshelve eapply (jmeq_equal_f _ _ EQs _ _ (fy a) (yp2 a)).
    + i. reflexivity.
    + eapply (jmeq_equal_f_simple _ _ _ fy yp2).
      * i. rewrite <-(H (S n)). reflexivity.
      * unfold yp2. rewrite EQy. ss.
    + rectjm.
  -  match type of EQx with ?c = _ => pose (projT2 c) as xp2 end. ss.
    jm2eq.
    assert (EQs : degree s0 a = degree sn a). {unfold sn. rewrite <-H. reflexivity. }
    unshelve eapply (jmeq_equal_f _ _ EQs _ _ (fx a) (xp2 a)).
    + i. reflexivity.
    + unfold xp2. eapply (jmeq_equal_f_simple _ _ _ fx xp2).
      * i. rewrite <-(H n). reflexivity.
      * unfold xp2. rewrite EQx. ss.
    + rectjm.
Qed.


Theorem colimit_basic_is_ub_eq_upto {C : CTT} : forall
  (ds : nat -> <[ C ]>)
  (EQSERIES : is_eqseries ds)
  (c : <[ C ]>)
  n
  (EX : exists (n0 : nat), forall (m : nat) (LE : n0 <= m), eq_upto (level_each n) c (ds m)),
  eq_upto (level_each n) c (colimit_basic ds EQSERIES).
Proof.
  induction C; i.
  - apply colimit_coin_basic_pre_is_ub_eq_upto_coin. ss.
  - simpl. rewrite_eq_upto. des.
    rj2.
    match goal with
    | |- container_rel _ ?x (existT _ ?s _) =>
      destruct x as [sx fx] eqn:Heqy;
      pose s as s0; fold s0
    end.
    assert (sx = s0).
    { hexploit (EX n0); [reflexivity|].
      intro EQUT. rewrite_eq_upto in EQUT. ss.
      rj2 EQUT. rewrite Heqy in EQUT.
      match type of EQUT with | container_rel _ _ ?x =>
        destruct x eqn:Heqc1
      end.
      inv EQUT. depdes H2 H4. unfold s0.
      pose proof (eqseries_converges0_projT1 ds EQSERIES n0) as EQs.
      rewrite EQs.
      match goal with |- _ = projT1 ?x =>
        match type of Heqc1 with | ?y = _ =>
          replace x with y by ss
        end
      end.
      rewrite Heqc1. ss.
    }
    subst. econs. i. apply H. clear H.
    exists n0. i. specialize (EX _ LE).
    rewrite_eq_upto in EX. ss. rj2 EX. rewrite Heqy in EX.
    depdes EX.
    match goal with | |- eq_upto _ _ ?RHS =>
      replace RHS with (f2 i p); eauto
    end.
    unfold colimit_basic_obligation_1.
    match goal with |- _ = projT2 ?xx _ _ => pose xx as c2 end.
    ss. fold cttType in *. jm2eq.
    assert (EQs : degree s0 i = degree (projT1 c2) i). {
      f_equal. apply (eqseries_converges0_projT1 ds EQSERIES). }
    unshelve eapply (jmeq_equal_f _ _ EQs _ _ (f2 i) (projT2 c2 i)).
    + i. reflexivity.
    + eapply (jmeq_equal_f_simple _ _ _ f2 (projT2 c2)). {
        i. match goal with |- (degree ?xx a -> _) = (degree ?yy a -> _) =>
          replace xx with yy; ss
        end. symmetry. apply (eqseries_converges0_projT1 ds EQSERIES). }
      unfold c2. rewrite <-x. ss.
    + rectjm.
Qed.

Lemma colimit_basic_sound {C : CTT}
  (es : nat -> <[ C ]>)
  (EQS : is_eqseries es) : forall n,
  eq_upto (level_each n) (es n) (colimit_basic es EQS).
Proof.
  i.
  apply colimit_basic_is_ub_eq_upto.
  exists n. i.
  apply eqseries_converges; ss.
Qed.

Definition repeating_series {C : CTT}
  (f : cFun C C) (c : <[ C ]>)
  (n : nat) : <[ C ]> :=
  applyn f (S n) c.

Definition repeating_series_help {C : CTT}
  (f : cFun C C) (c : <[ C ]>)
  (n : nat) :
  repeating_series f c (S n) = f (repeating_series f c n).
Proof.
  ss.
Qed.

Lemma eqseries_repeating_series {C : CTT}
  (f : cFun C C) (c : <[ C ]>)
  (PROD : productive (uniformP produce1) f) :
  is_eqseries (repeating_series f c).
Proof.
  eapply uniformP_HG' in PROD. 2: eapply produce1_monotone.
  unfold productive in *. ii. induction n; ss; i.
  - apply PROD. i. unfold uniformP_G' in H. des.
    specialize (H 0). ss. unshelve epose proof (H _) as H; try reflexivity.
    eapply eq_upto_mon; eauto. apply eq_upto_level_bot.
  - apply PROD. fold (@applyn). i. unfold uniformP_G' in H. des.
    specialize (H (S n)). ss. unshelve epose proof (H _) as H; try reflexivity.
    eapply eq_upto_mon; eauto.
Qed.

Module Type CocoFixpointType.
  Parameter fixpoint_constructive : forall {C : CTT}
    (f : cFun C C)
    (c_default : <[ C ]>)
    (PROD : productive (uniformP produce1) f), <[ C ]>.
  Parameter fixpoint_constructive_sound : forall {C : CTT}
    (f : cFun C C)
    (c_default : <[ C ]>)
    (PROD : productive (uniformP produce1) f),
    f (fixpoint_constructive f c_default PROD) = fixpoint_constructive f c_default PROD.
  Parameter fixpoint_constructive_unique : forall {C : CTT}
    (f : cFun C C)
    (c_default : <[ C ]>)
    (PROD : productive (uniformP produce1) f),
    forall x (EQ : f x = x), x = fixpoint_constructive f c_default PROD.
End CocoFixpointType.

Module CocoFixpoint : CocoFixpointType.

Definition fixpoint_constructive {C : CTT}
  (f : cFun C C)
  (c_default : <[ C ]>)
  (PROD : productive (uniformP produce1) f) : <[ C ]> :=
  colimit_basic _ (eqseries_repeating_series f c_default PROD).

Theorem fixpoint_constructive_sound {C : CTT}
  (f : cFun C C)
  (c_default : <[ C ]>)
  (PROD : productive (uniformP produce1) f) :
  f (fixpoint_constructive f c_default PROD) = fixpoint_constructive f c_default PROD.
Proof.
  apply full_eq_upto_unif. ii.
  etransitivity. 2:apply colimit_basic_sound.
  destruct n.
  - unfold repeating_series. ss. apply PROD. i.
    unfold uniformP in H. des.
    + subst. inv H0.
    + rewrite level_fun_each in H1. inversion H1.
  - rewrite repeating_series_help. apply PROD. i. unfold uniformP in H. des.
    + subst. inv H0.
    + assert (n = fl). {
        rewrite level_fun_each in H1. inv H1. reflexivity. }
      subst. symmetry. apply colimit_basic_sound.
Qed.

Theorem fixpoint_constructive_unique {C}
  (f : cFun C C)
  (c_default : <[ C ]>)
  (PROD : productive (uniformP produce1) f) :
  forall x (EQ : f x = x), x = fixpoint_constructive f c_default PROD.
Proof.
  i. apply full_eq_upto_unif. ii.
  induction n.
  - rewrite <- EQ. rewrite <- fixpoint_constructive_sound; ss.
    apply PROD. i. unfold uniformP in H. des.
    + subst. inv H0.
    + rewrite level_fun_each in H1. ss.
  - rewrite <- EQ. rewrite <- fixpoint_constructive_sound; ss.
    apply PROD. i. unfold uniformP in H. des.
    + subst. inv H0.
    + assert (n = fl). {
        rewrite level_fun_each in H1. inv H1. ss. }
      subst. ss.
Qed.

End CocoFixpoint.

Export CocoFixpoint.

Theorem fixpoint_exist1 {C}
  (f : cFun C C)
  (c_default : <[ C ]>)
  (PROD : productive (uniformP produce1) f) :
  exists ! x, f x = x.
Proof.
  exists (fixpoint_constructive f c_default PROD). split.
  - apply fixpoint_constructive_sound; ss.
  - i. symmetry. apply fixpoint_constructive_unique; ss.
Qed.

Require Import strong_em.

Definition cfixpoint {C : CTT}
  (f : cFun C C)
  (c_default : <[ C ]>) : <[ C ]> :=
  match (strong_em (productive (uniformP produce1) f)) with
    | left PROD => fixpoint_constructive f c_default PROD
    | right _ => c_default
  end.

Theorem fixpoint_sound {C}
  (f : cFun C C)
  (c_default : <[ C ]>)
  (PROD : productive (uniformP produce1) f) :
  f (cfixpoint f c_default) = cfixpoint f c_default.
Proof.
  unfold cfixpoint. des_ifs. apply fixpoint_constructive_sound; ss.
Qed.

Theorem fixpoint_unique {C}
  (f : cFun C C)
  (c_default : <[ C ]>)
  (PROD : productive (uniformP produce1) f) :
  forall x (EQ : f x = x), x = cfixpoint f c_default.
Proof.
  i. unfold cfixpoint. des_ifs.
  apply fixpoint_constructive_unique; auto.
Qed.

Global Opaque cfixpoint.

Lemma fixpoint_applyn {C}
  (n : nat)
  (f : cFun C C)
  (c_default : <[ C ]>)
  (PROD : productive (uniformP produce1) (applyn f n)) :
  f (cfixpoint (applyn f n) c_default) = cfixpoint (applyn f n) c_default.
Proof.
  pose proof (fixpoint_sound _ c_default PROD) as H.
  apply full_eq_upto_unif. induction n0.
  - rewrite <- H. rewrite applyn_prepost. apply PROD.
    i. unfold uniformP in H0. des; subst.
    + inv H1.
    + rewrite level_fun_each in H2. inv H2.
  - rewrite <- H. rewrite applyn_prepost. apply PROD.
    i. unfold uniformP in H0. des; subst.
    + inv H1.
    + rewrite level_fun_each in H2. inv H2. ss.
Qed.

Lemma fixpoint_applyn_explicit {C}
  (n : nat)
  (f1 f : cFun C C)
  (EQf : applyn f1 n = f)
  (c_default : <[ C ]>)
  (PROD : productive (uniformP produce1) f) :
  f1 (cfixpoint f c_default) = cfixpoint f c_default.
Proof.
  subst. apply fixpoint_applyn; ss.
Qed.