Require Import l1all so.
From Coq Require Import Arith Lia Basics FunctionalExtensionality.
Require Import sflib.
(* Axioms *)
(* strong_em below *)

Definition so_repeating_series {C1 C2 : CTT}
  (F : c2Fun C1 C2 C1 C2)
  (f : cFun C1 C2)
  (x : <[ C1 ]>)
  (n : nat) : <[ C2 ]> :=
  (applyn F (S n) f) x.

Lemma so_repeating_series_help {C1 C2 : CTT}
  (F : c2Fun C1 C2 C1 C2)
  (f : cFun C1 C2)
  (n : nat) :
  (fun x => so_repeating_series F f x (S n)) = F (fun x => so_repeating_series F f x n).
Proof.
  ss.
Qed.

Lemma so_eqseries_repeating_series {C1 C2 : CTT}
  R
  (F : c2Fun C1 C2 C1 C2)
  (f : cFun C1 C2)
  (PROD : so_one_productive R F) :
  forall n m (LE : m <l= level_each n),
  eq_productive_at R m
    (fun x => so_repeating_series F f x n) (fun x => so_repeating_series F f x (S n)).
Proof.
  unfold so_one_productive, so_productive in *. i.
  depgen m.
  induction n; i.
  - eapply PROD; ss. i.
    eapply uniformP_GG'_R in H. 2:eapply produce1_monotone.
    unfold uniformP_G', produce1 in H. des.
    hexploit (H 0); ss.
    ii. eapply eq_upto_mon; eauto. apply eq_upto_level_bot.
  - do 2 rewrite so_repeating_series_help.
    eapply PROD; i. ss.
    eapply IHn; eauto. i.
    eapply uniformP_GG'_R in H. 2:eapply produce1_monotone.
    unfold uniformP_G', produce1 in H. des.
    hexploit (H (S n)); ss.
Qed.

Program Definition so_limit {C1 C2 : CTT}
  R
  (es : nat -> cFun C1 C2)
  (So_eqseries : forall n m (LE : m <l= level_each n), eq_productive_at R m (es n) (es (S n))) :
  cFun C1 C2 :=
  fun x => colimit_basic (fun n => es n x) _.
Next Obligation.
  ii. eapply So_eqseries; ss.
  - reflexivity.
  - i. reflexivity.
Qed.

Lemma so_limit_sound {C1 C2 : CTT}
  R
  (es : nat -> cFun C1 C2)
  (So_eqseries : forall n m (LE : m <l= level_each n), eq_productive_at R m (es n) (es (S n))) :
  forall n m (LE : m <l= level_each n),
  eq_productive_at R m (es n) (so_limit R es So_eqseries).
Proof.
  ii. unfold so_limit.
  pose proof (So_eqseries 0 (level_each 0)).
  hexploit H.
  { reflexivity. } i. unfold eq_productive_at in H0.
  pose (colimit_basic_sound (fun n0 : nat => es n0 c2) (so_limit_obligation_1 C1 C2 R es So_eqseries c2)). ss.
  etransitivity.
  2 : { eapply eq_upto_mon. 2 : apply e. apply LE. }
  eapply eq_productive_equiv_pre2; eauto.
Qed.

Module Type CocoSoFixpointType.
  Parameter so_fixpoint_constructive : forall {C1 C2 : CTT}
    (F : c2Fun C1 C2 C1 C2)
    (R : Rel2 (level C1) (level C2))
    (default : cFun C1 C2)
    (SPROD : so_one_productive R F), cFun C1 C2.
  Parameter so_fixpoint_constructive_sound : forall {C1 C2 : CTT}
    (F : c2Fun C1 C2 C1 C2)
    R
    (default : cFun C1 C2)
    (SPROD : so_one_productive R F),
    F (so_fixpoint_constructive F R default SPROD) = so_fixpoint_constructive F R default SPROD.
  Parameter so_fixpoint_constructive_unique : forall {C1 C2 : CTT}
    (F : c2Fun C1 C2 C1 C2)
    R
    (default : cFun C1 C2)
    (SPROD : so_one_productive R F),
    forall x (EQ : F x = x), x = so_fixpoint_constructive F R default SPROD.
End CocoSoFixpointType.

Module CocoSoFixpoint : CocoSoFixpointType.

Definition so_fixpoint_constructive {C1 C2 : CTT}
  (F : c2Fun C1 C2 C1 C2)
  R
  (default : cFun C1 C2)
  (SPROD : so_one_productive R F) : cFun C1 C2 :=
  so_limit _ _ (so_eqseries_repeating_series R F default SPROD).

Lemma so_fixpoint_sound_pre {C1 C2 : CTT}
  (F : c2Fun C1 C2 C1 C2)
  R
  (default : cFun C1 C2)
  (SPROD : so_one_productive R F) :
  forall n, eq_productive_at R (level_each n)
    (F
      (so_limit R (fun n0 x => so_repeating_series F default x n0)
          (so_eqseries_repeating_series R F default SPROD)))
    (so_limit R (fun n0 x => so_repeating_series F default x n0)
      (so_eqseries_repeating_series R F default SPROD)).
Proof.
  i. epose proof (so_limit_sound R) as SOUND.
  etransitivity; cycle 1.
  instantiate (1 := fun x => so_repeating_series F default x n).
  eapply (SOUND (fun n x => so_repeating_series F default x n)). reflexivity.
  etransitivity; cycle 1.
  symmetry. eapply so_eqseries_repeating_series; eauto.
  unfold so_repeating_series. reflexivity. eapply SPROD. i. des. ss.
  symmetry.
  eapply (SOUND (fun n x => so_repeating_series F default x n)); ss.
  eapply uniformP_GG'_R in H. 2:eapply produce1_monotone.
  unfold uniformP_G', produce1 in H. des.
  hexploit (H n). { reflexivity. } i. des_ifs.
  { etransitivity; eauto. apply each_lord_mon. nia. }
  { etransitivity; eauto. apply level_bot_min. }
Qed.

Theorem so_fixpoint_constructive_sound {C1 C2 : CTT}
  (F : c2Fun C1 C2 C1 C2)
  R
  (default : cFun C1 C2)
  (SPROD : so_one_productive R F) :
  F (so_fixpoint_constructive F R default SPROD) = so_fixpoint_constructive F R default SPROD.
Proof.
  unfold so_fixpoint_constructive.
  extensionality x.
  apply full_eq_upto_unif. ii.
  depgen x. eapply (eq_upto_eq_productive_at R).
  apply so_fixpoint_sound_pre.
Qed.

Theorem so_fixpoint_constructive_unique {C1 C2 : CTT}
  (F : c2Fun C1 C2 C1 C2)
  R
  (default : cFun C1 C2)
  (SPROD : so_one_productive R F) :
  forall x (EQ : F x = x), x = so_fixpoint_constructive F R default SPROD.
Proof.
  i.
  assert (forall n l (LE : l <l= level_each n), eq_productive_at R l x (so_fixpoint_constructive F R default SPROD)).
  { induction n; i.
    { rewrite <- EQ. rewrite <- so_fixpoint_constructive_sound; auto.
      apply SPROD. i.
      eapply uniformP_GG'_R in H. 2:eapply produce1_monotone.
      unfold uniformP_G', produce1 in H. des.
      hexploit (H 0); ss.
      ii. eapply eq_upto_mon; eauto. apply eq_upto_level_bot.
    }
    { rewrite <- EQ. rewrite <- so_fixpoint_constructive_sound; auto.
      apply SPROD. i.
      eapply uniformP_GG'_R in H. 2:eapply produce1_monotone.
      unfold uniformP_G', produce1 in H. des.
      hexploit (H (S n)); ss. i. auto.
    }
  }
  extensionality c.
  apply full_eq_upto_unif. i. eapply H. { reflexivity. }
  i. reflexivity.
Qed.

End CocoSoFixpoint.

Export CocoSoFixpoint.

Theorem so_fixpoint_constructive_exist1 {C1 C2 : CTT}
  (F : c2Fun C1 C2 C1 C2)
  R
  (default : cFun C1 C2)
  (SPROD : so_one_productive R F) :
  exists ! x, F x = x.
Proof.
  exists (so_fixpoint_constructive F R default SPROD). unfold unique. split.
  - apply so_fixpoint_constructive_sound; auto.
  - i. symmetry. apply so_fixpoint_constructive_unique; auto.
Qed.

Lemma so_productive_fp_productive_pre {C1 C2 : CTT} :
  forall R (Q : Rel2 (level C2) (level C2))
  (F : c2Fun C1 C2 C1 C2)
  fp
  (FIX : fp = F fp)
  (Q_cond : forall nb mb, Q nb mb -> uniformP_G produce1 nb mb)
  (SPROD : so_productive R R Q F),
  forall n, forall m (LE : m <l= level_each n), eq_productive_at R m fp fp.
Proof.
  unfold so_productive, productive. i.
  depgen m n.
  induction n; i.
  { rewrite FIX. apply SPROD. i. apply Q_cond in H.
    eapply uniformP_GG'_R in H. 2:eapply produce1_monotone.
    unfold uniformP_G', produce1 in H. des.
    hexploit (H 0). { auto. }
    ii. eapply eq_upto_mon; eauto. apply eq_upto_level_bot. }
  rewrite FIX. apply SPROD. i. apply Q_cond in H.
  eapply uniformP_GG'_R in H. 2:eapply produce1_monotone.
  unfold uniformP_G', produce1 in H. des.
  hexploit (H (S n)). { auto. }
  i. auto.
Qed.

Lemma so_productive_fp_productive {C1 C2 : CTT} :
  forall R (Q : Rel2 (level C2) (level C2))
  (OUTBDD : weakly_asymptotically_stabilizes R)
  (F : c2Fun C1 C2 C1 C2)
  fp
  (FIX : fp = F fp)
  (Q_cond : forall nb mb, Q nb mb -> uniformP_G produce1 nb mb)
  (SPROD : so_productive R R Q F),
  productive R fp.
Proof.
  unfold so_productive, productive. i.
  enough (eq_productive_at R n fp fp).
  { rewrite eq_productive_equiv in H. des. apply H; ss. }
  depgen n.
  enough (forall n, eq_productive_at R n fp fp).
  { i. specialize (H n). ss. }
  assert (forall n, forall m (LE : m <l= level_each n), eq_productive_at R m fp fp).
  { eapply so_productive_fp_productive_pre; eauto. }
  i. specialize (OUTBDD n). des.
  { des. eapply H; eauto. }
  ii.
  enough (fp c1 = fp c2). { rewrite H0. reflexivity. }
  apply full_eq_upto_unif. i. specialize (OUTBDD n0). des.
  specialize (H n0' (level_each n0')). hexploit H. { reflexivity. }
  i. eapply eq_upto_mon. instantiate (1 := level_each n0').
  { apply each_lord_mon. auto. }
  apply H0. i.
  apply EQ. eapply OUTBDD0; eauto.
Qed.

Theorem so_fixpoint_constructive_productive {C1 C2 : CTT}
  (F : c2Fun C1 C2 C1 C2)
  R
  (default : cFun C1 C2)
  (OUTBDD : weakly_asymptotically_stabilizes R)
  (SPROD : so_one_productive R F) :
  productive R (so_fixpoint_constructive F R default SPROD).
Proof.
  eapply so_productive_fp_productive; eauto.
  symmetry. eapply so_fixpoint_constructive_sound; eauto.
Qed.

Lemma so_productive_fp_productive_alt {C1 C2 : CTT} :
  forall R (Q : Rel2 (level C2) (level C2))
  (F : c2Fun C1 C2 C1 C2)
  fp
  (FIX : fp = F fp)
  (Q_cond : well_founded Q)
  (SPROD : so_productive R R Q F),
  productive R fp.
Proof.
  unfold so_productive, productive. i.
  enough (eq_productive_at R n fp fp).
  { rewrite eq_productive_equiv in H. des. apply H; ss. }
  depgen n.
  enough (forall n, eq_productive_at R n fp fp).
  { i. specialize (H n). ss. }
  apply (well_founded_ind Q_cond).
  i. rewrite FIX. apply SPROD. auto.
Qed.

Require Import strong_em.

Definition cfixpoint_so {C1 C2 : CTT}
  (F : c2Fun C1 C2 C1 C2)
  R
  (default : cFun C1 C2) : cFun C1 C2 :=
  match (strong_em (so_one_productive R F)) with
    | left PROD => so_fixpoint_constructive F R default PROD
    | right _ => default
  end.

Theorem so_fixpoint_sound {C1 C2 : CTT}
  (F : c2Fun C1 C2 C1 C2)
  R
  (default : cFun C1 C2)
  (SPROD : so_one_productive R F) :
  F (cfixpoint_so F R default) = cfixpoint_so F R default.
Proof.
  unfold cfixpoint_so. des_ifs.
  apply so_fixpoint_constructive_sound; auto.
Qed.

Theorem so_fixpoint_unique {C1 C2 : CTT}
  (F : c2Fun C1 C2 C1 C2)
  R
  (default : cFun C1 C2)
  (SPROD : so_one_productive R F) :
  forall x (EQ : F x = x), x = cfixpoint_so F R default.
Proof.
  i. unfold cfixpoint_so. des_ifs.
  apply so_fixpoint_constructive_unique; auto.
Qed.

Theorem so_fixpoint_productive {C1 C2 : CTT}
  (F : c2Fun C1 C2 C1 C2)
  R
  (default : cFun C1 C2)
  (OUTBDD : weakly_asymptotically_stabilizes R)
  (SPROD : so_one_productive R F) :
  productive R (cfixpoint_so F R default).
Proof.
  eapply so_productive_fp_productive; eauto.
  symmetry. eapply so_fixpoint_sound; eauto.
Qed.

Global Opaque cfixpoint_so.