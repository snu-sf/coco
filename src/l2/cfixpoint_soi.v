Require Import l1all so soi.
From Coq Require Import Arith Lia Basics FunctionalExtensionality.
Require Import sflib.
(* Axioms *)
(* strong_em below *)

Definition soi_repeating_series {I} {C1 C2 : I -> CTT}
  (F : c2FunI C1 C2 C1 C2)
  (f : cFunI C1 C2)
  {i} (x : <[ C1 i ]>) (n : nat) :
		<[ C2 i ]> :=
  (applyn F (S n) f) i x.

Lemma soi_repeating_series_help {I} {C1 C2 : I -> CTT}
  (F : c2FunI C1 C2 C1 C2)
  (f : cFunI C1 C2)
  (n : nat) :
  (fun i x => soi_repeating_series F f x (S n)) = F (fun i x => soi_repeating_series F f x n).
Proof.
  ss.
Qed.

Lemma soi_eqseries_repeating_series {I} {C1 C2 : I -> CTT}
  R
  (F : c2FunI C1 C2 C1 C2)
  (f : cFunI C1 C2)
  (PROD : so_one_productiveI R F) :
  forall i n m (LE : m <l= level_each n),
  eq_productive_atI R i m
    (fun _ x => soi_repeating_series F f x n) (fun _ x => soi_repeating_series F f x (S n)).
Proof.
  unfold so_one_productiveI, so_productiveI, so_productive_atI in *. i.
  depgen m. depgen i.
  induction n; i.
  - eapply PROD; ss. i.
    eapply uniformP_GG'_R in Rel. 2: eapply produce1_monotone.
    unfold uniformP_G', produce1 in Rel. des.
    hexploit (Rel 0); ss.
    ii. eapply eq_upto_mon; eauto. apply eq_upto_level_bot.
  - do 2 rewrite soi_repeating_series_help.
    eapply PROD; i. ss.
    eapply IHn; eauto. i.
    eapply uniformP_GG'_R in Rel. 2: eapply produce1_monotone.
    unfold uniformP_G', produce1 in Rel. des.
    hexploit (Rel (S n)); ss.
Qed.

Program Definition soi_limit {I} {C1 C2 : I -> CTT}
  R
  (es : nat -> cFunI C1 C2)
  (So_eqseries : forall i n m (LE : m <l= level_each n), eq_productive_atI R i m (es n) (es (S n))) :
  cFunI C1 C2 :=
  fun i x => colimit_basic (fun n => es n i x) _.
Next Obligation.
  ii. eapply So_eqseries; ss.
  - reflexivity.
  - i. reflexivity.
Qed.

Lemma soi_limit_sound {I} {C1 C2 : I -> CTT}
  R
  (es : nat -> cFunI C1 C2)
  (So_eqseries : forall i n m (LE : m <l= level_each n), eq_productive_atI R i m (es n) (es (S n))) :
  forall i n m (LE : m <l= level_each n),
  eq_productive_atI R i m (es n) (soi_limit R es So_eqseries).
Proof.
  ii. unfold soi_limit.
  pose proof (So_eqseries i 0 (level_each 0)).
  hexploit H.
  { reflexivity. } i. unfold eq_productive_atI in H0.
  pose (colimit_basic_sound (fun n0 : nat => es n0 i c') (soi_limit_obligation_1 I C1 C2 R es So_eqseries i c')). ss.
  etransitivity.
  2 : { eapply eq_upto_mon. 2 : apply e. apply LE. }
  eapply So_eqseries in LE.
  rewrite eq_productive_atI_equiv in LE. des. eauto.
Qed.

Module Type CocoSoIFixpointType.
  Parameter soi_fixpoint_constructive : forall {I} {C1 C2 : I -> CTT}
    (F : c2FunI C1 C2 C1 C2)
    (R : forall i : I, Rel2 (level (C1 i)) (level (C2 i)))
    (default : cFunI C1 C2)
    (SPROD : so_one_productiveI R F), cFunI C1 C2.
  Parameter soi_fixpoint_constructive_sound : forall {I} {C1 C2 : I -> CTT}
    (F : c2FunI C1 C2 C1 C2)
    R
    (default : cFunI C1 C2)
    (SPROD : so_one_productiveI R F),
    F (soi_fixpoint_constructive F R default SPROD) = soi_fixpoint_constructive F R default SPROD.
  Parameter soi_fixpoint_constructive_unique : forall {I} {C1 C2 : I -> CTT}
    (F : c2FunI C1 C2 C1 C2)
    R
    (default : cFunI C1 C2)
    (SPROD : so_one_productiveI R F),
    forall x (EQ : F x = x), x = soi_fixpoint_constructive F R default SPROD.
End CocoSoIFixpointType.

Module CocoSoIFixpoint : CocoSoIFixpointType.

Definition soi_fixpoint_constructive {I} {C1 C2 : I -> CTT}
  (F : c2FunI C1 C2 C1 C2)
  R
  (default : cFunI C1 C2)
  (SPROD : so_one_productiveI R F) : cFunI C1 C2 :=
  soi_limit _ _ (soi_eqseries_repeating_series R F default SPROD).

Lemma soi_fixpoint_sound_pre {I} {C1 C2 : I -> CTT}
  (F : c2FunI C1 C2 C1 C2)
  R
  (default : cFunI C1 C2)
  (SPROD : so_one_productiveI R F) :
  forall i n, eq_productive_atI R i (level_each n)
    (F
      (soi_limit R (fun n0 _ x => soi_repeating_series F default x n0)
          (soi_eqseries_repeating_series R F default SPROD)))
    (soi_limit R (fun n0 _ x => soi_repeating_series F default x n0)
      (soi_eqseries_repeating_series R F default SPROD)).
Proof.
  i. epose proof (soi_limit_sound R) as SOUND.
  etransitivity; cycle 1.
  instantiate (1 := fun _ x => soi_repeating_series F default x n).
  eapply (SOUND (fun n _ x => soi_repeating_series F default x n)). reflexivity.
  etransitivity; cycle 1.
  symmetry. eapply soi_eqseries_repeating_series; eauto.
  unfold soi_repeating_series. reflexivity. eapply SPROD. i. des. ss.
  symmetry.
  eapply (SOUND (fun n _ x => soi_repeating_series F default x n)); ss.
  eapply uniformP_GG'_R in Rel. 2: eapply produce1_monotone.
  unfold uniformP_G', produce1 in Rel. des.
  hexploit (Rel n). { reflexivity. } des_ifs.
  { etransitivity; eauto. apply each_lord_mon. nia. }
  { etransitivity; eauto. apply level_bot_min. }
Qed.

Theorem soi_fixpoint_constructive_sound {I} {C1 C2 : I -> CTT}
  (F : c2FunI C1 C2 C1 C2)
  R
  (default : cFunI C1 C2)
  (SPROD : so_one_productiveI R F) :
  F (soi_fixpoint_constructive F R default SPROD) = soi_fixpoint_constructive F R default SPROD.
Proof.
  unfold soi_fixpoint_constructive.
	extensionality i. extensionality x.
  apply full_eq_upto_unif. ii.
  depgen x. eapply (eq_upto_eq_productive_at (R i)).
  apply soi_fixpoint_sound_pre.
Qed.

Theorem soi_fixpoint_constructive_unique {I} {C1 C2 : I -> CTT}
  (F : c2FunI C1 C2 C1 C2)
  R
  (default : cFunI C1 C2)
  (SPROD : so_one_productiveI R F) :
  forall x (EQ : F x = x), x = soi_fixpoint_constructive F R default SPROD.
Proof.
  i.
  assert (forall i n l (LE : l <l= level_each n), eq_productive_atI R i l x (soi_fixpoint_constructive F R default SPROD)).
  { i. depgen LE. depgen i. induction n; i.
    { rewrite <- EQ. rewrite <- soi_fixpoint_constructive_sound; auto.
      apply SPROD. i.
      eapply uniformP_GG'_R in Rel. 2: eapply produce1_monotone.
      unfold uniformP_G', produce1 in Rel. des.
      hexploit (Rel 0). { auto. } i.
      ii. eapply eq_upto_mon; eauto. apply eq_upto_level_bot.
    }
    { rewrite <- EQ. rewrite <- soi_fixpoint_constructive_sound; auto.
      apply SPROD. i.
      eapply uniformP_GG'_R in Rel. 2: eapply produce1_monotone.
      unfold uniformP_G', produce1 in Rel. des.
      hexploit (Rel (S n)). { auto. } i.
      auto.
    }
  }
  extensionality i. extensionality c.
  apply full_eq_upto_unif. i. eapply H. { reflexivity. }
  i. reflexivity.
Qed.

End CocoSoIFixpoint.

Export CocoSoIFixpoint.

Theorem soi_fixpoint_constructive_exist1 {I} {C1 C2 : I -> CTT}
  (F : c2FunI C1 C2 C1 C2)
  R
  (default : cFunI C1 C2)
  (SPROD : so_one_productiveI R F) :
  exists ! x, F x = x.
Proof.
  exists (soi_fixpoint_constructive F R default SPROD). unfold unique. split.
  - apply soi_fixpoint_constructive_sound; auto.
  - i. symmetry. apply soi_fixpoint_constructive_unique; auto.
Qed.

Lemma so_productiveI_fp_productive_pre {I} {C1 C2 : I -> CTT} :
  forall R (Q : forall i1 i2, Rel2 (level (C2 i1)) (level (C2 i2)))
  (F : c2FunI C1 C2 C1 C2)
  fp
  (FIX : fp = F fp)
  (Q_cond : forall i1 i2 nb mb, Q i1 i2 nb mb -> uniformP_G produce1 nb mb)
  (SPROD : so_productiveI R R Q F),
  forall i n, forall m (LE : m <l= level_each n), eq_productive_atI R i m fp fp.
Proof.
  unfold so_productiveI, so_productive_atI, productive. i.
  depgen m i n.
  induction n; i.
  { rewrite FIX. apply SPROD. i. apply Q_cond in Rel.
    eapply uniformP_GG'_R in Rel. 2: eapply produce1_monotone.
    unfold uniformP_G', produce1 in Rel. des.
    hexploit (Rel 0). { auto. }
    ii. eapply eq_upto_mon; eauto. apply eq_upto_level_bot. }
  rewrite FIX. apply SPROD. i. apply Q_cond in Rel.
  eapply uniformP_GG'_R in Rel. 2: eapply produce1_monotone.
  unfold uniformP_G', produce1 in Rel. des.
  hexploit (Rel (S n)). { auto. }
  i. auto.
Qed.

Lemma so_productiveI_fp_productive {I} {C1 C2 : I -> CTT} :
  forall R (Q : forall i1 i2, Rel2 (level (C2 i1)) (level (C2 i2))) i
  (OUTBDD : weakly_asymptotically_stabilizes (R i))
  (F : c2FunI C1 C2 C1 C2)
  fp
  (FIX : fp = F fp)
  (Q_cond : forall i1 i2 nb mb, Q i1 i2 nb mb -> uniformP_G produce1 nb mb)
  (SPROD : so_productiveI R R Q F),
  productive (R i) (fp i).
Proof.
  unfold so_productiveI, productive. i.
  enough (eq_productive_atI R i n fp fp).
  { rewrite eq_productive_atI_equiv in H. des. apply H; ss. }
  depgen n.
  enough (forall n, eq_productive_atI R i n fp fp).
  { i. specialize (H n). ss. }
  assert (forall n, forall m (LE : m <l= level_each n), eq_productive_atI R i m fp fp).
  { eapply so_productiveI_fp_productive_pre; eauto. }
  i. specialize (OUTBDD n). des.
  { des. eapply H; eauto. }
  ii.
  enough (fp i c = fp i c'). { rewrite H0. reflexivity. }
  apply full_eq_upto_unif. i. specialize (OUTBDD n0). des.
  specialize (H n0' (level_each n0')). hexploit H. { reflexivity. }
  i. eapply eq_upto_mon. instantiate (1 := level_each n0').
  { apply each_lord_mon. auto. }
  apply H0. i.
  apply EQ. eapply OUTBDD0; eauto.
Qed.

Theorem soi_fixpoint_constructive_productive {I} {C1 C2 : I -> CTT}
  (F : c2FunI C1 C2 C1 C2)
  R i
  (default : cFunI C1 C2)
  (OUTBDD : weakly_asymptotically_stabilizes (R i))
  (SPROD : so_one_productiveI R F) :
  productive (R i) (soi_fixpoint_constructive F R default SPROD i).
Proof.
  eapply so_productiveI_fp_productive; eauto; ss.
  symmetry. eapply soi_fixpoint_constructive_sound; eauto.
Qed.

(* Lemma so_productiveI_fp_productive_alt {I} {C1 C2 : I -> CTT} :
  forall R (Q : forall i1 i2, Rel2 (level (C2 i1)) (level (C2 i2)))
  (F : c2FunI C1 C2 C1 C2)
  fp
  (FIX : fp = F fp)
  (Q_cond : forall i, well_founded (Q i i))
  (SPROD : so_productiveI R R Q F),
  forall i, productive (R i) (fp i).
Proof.
  unfold so_productive, productive. i.
  enough (eq_productive_atI R i n fp fp).
  { rewrite eq_productive_atI_equiv in H. des. apply H; ss. }
  depgen n.
  enough (forall n, eq_productive_atI R i n fp fp).
  { i. specialize (H n). ss. }
  apply (well_founded_ind (Q_cond i)).
  i. rewrite FIX. apply SPROD. auto.
Qed. *)

Require Import strong_em.

Definition cfixpoint_soi {I} {C1 C2 : I -> CTT}
  (F : c2FunI C1 C2 C1 C2)
  R
  (default : cFunI C1 C2) : cFunI C1 C2 :=
  match (strong_em (so_one_productiveI R F)) with
    | left PROD => soi_fixpoint_constructive F R default PROD
    | right _ => default
  end.

Theorem soi_fixpoint_sound {I} {C1 C2 : I -> CTT}
  (F : c2FunI C1 C2 C1 C2)
  R
  (default : cFunI C1 C2)
  (SPROD : so_one_productiveI R F) :
  F (cfixpoint_soi F R default) = cfixpoint_soi F R default.
Proof.
  unfold cfixpoint_soi. des_ifs.
  apply soi_fixpoint_constructive_sound; auto.
Qed.

Theorem soi_fixpoint_unique {I} {C1 C2 : I -> CTT}
  (F : c2FunI C1 C2 C1 C2)
  R
  (default : cFunI C1 C2)
  (SPROD : so_one_productiveI R F) :
  forall x (EQ : F x = x), x = cfixpoint_soi F R default.
Proof.
  i. unfold cfixpoint_soi. des_ifs.
  apply soi_fixpoint_constructive_unique; auto.
Qed.

Theorem soi_fixpoint_productive {I} {C1 C2 : I -> CTT}
  (F : c2FunI C1 C2 C1 C2)
  R i
  (default : cFunI C1 C2)
  (OUTBDD : weakly_asymptotically_stabilizes (R i))
  (SPROD : so_one_productiveI R F) :
  productive (R i) (cfixpoint_soi F R default i).
Proof.
  eapply so_productiveI_fp_productive; eauto; ss.
  symmetry. eapply soi_fixpoint_sound; eauto.
Qed.

Global Opaque cfixpoint_soi.