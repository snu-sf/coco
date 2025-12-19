From Coq Require Import Program.
Require Import coco t5_Bisim.
From Paco Require Import paco.

Import StreamBisim.

Variant streamrel_gen {T1 T2 : Type} (R : T1 -> T2 -> Prop) self :
    (stream T1) -> (stream T2) -> Prop :=
  | _streamrel_gen s1 s2
    (streamrel_Gen: R (head s1) (head s2) /\ self (tail s1) (tail s2)) :
    streamrel_gen R self s1 s2.

Lemma streamrel_mon {T1 T2} R : monotone2 (@streamrel_gen T1 T2 R).
Proof.
  unfold monotone2. intros. induction IN.
  econstructor. destruct streamrel_Gen. split; eauto.
Qed.
Hint Extern 0 (monotone2 (streamrel_gen _)) =>
  apply streamrel_mon : paco.

Definition streamrel {T1 T2 : Type} R : stream T1 -> stream T2 -> Prop :=
  paco2 (streamrel_gen R) bot2.

Variant streamcorr_gen {A : Type} self :
    stream A -> (nat -> A) -> Prop :=
  | _streamcorr_gen s f
    (streamcorr_Gen : head s = f 0 /\ self (tail s) (fun n => f (S n))) :
    streamcorr_gen self s f.

Lemma streamcorr_mon {A} : monotone2 (@streamcorr_gen A).
Proof.
  unfold monotone2. intros. induction IN.
  econstructor. destruct streamcorr_Gen. split; eauto.
Qed.
Hint Extern 0 (monotone2 (streamcorr_gen)) =>
  apply streamcorr_mon : paco.

Definition streamcorr {A : Type} : stream A -> (nat -> A) -> Prop :=
  paco2 streamcorr_gen bot2.

Section UNSTREAM.

  Definition Unstream (X : unit -> Type) := stream (X tt).

  Definition Unstream_Functor : SFunctor Unstream
    := Build_SFunctor (Build_Functor _ (fun _ _ f => map (f tt))) (fun _ _ R => streamrel (@R tt)).

  Global Program Instance Unstream_RSPF : RSPFunctor Unstream
    := @Build_RSPFunctor _ _ Unstream_Functor unit (fun n _ => nat)
        (Build_RNatIso (Build_RNatTr _ _
          (fun X fx gx => match gx with existT _ n f => streamcorr fx (f tt) end) _ _)
            _ _ _ _).
  Next Obligation.
    destruct gx. simpl. destruct x.
    generalize dependent x0. generalize dependent f. generalize dependent fx.
    pcofix CIH; intros.
    pfold. econstructor. split.
    - punfold fgx. inversion fgx; subst. destruct streamcorr_Gen. rewrite <- H.
      rewrite <- map_fix. unfold mapF. cosimpl_stream. reflexivity.
    - punfold fgx. dependent destruction fgx. destruct streamcorr_Gen.
      inversion H0; subst; [| destruct H1].
      specialize (CIH (tail s) f (fun i n => x0 i (S n)) H1). simpl in *.
      right. rewrite <- map_fix. unfold mapF. cosimpl_stream. auto.
  Qed.
  Next Obligation.
    destruct gx, gy. destruct x, x1. split; intros.
    - econstructor. intros. destruct i.
      generalize dependent y. generalize dependent x0.
      generalize dependent fy. generalize dependent fx.
      induction p; intros; simpl in *.
      + punfold H. punfold fgx. punfold fgy.
        dependent destruction H. dependent destruction fgx. dependent destruction fgy.
        destruct streamrel_Gen, streamcorr_Gen, streamcorr_Gen0.
        rewrite <- H1, <- H3. auto.
      + punfold H. punfold fgx. punfold fgy.
      dependent destruction H. dependent destruction fgx. dependent destruction fgy.
      destruct streamrel_Gen, streamcorr_Gen, streamcorr_Gen0.
      destruct H0; [| destruct H0].
      destruct H2; [| destruct H2].
      destruct H4; [| destruct H4].
      specialize (IHp _ _ H0 (fun i n => x0 i (S n)) H2 (fun i n => y i (S n)) H4). eauto.
    - inversion H; subst; clear H. generalize dependent y. generalize dependent x0.
      generalize dependent fy. generalize dependent fx. pcofix CIH; intros.
      punfold fgx. punfold fgy.
      dependent destruction fgx. dependent destruction fgy.
      destruct streamcorr_Gen, streamcorr_Gen0.
      destruct H0; [| destruct H0].
      destruct H3; [| destruct H3].
      specialize (CIH (tail s) (tail s0) (fun i n => x0 i (S n)) H0 (fun i n => y i (S n)) H3).
      simpl in *. pfold. econstructor. split.
      + rewrite H, H2. eauto.
      + right. eauto.
  Qed.
  Next Obligation.
    destruct gy. destruct x. apply stream_bisim_eq.
    generalize dependent fz. generalize dependent fx. generalize dependent x0.
    pcofix CIH; intros. punfold xRy. punfold zRy.
    dependent destruction xRy. dependent destruction zRy.
    destruct streamcorr_Gen, streamcorr_Gen0.
    destruct H0; [| destruct H0]. destruct H2; [| destruct H2].
    pfold. econstructor. split.
    - rewrite H, H1. eauto.
    - right. specialize (CIH (fun i n => x0 i (S n)) _ H0 _ H2). eauto.
  Qed.
  Next Obligation.
    destruct gy, gz. destruct x, x1.
    f_equal. extensionality i. destruct i. extensionality n.
    generalize dependent x2. generalize dependent x0. generalize dependent fx.
    induction n; intros.
    - punfold xRy. punfold xRz.
      dependent destruction xRy. dependent destruction xRz.
      destruct streamcorr_Gen, streamcorr_Gen0.
      destruct H0; [| destruct H0]. destruct H2; [| destruct H2].
      rewrite <- H, <- H1. reflexivity.
    - punfold xRy. punfold xRz.
      dependent destruction xRy. dependent destruction xRz.
      destruct streamcorr_Gen, streamcorr_Gen0.
      destruct H0; [| destruct H0]. destruct H2; [| destruct H2].
      specialize (IHn (tail s) (fun i n => x0 i (S n)) H0 (fun i n => x2 i (S n)) H2).
      eauto.
  Qed.
  Next Obligation.
    unshelve eexists.
    - unshelve econstructor.
      + exact tt.
      + intros i n. destruct i. exact (head (applyn tail n fx)).
    - simpl. generalize dependent fx. pcofix CIH; intros.
      pfold. econstructor. split; try reflexivity.
      specialize (CIH (tail fx)). right.
      assert ((fun n : nat => head (applyn tail n (tail fx))) =
          (fun n : nat => head (applyn tail (S n) fx))). {
        extensionality n. simpl. rewrite (applyn_prepost). reflexivity. }
    rewrite <- H. eauto.
  Qed.
  Next Obligation.
    destruct gy. destruct x.
    exists (map (x0 tt) (growing S 0)).
    enough (forall m, streamcorr (map (x0 tt) (growing S m)) (fun n : nat => x0 tt (m + n))). {
      specialize (H 0). eauto. }
    pcofix CIH; intros.
    pfold. econstructor. split.
    - rewrite <- map_fix, <- growing_fix. unfold mapF, growingF. cosimpl_stream.
      replace (m+0) with m by nia. reflexivity.
    - rewrite <- map_fix, <- growing_fix. unfold mapF, growingF. cosimpl_stream.
      specialize (CIH (S m)). right.
      match goal with _:r _ ?f1 |- r _ ?f2 => replace f2 with f1; auto end.
      extensionality n. f_equal. nia.
  Qed.

  Global Program Instance Unstream_SPF : SPFunctor Unstream
    := RSPF_TO_SPF Unstream_RSPF.

End UNSTREAM.

Section STREAM.

  Variable C : Type.
  Variable F : (C -> Type) -> Type.
  Context `{SPFunctor _ F}.

  Definition Stream (X : C -> Type) := (stream (F X)).

  Global Program Instance Stream_SPF : SPFunctor Stream
    := @Comp_SPF C unit (fun _ => F) Unstream _ _.

End STREAM.