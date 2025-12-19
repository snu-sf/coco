Require Import stream.
Require Import spbase icombinator applyn.
From Coq Require Import Program.Tactics Lia.
From Paco Require Import paco.
Require Import sflib.
(* Axioms *)
Require Import FunctionalExtensionality.

Import StreamAll.

Variant streamrel_gen {T1 T2 : Type} (R : T1 -> T2 -> Prop) self :
    (stream T1) -> (stream T2) -> Prop :=
  | _streamrel_gen s1 s2
    (streamrel_Gen: R (head s1) (head s2) /\ self (tail s1) (tail s2)) :
    streamrel_gen R self s1 s2.
Lemma streamrel_mon {T1 T2} R : monotone2 (@streamrel_gen T1 T2 R).
Proof.
  unfold monotone2. i. induction IN.
  econs. des. split; eauto.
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
  unfold monotone2. i. induction IN.
  econs. des. split; eauto.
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
  destruct gx. ss. destruct x.
  depgen x0. depgen f. depgen fx. pcofix CIH; i.
  pfold. econs. split.
  - punfold fgx. depdes fgx. des. rewrite <- streamcorr_Gen.
    rewrite <- map_fix. unfold mapF. cosimpl_stream. ss.
  - punfold fgx. depdes fgx. des. inv streamcorr_Gen0; ss.
    specialize (CIH (tail s) f (fun i n => x0 i (S n)) H). ss.
    right. rewrite <- map_fix. unfold mapF. cosimpl_stream. ss.
  Qed.
  Next Obligation.
  destruct gx, gy. destruct x, x1. split; i.
  - econs. i. destruct i. depgen y. depgen x0. depgen fy. depgen fx. induction p; i; ss.
    + punfold H. punfold fgx. punfold fgy. depdes H fgx fgy. des.
      depdes streamrel_Gen0; ss. inv streamcorr_Gen2; ss. inv streamcorr_Gen1; ss.
      rewrite <- streamcorr_Gen, <- streamcorr_Gen0. auto.
    + punfold H. punfold fgx. punfold fgy. depdes H fgx fgy. des.
      depdes streamrel_Gen0; ss. inv streamcorr_Gen2; ss. inv streamcorr_Gen1; ss.
      specialize (IHp _ _ H (fun i n => x0 i (S n)) H0 (fun i n => y i (S n)) H1). ss.
  - inv H. depgen y. depgen x0. depgen fy. depgen fx. pcofix CIH; i.
    punfold fgx. punfold fgy. depdes fgx fgy. des.
    inv streamcorr_Gen2; ss. inv streamcorr_Gen1; ss.
    specialize (CIH (tail s) (tail s0) (fun i n => x0 i (S n)) H (fun i n => y i (S n)) H0). ss.
    pfold. econs. split.
    + rewrite streamcorr_Gen, streamcorr_Gen0. ss.
    + right. apply CIH. i. ss.
  Qed.
  Next Obligation.
  destruct gy. destruct x.
  apply stream_bisim_eq. depgen fz. depgen fx. depgen x0. pcofix CIH; i.
  punfold xRy. punfold zRy. depdes xRy zRy. des.
  inv streamcorr_Gen2; ss. inv streamcorr_Gen1; ss.
  pfold. econs. split.
  - rewrite streamcorr_Gen, streamcorr_Gen0. ss.
  - specialize (CIH (fun i n => x0 i (S n)) _ H _ H0).
    right. auto.
  Qed.
  Next Obligation.
  destruct gy, gz. destruct x, x1.
  f_equal. extensionality i. destruct i. extensionality n.
  depgen x2. depgen x0. depgen fx. induction n; i.
  - punfold xRy. punfold xRz. depdes xRy. depdes xRz. des.
    rewrite <- streamcorr_Gen, <- streamcorr_Gen0. ss.
  - punfold xRy. punfold xRz. depdes xRy. depdes xRz. des.
    inv streamcorr_Gen2; ss. inv streamcorr_Gen1; ss.
    specialize (IHn (tail s) (fun i n => x0 i (S n)) H (fun i n => x2 i (S n)) H0).
    ss.
  Qed.
  Next Obligation.
  unshelve eexists.
  { unshelve econs. { exact tt. } intros i n. destruct i. exact (head (drop n fx)). }
  ss. depgen fx. pcofix CIH; i.
  pfold. econs. split.
  { ss. }
  specialize (CIH (tail fx)).
  right.
  assert ((fun n : nat => head (drop n (tail fx))) = (fun n : nat => head (drop (S n) fx))).
  { extensionality n. unfold drop. ss. rewrite (applyn_prepost). ss. }
  rewrite <- H. ss.
  Qed.
  Next Obligation.
  destruct gy. destruct x.
  exists (map (x0 tt) (growing S 0)).
  enough (forall m, streamcorr (map (x0 tt) (growing S m)) (fun n : nat => x0 tt (m + n))).
  { specialize (H 0). ss. }
  pcofix CIH; i.
  pfold. econs. split.
  { rewrite <- map_fix, <- growing_fix. unfold mapF, growingF. cosimpl_stream.
    assert (m = m + 0) by nia. rewrite <- H. ss. }
  rewrite <- map_fix, <- growing_fix. unfold mapF, growingF. cosimpl_stream.
  specialize (CIH (S m)). right.
  assert ((fun n : nat => x0 tt (S m + n)) = (fun n : nat => x0 tt (m + S n))).
  { extensionality n. f_equal. nia. }
  rewrite <- H. ss.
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