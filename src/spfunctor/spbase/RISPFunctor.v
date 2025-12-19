Set Implicit Arguments.

Require Import index wf IFunctor hott ISPFunctor.
(* Axioms *)
From Coq Require Import ClassicalDescription.

Section RISPFUNCTOR.
(* R for relation-based NT *)

  Class RNatTr C (F G: iType C -> Type) `{SFunctor _ F} `{SFunctor _ G} : Type :=
    {
      RNT : forall (X: iType C), F X -> G X -> Prop;
      MAP_REQUIV : forall X1 X2 (f: forall i, X1 i -> X2 i) (fx : F X1) (gx : G X1) (fgx : RNT fx gx),
          RNT (map f fx) (map f gx);
      REL_REQUIV : forall X Y (R: forall i, X i -> Y i -> Prop)
                           (fx : F X) (fy : F Y) (gx : G X) (gy : G Y)
                           (fgx : RNT fx gx) (fgy : RNT fy gy),
          rel R fx fy <-> rel R gx gy;
    }.

  Class RNatIso C (F G: iType C -> Type) `{SFunctor _ F} `{SFunctor _ G} : Type :=
    {
      RTr :: @RNatTr C F G _ _;
      RINJECTIVE : forall X (gy : G X) (fx fz: F X) (xRy : RTr.(RNT) _ fx gy) (zRy : RTr.(RNT) _ fz gy), fx = fz;
      RFUNCTIONAL : forall X (fx: F X) (gy gz : G X) (xRy : RTr.(RNT) _ fx gy) (xRz : RTr.(RNT) _ fx gz), gy = gz;
      RSERIAL : forall X (fx : F X), exists (gy : G X), RTr.(RNT) _ fx gy;
      RSURJECTIVE : forall X (gy: G X), exists (fx : F X), RTr.(RNT) _ fx gy;
    }.

  Class RSPFunctor C (F : (C -> Type) -> Type)
    := {
        RFn :: SFunctor F;
        rshape : Type;
        rdegree : rshape -> C -> Type;
        RISO :: @RNatIso _ F (Container rdegree) _ _;
       }.

  Program Definition rnt_to_nt {C F} (RSPF : RSPFunctor F) :
    forall (X : iType C), F X -> Container degree X :=
    fun X fx =>
      @constructive_definite_description (Container degree X) (fun fy : Container degree X => RSPF.(RISO).(RTr).(RNT) _ fx fy) _.
  Next Obligation.
    destruct (RSPF.(RISO).(RSERIAL) X fx) as [x RNT].
    exists x. unfold unique. split; auto. intros x' RNT'.
    apply (RSPF.(RISO).(RFUNCTIONAL) X fx); auto.
  Qed.
  Program Definition rnt_to_ntinv {C F} (RSPF : RSPFunctor F) :
    forall (X : iType C), Container degree X -> F X :=
    fun X fy =>
      @constructive_definite_description (F X) (fun fx : F X => RSPF.(RISO).(RTr).(RNT) _ fx fy) _.
  Next Obligation.
    destruct (RSPF.(RISO).(RSURJECTIVE) X fy) as [x RNT].
    exists x. unfold unique. split; auto. intros x' RNT'.
    apply (RSPF.(RISO).(RINJECTIVE) X fy); auto.
  Qed.

  Program Definition rsp_nt {C F} (RSPF : RSPFunctor F) : @NatIso C F (Container RSPF.(rdegree)) _ _ :=
    Build_NatIso (Build_NatTr _ _ (rnt_to_nt RSPF) _ _) (rnt_to_ntinv RSPF) _ _.
  Next Obligation.
    unfold rnt_to_nt, sigTimply.
    match goal with |- context[proj1_sig ?s] => destruct s as [x2 r2] eqn:EQ2 end. simpl.
    match goal with |- context[proj1_sig ?s] => destruct s as [x1 r1] eqn:EQ1 end. simpl.
    replace x2 with (map f x1); swap 1 2. {
      eapply RSPF.(RISO).(RFUNCTIONAL); eauto.
      eapply RSPF.(RISO).(RTr).(MAP_REQUIV); eauto. }
    destruct x1. simpl. unfold sigTimply. simpl. reflexivity.
  Qed.
  Next Obligation.
    unfold rnt_to_nt, sigTimply.
    match goal with |- context[proj1_sig ?s] => destruct s as [x1 r1] eqn:EQ1 end. simpl.
    match goal with |- context[proj1_sig ?s] => destruct s as [x2 r2] eqn:EQ2 end. simpl.
    rewrite RSPF.(RISO).(RTr).(REL_REQUIV); eauto.
    destruct x1, x2. simpl. split; intro; auto.
  Qed.
  Next Obligation.
    unfold rnt_to_ntinv, rnt_to_nt.
    match goal with |- context[proj1_sig ?s] => destruct s as [x1 r1] eqn:EQ1 end. simpl.
    match goal with _ :  context[proj1_sig ?s] |-_ => destruct s as [x2 r2] eqn:EQ2 end. simpl in *.
    eapply RSPF.(RISO).(RINJECTIVE); eauto.
  Qed.
  Next Obligation.
    unfold rnt_to_ntinv, rnt_to_nt.
    match goal with |- context[proj1_sig ?s] => destruct s as [x1 r1] eqn:EQ1 end. simpl.
    match goal with _ :  context[proj1_sig ?s] |-_ => destruct s as [x2 r2] eqn:EQ2 end. simpl in *.
    eapply RSPF.(RISO).(RFUNCTIONAL); eauto.
  Qed.
  Definition RSPF_TO_SPF {C F} (RSPF : RSPFunctor F) : SPFunctor F :=
    Build_SPFunctor (@rsp_nt C F RSPF).

End RISPFUNCTOR.

Unset Implicit Arguments.