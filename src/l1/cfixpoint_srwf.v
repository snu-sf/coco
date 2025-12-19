Require Import l0all ctt productivity function_combinator level_if.
From Coq Require Import Arith Lia RelationClasses ChoiceFacts.
Require Import sflib.
(* Axioms *)
From Coq Require Import FunctionalExtensionality Eqdep ClassicalDescription IndefiniteDescription ClassicalUniqueChoice.
Require Import utilaxiomall.

(* colimit_comb *)

Program Definition colimit_comb_pre {A : Type} {F : (A -> Type) -> Type} {SPF : SPFunctor F} {B : A -> Type}
  (CID : ConstructiveIndefiniteDescription)
  (I: Type)
  (R : I -> I -> Prop)
  (PRE : PreOrder R)
  (f : I -> F B)
  (colimit_base : forall (a : A) (I : Type) (R : I -> I -> Prop) (PRE : PreOrder R) (default : B a) (f : I -> B a), B a)
  (EX : exists i, exists sh,
    forall i' (LE : R i i'), @ar_shape _ _ SPF _ (f i') = sh) : F B :=
  let (i,e) := CID I _ EX in
  let (sh,e0) := CID _ _ e in
  SPF.(ISO).(NTinv) (existT _ sh (fun a d => colimit_base a
    { i' : I | R i i' }
    (fun x y => R (proj1_sig x) (proj1_sig y))
    _
    (projT2 (SPF.(ISO).(Tr).(NT) (f i)) _
      (eq_rect sh (fun T => degree T a) d (projT1 (NT Tr (f i))) _))
    (fun X => let (i', Pr_i') := X in
      projT2 (SPF.(ISO).(Tr).(NT) (f i')) _
      (eq_rect sh (fun T => degree T a) d (projT1 (NT Tr (f i'))) _))
    )).
Next Obligation.
  econs; ii; [reflexivity | etransitivity; eauto].
Qed.
Next Obligation.
  erewrite <-e0; reflexivity.
Qed.
Next Obligation.
  rewrite <-(e0 i' Pr_i'). reflexivity.
Qed.

Definition colimit_comb {A : Type} {F : (A -> Type) -> Type} {SPF : SPFunctor F} {B : A -> Type}
  (CID : ConstructiveIndefiniteDescription)
  (EXMID : classic_informative)
  (I: Type)
  (R : I -> I -> Prop)
  (PRE : PreOrder R)
  (default : F B)
  (f : I -> F B)
  (colimit_base : forall (a : A) (I : Type) (R : I -> I -> Prop) (PRE : PreOrder R) (default : B a) (f : I -> B a), B a) : F B :=
  match EXMID (exists i, exists sh,
    forall i' (LE : R i i'), @ar_shape _ _ SPF _ (f i') = sh) with
  | left e => @colimit_comb_pre A F SPF B CID I R PRE f colimit_base e
  | _ => default
  end.

Fixpoint cttcolimit {C} : forall (CID : ConstructiveIndefiniteDescription) (EXMID : classic_informative)
  (I : Type) (R : I -> I -> Prop) (PRE : PreOrder R) (default : <[ C ]>) (f : I -> <[ C ]>), <[ C ]> :=
  match C with
  | cttLeaf spe =>
    (fun CID EXMID I R PRE default f =>
      colimit_coin (projT1 spe) I R PRE default f)
  | cttNode A Op Ch =>
    (fun CID EXMID I R PRE default f =>
      @colimit_comb A Op.(aF) Op.(aSPF) _ CID EXMID I R PRE default f (fun a I R PRE => @cttcolimit (Ch a) CID EXMID I R PRE))
  end.

Lemma cttcolimit_sound {C} : forall (CID : ConstructiveIndefiniteDescription) (EXMID : classic_informative)
  (I : Type) (R : I -> I -> Prop) (PRE : PreOrder R) (Strongly_Connected : forall i1 i2, R i1 i2 \/ R i2 i1) (default : <[ C ]>) (ds: I -> <[ C ]>)
  (c : <[ C ]>) (n : level C)
  (EX : exists (i' : I), forall (i'' : I) (LE : R i' i''), eq_upto n c (ds i'')),
  eq_upto n c (cttcolimit CID EXMID I R PRE default ds).
Proof.
  induction C; i.
  - ss. unfold eq_upto in *. apply colimit_coin_is_ub_eq_upto_coin; auto.
  - rewrite_eq_upto. des_ifs. ss. rj2.
    match goal with
    | |- container_rel _ ?x ?y =>
      remember x; remember y
    end.
    destruct c0, c1.
    unfold colimit_comb in Heqc1. des_ifs.
    + des.
      assert (sh_EQ1 : x = sh).
      { destruct (Strongly_Connected i' i).
        - (* i *)
          erewrite <-e; try reflexivity. unfold ar_shape.
          specialize (EX _ H0). rewrite_eq_upto in EX.
          rj2 EX. rewrite <- Heqc0 in EX. depdes_ EX.
          match goal with |- _ = projT1 ?xx =>
          match type of x with _ = ?yy =>
            replace xx with yy; ss
          end
          end.
          rewrite <-x. ss.
        - (* i' *)
          rewrite <-(e _ H0). unfold ar_shape.
          hexploit EX. { reflexivity. } intro Hrel.
          rewrite_eq_upto in Hrel. rj2 Hrel. rewrite <- Heqc0 in Hrel. depdes_ Hrel.
          match goal with |- _ = projT1 ?xx =>
          match type of x with _ = ?yy =>
            replace xx with yy; ss
          end
          end.
          rewrite <-x. ss.
      }
      assert (sh_EQ2 : x0 = sh).
      { unfold colimit_comb_pre in Heqc1.
        des_ifs. bj2 Heqc1. depdes Heqc1.
        destruct (Strongly_Connected x i).
        - rewrite <-(e1 _ H0). eapply e. reflexivity.
        - rewrite <-(e _ H0). symmetry. eapply e1. reflexivity. }
      subst. econs. i.
      unfold colimit_comb_pre in Heqc1. fold @cttType in Heqc1.
      des_ifs. bj2 Heqc1. depdes Heqc1.
      eapply (H _ _ _ _ _ _ (fun _ _ => Strongly_Connected _ _)).
      destruct (Strongly_Connected x i').
      * exists (exist _ i' H0).
        i. destruct i''. ss.
        hexploit EX. { apply LE. } i.
        rewrite_eq_upto in H1. rj2 H1. rewrite <- Heqc0 in H1.
        depdes H1. eapply (eq_ind _ _ (H1 i0 p)).
        match goal with |- _ = ?ff _ ?pp => jm2eq;
          unshelve eapply (jmeq_equal_f _ _ _ _ _ (f2 i0) (ff i0) _ _ p pp)
        end.
        --rewrite <-x. ss.
        --i. ss.
        --rewrite <-x. ss.
        --rectjm.
      * unshelve eexists (exist _ x _). {simpl. reflexivity. }
        i. destruct i''. ss.
        hexploit EX. { etransitivity. apply H0. apply LE. } i.
        rj2 H1. rewrite <- Heqc0 in H1.
        depdes H1. eapply (eq_ind _ _ (H1 i0 p)).
        match goal with |- _ = ?ff _ ?pp => jm2eq;
          unshelve eapply (jmeq_equal_f _ _ _ _ _ (f2 i0) (ff i0) _ _ p pp)
        end.
        --rewrite <-x. ss.
        --i. ss.
        --rewrite <-x. ss.
        --rectjm.
    + exfalso. apply n. des. exists i'. exists x. i.
      specialize (EX _ LE).
      rj2 EX. rewrite <- Heqc0 in EX.
      depdes EX. unfold ar_shape.
      match goal with |- ?xx = _ =>
        replace xx with (projT1 (existT (fun s => forall i, degree s i -> <[ Ch i ]>) x0 f2))
      end.
      * ss.
      * rewrite x. ss.
Qed.

Inductive SAcc {C : CTT} (R : Rel2 (level C) (level C)) : level C -> Prop :=
  | _sacc_acc (x : (level C)) (CHLD : forall x' (R_x : R x' x), SAcc R x') : SAcc R x
  | _sacc_cmp (x x' : (level C)) (CMP : @lord C x x') (LRG : SAcc R x') : SAcc R x
  | _sacc_base x (CMP : lord x level_bot) : SAcc R x
  | _sacc_collective (Pr : level C -> Prop) (CHLD : forall x' (Pr_x : Pr x'), SAcc R x')
      x (BD : forall bd (BDD : forall x' (Pr_x : Pr x'), level_to_hlevel x' <hp= bd), level_to_hlevel x <hl= bd) : SAcc R x
.

Lemma SAcc_antitone {C : CTT} (R1 R2 : Rel2 (level C) (level C))
  (LE : R2 =R> R1) :
  SAcc R1 =R1> SAcc R2.
Proof.
  ii. induction R1a.
  - apply _sacc_acc; auto.
  - eapply _sacc_cmp; eauto.
  - apply _sacc_base; auto.
  - eapply _sacc_collective; eauto.
Qed.

Lemma Acc_then_SAcc {C : CTT} (R : Rel2 (level C) (level C)) :
  Acc R =R1> SAcc R.
Proof.
  ii. induction R1a. econs. eauto.
Qed.

(* Lemma EAcc_then_SAcc {C : CTT} (R : Rel2 (level C) (level C)) :
  EAcc R (@lord C) =R1> SAcc R.
Proof.
  ii. induction R1a.
  - econs. eauto.
  - eapply _sacc_cmp; eauto.
Qed. *)

Definition SAccF {C : CTT}
  (R : Rel2 (level C) (level C)) (self : level C -> Prop) (a : (level C)) : Prop :=
  (forall a' (R_a : R a' a), self a') \/
  (exists a', self a' /\ lord a a') \/
  (a <l= level_bot) \/
  (exists (Pr : level C -> Prop), (forall a' (Pr_a : Pr a'), self a') /\ (forall bd (BDD : forall a' (Pr_a : Pr a'), level_to_hlevel a' <hp= bd), level_to_hlevel a <hl= bd))
  .

Definition SAccF_monotone {C : CTT}
  (R : Rel2 (level C) (level C)) :
  monotoneF1 (SAccF R).
Proof.
  ii. unfold SAccF in *.
  do 3 try (destruct R1a as [R1a|R1a]; [left|right]); des; eauto.
Qed.

Definition SAcc_iff_tfcprop {C : CTT}
  (R : Rel2 (level C) (level C)) :
  forall a, SAcc R a <-> tfc_prop (SAccF R) a.
Proof.
  split; i.
  - induction H.
    + apply tfc_prop_fixpoint; [apply SAccF_monotone|].
      unfold SAccF at 1.
      left. auto.
    + apply tfc_prop_fixpoint; [apply SAccF_monotone|].
      unfold SAccF at 1.
      right. left. exists x'. auto.
    + apply tfc_prop_fixpoint; [apply SAccF_monotone|].
      unfold SAccF at 1.
      do 2 right. left. auto.
    + apply tfc_prop_fixpoint; [apply SAccF_monotone|].
      unfold SAccF at 1.
      do 3 right. eauto.
  - eapply (tfc_prop_companion (SAccF R) (SAccF_monotone _)).
    + unfold SAccF. ii. des.
      * eapply _sacc_acc. auto.
      * eapply _sacc_cmp; eauto.
      * apply _sacc_base. auto.
      * eapply _sacc_collective; eauto.
    + i. auto.
Qed.

Definition srwf {C : CTT} (* change name? *)
  (R : Rel2 (level C) (level C)) :
  Rel2 { n : (level C) | SAcc R n } { n : (level C) | SAcc R n } :=
  fun x y => indprop_rank_lt (SAccF R) (proj1_sig x) (proj1_sig y).

Lemma srwf_wf {C : CTT}
  (R : Rel2 (level C) (level C)) :
  well_founded (srwf R).
Proof.
  ii. destruct a.
  assert (TP : tfc_prop (SAccF R) x). {
    apply SAcc_iff_tfcprop. auto. }
  apply indprop_rank_lt_wf in TP; [|apply SAccF_monotone].
  depgen s. induction TP.
  i. econs. i. unfold srwf in H1. ss.
  destruct y. ss. eauto.
Qed.

Definition srwf_le {C : CTT}
  (R : Rel2 (level C) (level C)) :
  Rel2 { n : (level C) | SAcc R n } { n : (level C) | SAcc R n } :=
  fun x y => ~srwf R y x.

#[export] Program Instance srwf_le_Reflexive {C : CTT}
  (R : Rel2 (level C) (level C)) :
  Reflexive (srwf_le R).
Next Obligation.
  ii. unfold srwf in H0. ss.
  unfold indprop_rank_lt in H0. des. clarify.
Qed.
#[export] Program Instance srwf_le_Transitive {C : CTT}
  (R : Rel2 (level C) (level C)) :
  Transitive (srwf_le R).
Next Obligation.
  unfold srwf_le in *. ii. unfold srwf in *. ss.
  unfold indprop_rank_lt in *. des.
  apply H0. exists Pr. splits; ss. ii. apply H. exists Pr. ss.
Qed.
#[export] Program Instance srwf_le_PreOrder {C : CTT} (* not a poset *)
  (R : Rel2 (level C) (level C)) :
  PreOrder (srwf_le R).

#[export] Program Instance srwf_Transitive {C : CTT}
  (R : Rel2 (level C) (level C)) :
  Transitive (srwf R).
Next Obligation.
  unfold srwf in *. ss.
  unfold indprop_rank_lt in *. des.
  exists Pr0. splits; ss. ii.
  destruct (rel1_imply_strongly_connected (SAccF R) (SAccF_monotone R) _ _ H0 H); eauto.
Qed.

Lemma erank_lt_le_trans {C : CTT}
  (R : Rel2 (level C) (level C)) :
  forall n m p, srwf R n m -> srwf_le R m p -> srwf R n p.
Proof.
  ii. unfold srwf_le, srwf in *. destruct n, m, p. ss.
  eapply indprop_rank_lt_le; eauto; try apply SAccF_monotone;
  apply SAcc_iff_tfcprop; auto.
Qed.

Lemma erank_le_lt_trans {C : CTT}
  (R : Rel2 (level C) (level C)) :
  forall n m p, srwf_le R n m -> srwf R m p -> srwf R n p.
Proof.
  ii. unfold srwf_le, srwf in *. destruct n, m, p. ss.
  eapply indprop_rank_le_lt; eauto; try apply SAccF_monotone;
  apply SAcc_iff_tfcprop; auto.
Qed.


Definition srwf_PreOrder_help {C : CTT}
  (R : Rel2 (level C) (level C))
  (z : {n : (level C) | SAcc R n}) :
  PreOrder
  (fun x y : {y : {n : (level C) | SAcc R n} | srwf R y z} =>
    srwf_le R (proj1_sig x) (proj1_sig y)).
Proof.
  econs.
  - ii. destruct x. ss. assert (srwf_le R x x). { reflexivity. }
    unfold srwf_le in *. ss.
  - ii. destruct x, y, z0. ss. assert (srwf_le R x x1). { etransitivity; eauto. }
    unfold srwf_le in *. ss.
Defined.

Lemma srwf_le_str_connected {C : CTT}
  (R : Rel2 (level C) (level C)) :
  forall x y, srwf_le R x y \/ srwf_le R y x.
Proof.
  i. destruct x, y.
  unfold srwf_le, srwf. ss.
  apply (indprop_rank_le_strongly_connected _ (SAccF_monotone _));
  apply SAcc_iff_tfcprop; auto.
Qed.

Definition srwf_str_connected_help {C : CTT}
  (R : Rel2 (level C) (level C))
  (z : {n : (level C) | SAcc R n}) :
  forall (x y : { y : {n : (level C) | SAcc R n} | srwf R y z }), srwf_le R (proj1_sig x) (proj1_sig y) \/ srwf_le R (proj1_sig y) (proj1_sig x).
Proof.
  i. destruct x, y. ss. apply srwf_le_str_connected.
Defined.

Lemma srwf_then_srwf_le {C : CTT}
  (R : Rel2 (level C) (level C)) :
  forall a b (CRWF : srwf R a b), srwf_le R a b.
Proof.
  i. destruct a, b. unfold srwf_le. ii.
  unfold srwf in *. ss.
  eapply (indprop_rank_lt_then_le (SAccF R) (SAccF_monotone _)); eauto;
  apply SAcc_iff_tfcprop; auto.
Qed.

Lemma srwf_from_initial_segment {C : CTT}
  (R : Rel2 (level C) (level C)) :
  forall (a : (level C)) (GD : SAcc R a),
  SAccF R (indprop_rank_lt_initial_segment (SAccF R) a) a.
Proof.
  i. apply indprop_rank_lt_from_initial_segment.
  - apply SAccF_monotone.
  - apply SAcc_iff_tfcprop; auto.
Qed.

Definition well_founded_s {C : CTT}
  (R : Rel2 (level C) (level C)) : Prop :=
  forall a, SAcc R a.

(* srwf_series *)

Definition srwf_series {C : CTT}
  (f : cFun C C) (c_default : <[ C ]>)
  (R : Rel2 ((level C)) ((level C))) :
  { n : (level C) | SAcc R n } -> <[ C ]> :=
  Fix (srwf_wf R) _
    (fun (x : { n : (level C) | SAcc R n }) X =>
      f (@cttcolimit C (constructive_indefinite_description) (excluded_middle_informative)
        { y : { n : (level C) | SAcc R n } | srwf R y x }
        (fun x y => srwf_le R (proj1_sig x) (proj1_sig y))
        (srwf_PreOrder_help R x)
        c_default
        (fun yR => X (proj1_sig yR) (proj2_sig yR)))
    ).

Lemma srwf_series_unfold {C : CTT}
  (f : cFun C C) (c_default : <[ C ]>)
  (R : Rel2 ((level C)) ((level C))) :
  forall (n : { n : (level C) | SAcc R n }),
  @srwf_series C f c_default R n =
  (fun (x : { n : (level C) | SAcc R n }) X =>
    f (@cttcolimit C (constructive_indefinite_description) (excluded_middle_informative)
      { y : { n : (level C) | SAcc R n } | srwf R y x }
      (fun x y => srwf_le R (proj1_sig x) (proj1_sig y))
      (srwf_PreOrder_help R x)
      c_default
      (fun yR => X (proj1_sig yR) (proj2_sig yR)))
  ) _ (fun (m : { n : (level C) | SAcc R n }) (p : srwf R m n) => @srwf_series C f c_default R m).
Proof.
  apply Fix_eq. i. replace f0 with g; ss.
  extensionality y. extensionality p. eauto.
Qed.

Lemma srwf_series_sound_pre {C : CTT}
  (f : cFun C C) (c_default : <[ C ]>)
  (R : Rel2 ((level C)) ((level C)))
  (PROD: productive R f) :
  forall (n1 n2 : { n : (level C) | SAcc R n }) (R_rel : srwf_le R n1 n2),
  eq_upto (proj1_sig n1)
    (srwf_series f c_default R n1)
    (srwf_series f c_default R n2).
Proof.
  apply (well_founded_ind (srwf_wf R)
    (fun n1 => forall n2 (R_rel : srwf_le R n1 n2),
      eq_upto (proj1_sig n1)
      (srwf_series f c_default R n1)
      (srwf_series f c_default R n2)
    )
  ).
  i. destruct x, n2. ss.
  pose proof (srwf_from_initial_segment R _ s) as INSG.
  unfold SAccF at 1 in INSG.
  destruct INSG as [LTs| [ [a' [Lts1 Lts2] ] | [Lts | Lts] ] ].
  - do 2 rewrite srwf_series_unfold.
    unfold indprop_rank_lt_initial_segment in LTs.
    apply PROD. intros m Rel.
    apply (cttcolimit_sound (constructive_indefinite_description) (excluded_middle_informative) _ _ _ (srwf_str_connected_help _ _)).
    pose proof (LTs _ Rel) as LTs'.
    assert (SAcc R m) as MEAcc. {
      apply SAcc_iff_tfcprop. unfold indprop_rank_lt in LTs'. des.
      unfold tfc_prop. eauto. }
    unshelve eexists (exist _ (exist _ m MEAcc) _). {
      eapply erank_lt_le_trans; eauto. ss. }
    i. ss. destruct i''. ss. destruct x1.
    etransitivity;
    [|unshelve eapply (H (exist _ m MEAcc)); eauto].
    symmetry.
    apply (cttcolimit_sound (constructive_indefinite_description) (excluded_middle_informative) _ _ _ (srwf_str_connected_help _ _)).
    unshelve eexists (exist _ (exist _ m MEAcc) _). {apply LTs'. }
    i. destruct i''. ss. destruct x2.
    eapply (H (exist _ m MEAcc)); eauto.
  - unfold indprop_rank_lt_initial_segment in Lts1.
    eapply eq_upto_mon; eauto.
    assert (SAcc R a') as SACC_Ra'. {
      apply SAcc_iff_tfcprop. unfold indprop_rank_lt in Lts1. des.
      unfold tfc_prop. eauto. }
    etransitivity.
    + symmetry. apply (H (exist (fun n1 : level C => SAcc R n1) a' SACC_Ra')); eauto.
      apply srwf_then_srwf_le. ss.
    + apply (H (exist (fun n1 : level C => SAcc R n1) a' SACC_Ra')); eauto.
      etransitivity; eauto. apply srwf_then_srwf_le. ss.
  - eapply eq_upto_mon; eauto. apply eq_upto_level_bot.
  - des. apply eq_upto_heq_upto.
    destruct (level_join_prop dependent_unique_choice classic (fun hl => exists l, Pr l /\ level_to_hlevel l = hl)) as [jn [JN0 [JN1 JN2] ] ].
    eapply heq_upto_mon; [eauto | apply -> JN2].
    i. des. subst. apply eq_upto_heq_upto.
    specialize (Lts _ Pr_n'). unfold indprop_rank_lt_initial_segment in Lts.
    assert (SAcc R l) as SACC_Rl. {
      apply SAcc_iff_tfcprop. unfold indprop_rank_lt in Lts. des.
      unfold tfc_prop. eauto. }
    etransitivity.
    + symmetry. apply (H (exist _ l SACC_Rl)); eauto.
      apply srwf_then_srwf_le. eauto.
    + apply (H (exist _ l SACC_Rl)); eauto. etransitivity; eauto.
      apply srwf_then_srwf_le. eauto.
Qed.

Lemma srwf_series_sound {C : CTT}
  (f : cFun C C) (c_default : <[ C ]>)
  (R : Rel2 ((level C)) ((level C)))
  (PROD: productive R f) :
  forall (n1 n2 : (level C)) (R_rel : indprop_rank_le (SAccF R) n1 n2) (EX1 : SAcc R n1) (EX2 : SAcc R n2),
  eq_upto n1
    (@srwf_series _ f c_default R (exist _ n1 EX1))
    (@srwf_series _ f c_default R (exist _ n2 EX2)).
Proof.
  i. eapply (srwf_series_sound_pre f c_default R PROD (exist _ n1 EX1) (exist _ n2 EX2)). eauto.
Qed.

Definition srwf_series' {C : CTT}
  (f : cFun C C) (c_default : <[ C ]>)
  (R : Rel2 ((level C)) ((level C)))
  (n : (level C)) (EACC : SAcc R n) : <[ C ]> :=
  srwf_series f c_default R (exist _ n EACC).

Lemma srwf_series'_sound {C : CTT}
  (f : cFun C C) (c_default : <[ C ]>)
  (R : Rel2 ((level C)) ((level C)))
  (PROD: productive R f) :
  forall (n1 n2 : (level C)) (R_rel : indprop_rank_le (SAccF R) n1 n2) (EX1 : SAcc R n1) (EX2 : SAcc R n2),
  eq_upto n1
    (@srwf_series' _ f c_default R n1 EX1)
    (@srwf_series' _ f c_default R n2 EX2).
Proof.
  unfold srwf_series'. i. apply srwf_series_sound; ss.
Qed.

Lemma srwf_series_sound' {C : CTT}
  (f : cFun C C) (c_default : <[ C ]>)
  (R : Rel2 ((level C)) ((level C)))
  (PROD: productive R f) :
  forall (n n1 n2 : (level C)) (R_rel1 : indprop_rank_le (SAccF R) n n1) (R_rel2 : indprop_rank_le (SAccF R) n n2) (EX : SAcc R n) (EX1 : SAcc R n1) (EX2 : SAcc R n2),
  eq_upto n
    (@srwf_series _ f c_default R (exist _ n1 EX1))
    (@srwf_series _ f c_default R (exist _ n2 EX2)).
Proof.
  i. etransitivity; [symmetry |].
  instantiate (1 := @srwf_series _ f c_default R (exist _ n EX)).
  all: apply srwf_series_sound; ss.
Qed.

Definition srwf_series_limit {C : CTT}
  (f : cFun C C) (c_default : <[ C ]>)
  (R : Rel2 ((level C)) ((level C))) :
  <[ C ]> :=
  @cttcolimit C (constructive_indefinite_description) (excluded_middle_informative)
    { n : (level C) | SAcc R n }
    (srwf_le R)
    (@srwf_le_PreOrder _ _)
    c_default
    (fun y => @srwf_series _ f c_default R y).

Lemma srwf_series_limit_sound {C : CTT}
  (f : cFun C C) (c_default : <[ C ]>)
  (R : Rel2 ((level C)) ((level C)))
  (PROD: productive R f) :
  forall (n : (level C)) (EX : SAcc R n),
  eq_upto n
    (@srwf_series _ f c_default R (exist _ n EX))
    (@srwf_series_limit _ f c_default R).
Proof.
  i. unfold srwf_series_limit.
  apply (cttcolimit_sound (constructive_indefinite_description) (excluded_middle_informative) _ _ _ (srwf_le_str_connected _)).
  exists (exist _ n EX).
  i. destruct i''.
  apply srwf_series_sound; ss.
Qed.

Lemma srwf_series_limit_sound_morestep {C : CTT}
  (f : cFun C C) (c_default : <[ C ]>)
  (R : Rel2 ((level C)) ((level C)))
  (PROD: productive R f) :
  forall (n : (level C)) (EX : SAcc R n),
  eq_upto n
    (srwf_series f c_default R (exist _ n EX))
    (f (srwf_series_limit f c_default R)).
Proof.
  enough (
    forall (n1 : { n : (level C) | SAcc R n }),
    eq_upto (proj1_sig n1)
    (srwf_series f c_default R n1)
    (f (srwf_series_limit f c_default R))
  ).
  { i. apply (H (exist _ n EX)). }
  apply (well_founded_ind (srwf_wf R)
    (fun n1 =>
      eq_upto (proj1_sig n1)
      (srwf_series f c_default R n1)
      (f (srwf_series_limit f c_default R))
    )
  ).
  i. destruct x. ss.
  pose proof (srwf_from_initial_segment R _ s) as INSG.
  unfold SAccF at 1 in INSG.
  destruct INSG as [Lts| [ [a' [Lts1 Lts2] ] | [Lts | Lts] ] ].
  - rewrite srwf_series_unfold. apply PROD. intros m Rel.
    assert (SAcc R m) as EXm. {
      specialize (Lts _ Rel). unfold indprop_rank_lt_initial_segment in Lts.
      apply SAcc_iff_tfcprop. unfold indprop_rank_lt in Lts. des. unfold tfc_prop. eauto. }
    apply (cttcolimit_sound _ _ _ _ _ (srwf_le_str_connected _)).
    exists (exist _ m EXm). i. destruct i''. ss. symmetry.
    apply (cttcolimit_sound _ _ _ _ _ (srwf_str_connected_help _ _)).
    exists (exist _ (exist _ m EXm) (Lts _ Rel)).
    i. ss. destruct i''. ss. destruct x1. ss.
    eapply srwf_series_sound'; eauto.
  - unfold indprop_rank_lt_initial_segment in Lts1.
    eapply eq_upto_mon; eauto.
    assert (SAcc R a') as H0. {
      apply SAcc_iff_tfcprop. unfold indprop_rank_lt in Lts1. des. unfold tfc_prop. eauto. }
    etransitivity.
    + symmetry. apply (srwf_series_sound f c_default R PROD a' x).
      apply indprop_rank_lt_then_le; auto; try apply SAccF_monotone;
      apply SAcc_iff_tfcprop; auto.
    + apply (H (exist (fun n1 : level C => SAcc R n1) a' H0)). eauto.
  - eapply eq_upto_mon; eauto. apply eq_upto_level_bot.
  - des. apply eq_upto_heq_upto.
    destruct (level_join_prop dependent_unique_choice classic (fun hl => exists l, Pr l /\ level_to_hlevel l = hl)) as [jn [JN0 [JN1 JN2] ] ].
    eapply heq_upto_mon; [eauto |apply -> JN2].
    i. des. subst. apply eq_upto_heq_upto.
    specialize (Lts _ Pr_n'). unfold indprop_rank_lt_initial_segment in Lts.
    assert (SAcc R l) as SACC_Rl. {
      apply SAcc_iff_tfcprop. unfold indprop_rank_lt in Lts. des. unfold tfc_prop. eauto. }
    etransitivity.
    + symmetry. apply (srwf_series_sound_pre f c_default R PROD (exist _ l SACC_Rl)).
      apply srwf_then_srwf_le. eauto.
    + apply (H (exist _ l SACC_Rl)). eauto.
Qed.

Lemma srwf_series'_limit_sound {C : CTT}
  (f : cFun C C) (c_default : <[ C ]>)
  (R : Rel2 ((level C)) ((level C)))
  (PROD: productive R f) :
  forall (n : (level C)) (EX : SAcc R n),
  eq_upto n
    (@srwf_series' _ f c_default R n EX)
    (@srwf_series_limit _ f c_default R).
Proof.
  i. unfold srwf_series'. apply srwf_series_limit_sound; ss.
Qed.

Module Type CocoSrwfFixpointType.
  Parameter cfixpoint_srwf : forall {C : CTT}
    (f : cFun C C)
    (R : Rel2 (level C) (level C))
    (c_default : <[ C ]>), <[ C ]>.
  Parameter srwf_fixpoint_sound_pre : forall {C : CTT}
    (f : cFun C C)
    R
    (PROD: productive R f)
    (c_default : <[ C ]>)
    n
    (ACC : SAcc R n),
    eq_upto n (f (cfixpoint_srwf f R c_default)) (cfixpoint_srwf f R c_default).
  Parameter srwf_fixpoint_sound : forall {C : CTT}
    (f : cFun C C)
    R
    `{WF: well_founded_s R}
    (PROD: productive R f)
    (c_default : <[ C ]>),
    f (cfixpoint_srwf f R c_default) = cfixpoint_srwf f R c_default.
  Parameter srwf_fixpoint_unique : forall {C : CTT}
    (f : cFun C C)
    R
    `{WF: well_founded_s R}
    (PROD: productive R f)
    (c_default : <[ C ]>),
    forall x (EQ : f x = x), x = cfixpoint_srwf f R c_default.
  Parameter srwf_fixpoint_sound_partial_fun :forall {A : Type} {C : A -> CTT}
    (F : cFun (A [|->>] C) (A [|->>] C))
    R
    (PROD: productive R F)
    (f_default : <[ A [|->>] C ]>)
    (x : A)
    (ACC : forall n, SAcc R (level_if (fun x' => x = x') (fun _ => level_each n))),
    F (cfixpoint_srwf F R f_default) x = cfixpoint_srwf F R f_default x.
End CocoSrwfFixpointType.

Module CocoSrwfFixpoint : CocoSrwfFixpointType.

Definition cfixpoint_srwf {C : CTT}
  (f : cFun C C)
  R
  (c_default : <[ C ]>) : <[ C ]> :=
  @srwf_series_limit _ f c_default R.

Theorem srwf_fixpoint_sound_pre {C : CTT}
  (f : cFun C C)
  R
  (PROD: productive R f)
  (c_default : <[ C ]>)
  n
  (ACC : SAcc R n) :
  eq_upto n (f (cfixpoint_srwf f R c_default)) (cfixpoint_srwf f R c_default).
Proof.
  unfold cfixpoint_srwf.
  unshelve etransitivity.
  { apply (@srwf_series _ f c_default R).
    unshelve econs. apply n. apply ACC. }
  - symmetry. apply srwf_series_limit_sound_morestep; auto.
  - apply srwf_series_limit_sound; auto.
Qed.

Theorem srwf_fixpoint_sound_partial_fun {A : Type} {C : A -> CTT}
  (F : cFun (A [|->>] C) (A [|->>] C))
  R
  (PROD: productive R F)
  (f_default : <[ A [|->>] C ]>)
  (x : A)
  (ACC : forall n, SAcc R (level_if (fun x' => x = x') (fun _ => level_each n))) :
  F (cfixpoint_srwf F R f_default) x = cfixpoint_srwf F R f_default x.
Proof.
  i. eapply NonDgnFunCTT_dimeq. i.
  eapply srwf_fixpoint_sound_pre; auto.
Qed.

Theorem srwf_fixpoint_sound {C : CTT}
  (f : cFun C C)
  R
  `{WF: well_founded_s R}
  (PROD: productive R f)
  (c_default : <[ C ]>) :
  f (cfixpoint_srwf f R c_default) = cfixpoint_srwf f R c_default.
Proof.
  apply full_eq_upto_unif. ii.
  apply (srwf_fixpoint_sound_pre f R PROD c_default (level_each n)). ss.
Qed.

Theorem srwf_fixpoint_unique_pre {C : CTT}
  (f : cFun C C)
  R
  (PROD: productive R f)
  fx1 fx2
  (EQ1 : forall n (ACC : SAcc R n), eq_upto n (f fx1) fx1)
  (EQ2 : forall n (ACC : SAcc R n), eq_upto n (f fx2) fx2)
  n
  (ACC : SAcc R n) :
  eq_upto n fx1 fx2.
Proof.
  induction ACC.
  - etransitivity; [symmetry; eapply EQ1|etransitivity; [|apply EQ2] ];
    try (apply _sacc_acc; auto).
    apply PROD. auto.
  - eapply eq_upto_mon; eauto.
  - eapply eq_upto_mon; eauto. apply eq_upto_level_bot.
  - apply eq_upto_heq_upto.
    destruct (level_join_prop dependent_unique_choice classic (fun hl => exists l, Pr l /\ level_to_hlevel l = hl)) as [jn [JN0 [JN1 JN2] ] ].
    eapply heq_upto_mon; [eauto |apply -> JN2].
    i. ss. des. subst. apply eq_upto_heq_upto. eauto.
Qed.

Theorem srwf_fixpoint_unique_partial {C : CTT}
  (f : cFun C C)
  R
  (PROD: productive R f)
  (c_default : <[ C ]>) :
  forall x (EQ : forall n (ACC : SAcc R n), eq_upto n (f x) x),
  forall n (ACC : SAcc R n),
  eq_upto n x (cfixpoint_srwf f R c_default).
Proof.
  i. eapply srwf_fixpoint_unique_pre; eauto.
  i. apply srwf_fixpoint_sound_pre; auto.
Qed.

Theorem srwf_fixpoint_unique {C : CTT}
  (f : cFun C C)
  R
  `{WF: well_founded_s R}
  (PROD: productive R f)
  (c_default : <[ C ]>) :
  forall x (EQ : f x = x), x = cfixpoint_srwf f R c_default.
Proof.
  i. apply full_eq_upto. i.
  pose proof (WF l) as WFl. depgen l.
  enough (forall lS : { l : level C | SAcc R l }, eq_upto (proj1_sig lS) x (cfixpoint_srwf f R c_default)).
  { i. specialize (H (exist _ l WFl)). ss. }
  apply (well_founded_ind (srwf_wf R)
    (fun lS => eq_upto (proj1_sig lS) x (cfixpoint_srwf f R c_default))
  ).
  i. destruct x0. ss.
  pose proof (srwf_from_initial_segment R _ s) as INSG.
  unfold SAccF at 1 in INSG.
  destruct INSG as [Lts| [ [a' [Lts1 Lts2] ] | [Lts | Lts] ] ].
  - rewrite <- EQ. rewrite <- srwf_fixpoint_sound; eauto.
    apply PROD. intros m Rel. specialize (Lts _ Rel). unfold indprop_rank_lt_initial_segment in Lts.
    assert (SAcc R m). {
      apply SAcc_iff_tfcprop. unfold indprop_rank_lt in Lts. des. unfold tfc_prop. eauto. }
    apply (H (exist _ m H0)). eauto.
  - unfold indprop_rank_lt_initial_segment in Lts1. eapply eq_upto_mon; eauto.
    assert (SAcc R a'). {
      apply SAcc_iff_tfcprop. unfold indprop_rank_lt in Lts1. des. unfold tfc_prop. eauto. }
      apply (H (exist _ a' H0)). eauto.
  - eapply eq_upto_mon; eauto. apply eq_upto_level_bot.
  - apply eq_upto_heq_upto. des.
    destruct (level_join_prop dependent_unique_choice classic (fun hl => exists l, Pr l /\ level_to_hlevel l = hl)) as [jn [JN0 [JN1 JN2] ] ].
    eapply heq_upto_mon; [eauto |apply -> JN2].
    i. des. subst. apply eq_upto_heq_upto.
    specialize (Lts _ Pr_n'). unfold indprop_rank_lt_initial_segment in Lts.
    unshelve eapply (H (exist _ l _) Lts).
    apply SAcc_iff_tfcprop. unfold indprop_rank_lt in Lts. des. unfold tfc_prop. eauto.
Qed.

End CocoSrwfFixpoint.

Export CocoSrwfFixpoint.

(* level_cut and level_only_in *)
Definition level_cut {A : Type} {C : A -> CTT}
  (Pr : A -> Prop) (n : level (A [|->>] C)) : level (A [|->>] C) :=
  match n with
  | None => None
  | Some f => level_if Pr f
  end.
Lemma level_cut_smaller {A : Type} {C : A -> CTT}
  (Pr : A -> Prop) (n : level (A [|->>] C)) :
  level_cut Pr n <l= n.
Proof.
  unfold level_cut, level_if. des_ifs.
  rewrite_lord. ss. i. des_ifs; [reflexivity | apply level_bot_min].
Qed.
Lemma level_cut_idempotent {A : Type} {C : A -> CTT}
  (Pr : A -> Prop) (n : level (A [|->>] C)) :
  level_cut Pr (level_cut Pr n) = level_cut Pr n.
Proof.
  unfold level_cut, level_if. des_ifs. f_equal. extensionality a. des_ifs.
Qed.
Definition level_only_in {A : Type} {C : A -> CTT}
  (Pr : A -> Prop) (n : level (A [|->>] C)) : Prop :=
  n = None \/ exists f, n = Some f /\ forall x (Pr_x : ~Pr x), f x <l= level_bot.
Lemma level_only_in_then_lord_cut {A : Type} {C : A -> CTT}
  (Pr : A -> Prop)
  (n : level (A [|->>] C))
  (ONLYIN : level_only_in Pr n) :
  n <l= level_cut Pr n.
Proof.
  unfold level_cut. rewrite_lord. ss. unfold level_if. des_ifs; i. des_ifs; try reflexivity.
  unfold level_only_in in ONLYIN. des; ss. inv ONLYIN. auto.
Qed.
Lemma cut_then_level_only_in {A : Type} {C : A -> CTT}
  (Pr : A -> Prop)
  (n : level (A [|->>] C)) :
  level_only_in Pr (level_cut Pr n).
Proof.
  unfold level_only_in, level_cut, level_if. des_ifs; eauto.
  right. eexists. split; [reflexivity|]. i. ss. des_ifs. reflexivity.
Qed.
Lemma level_only_in_monotone {A : Type} {C : A -> CTT}
  (Pr : A -> Prop) (n n' : level (A [|->>] C))
  (LORD : n <l= n')
  (ONLYIN : level_only_in Pr n') : level_only_in Pr n.
Proof.
  unfold level_only_in in *. des; subst; destruct n; eauto; right.
  - eexists. split; [reflexivity|]. i. rewrite_lord in LORD. ss.
  - eexists. split; [reflexivity|]. i. rewrite_lord in LORD. ss.
    etransitivity; eauto.
Qed.

(* grind productivity *)
Definition pgrind {A : Type} {C : A -> CTT}
  (Pr : A -> Prop)
  (R : Rel2 (level (A [|->>] C)) (level (A [|->>] C))) : Rel2 (level (A [|->>] C)) (level (A [|->>] C)) :=
  fun x y => level_only_in Pr y /\ (exists x', x = level_cut Pr x' /\ R x' y) \/ ~level_only_in Pr y /\ R x y.
(* ground productivity is still valid *)
Lemma cut_productivity_sound {A : Type} {C : A -> CTT}
  (F : cFun (A [|->>] C) (A [|->>] C))
  R
  n
  (PROD: productive_at R n F)
  (Pr : A -> Prop)
  (Pr_n : level_only_in Pr n)
  (ONLY_Pr : forall (f1 f2 : <[ A [|->>] C ]>) (EQ_at_Pr : forall x (Pr_x : Pr x), f1 x = f2 x), forall x (Pr_x : Pr x), F f1 x = F f2 x) :
  productive_at (fun x y => exists x', x = level_cut Pr x' /\ R x' y) n F.
Proof.
  unfold productive_at in *. intros f1 f2. i.
  pose ((fun x => match (strong_em (Pr x)) with | left _ => f2 x | right _ => f1 x end) : <[ A [|->>] C ]>) as f2'.
  etransitivity. instantiate (1 := F f2').
  - apply PROD. i. unfold f2'.
    rewrite_eq_upto. ss. des_ifs.
    i. des_ifs; try reflexivity.
    specialize (PROD f1 f2).
    hexploit EQ. { exists (Some l). split; try reflexivity. auto. }
    intro EQ'. rewrite_eq_upto in EQ'. ss. specialize (EQ' a). des_ifs.
  - specialize (ONLY_Pr f2' f2).
    unfold level_only_in in Pr_n. des; subst; ss. rewrite_eq_upto. ss. i. specialize (Pr_n0 a).
    destruct (strong_em (Pr a)).
    + rewrite ONLY_Pr; try reflexivity; auto. unfold f2'; i; des_ifs.
    + eapply eq_upto_mon; eauto. apply eq_upto_level_bot.
Qed.
Lemma cut_productivity_sound2 {A : Type} {C : A -> CTT}
  (F : cFun (A [|->>] C) (A [|->>] C))
  R
  (PROD: productive R F)
  (Pr : A -> Prop)
  (ONLY_Pr : forall (f1 f2 : <[ A [|->>] C ]>) (EQ_at_Pr : forall x (Pr_x : Pr x), f1 x = f2 x), forall x (Pr_x : Pr x), F f1 x = F f2 x) :
  productive (pgrind Pr R) F.
Proof.
  unfold productive. i. destruct (strong_em (level_only_in Pr n)).
  - ii. apply (cut_productivity_sound F R n (PROD n) Pr l ONLY_Pr).
    i. des. subst. apply EQ. left. eauto.
  - ii. apply PROD. i. apply EQ. right. auto.
Qed.
(* Acc with ground productivity *)
Lemma cut_productivity_sacc {A : Type} {C : A -> CTT}
  (R : Rel2 (level (A [|->>] C)) (level (A [|->>] C)))
  (Pr : A -> Prop)
  n
  (SACC : SAcc R n) :
  SAcc (pgrind Pr R) n.
Proof.
  induction SACC.
  - apply _sacc_acc. i. unfold pgrind in R_x. des; subst; eauto.
    specialize (H _ R_x1). eapply _sacc_cmp; eauto. apply level_cut_smaller.
  - eapply _sacc_cmp; eauto.
  - apply _sacc_base; auto.
  - eapply _sacc_collective; eauto.
Qed.
Lemma cut_productivity_acc {A : Type} {C : A -> CTT}
  (R : Rel2 (level (A [|->>] C)) (level (A [|->>] C)))
  (Pr : A -> Prop)
  (R_PROP : forall x (ONLYIN_x : level_only_in Pr x) x', R x' x -> R (level_cut Pr x') x)
  n
  (ACC : Acc R n)
  (ONLYIN : level_only_in Pr n) :
  Acc (pgrind Pr R) n.
Proof.
  depgen ONLYIN. induction ACC.
  i. econs. i. unfold pgrind in H1. des; subst; ss.
  apply H0; auto.
  apply cut_then_level_only_in.
Qed.

(* SAccF1 and SAccF2 *)
Definition SAccF1 {C : CTT}
  (R : Rel2 (level C) (level C)) (self : level C -> Prop) (a : (level C)) : Prop :=
  (forall a' (R_a : R a' a), self a')
  .
Definition SAccF2 {C : CTT}
  (R : Rel2 (level C) (level C)) (self : level C -> Prop) (a : (level C)) : Prop :=
  (exists (Pr : level C -> Prop), (forall a' (Pr_a : Pr a'), self a') /\ (forall bd (BDD : forall a' (Pr_a : Pr a'), level_to_hlevel a' <hp= bd), level_to_hlevel a <hl= bd))
  .
(* basic properties of SAccF1 and SAccF2 *)
Lemma SAccF1_monotone {C : CTT}
  (R : Rel2 (level C) (level C)) :
  monotoneF1 (SAccF1 R).
Proof.
  ii. unfold SAccF1 in *. auto.
Qed.
Lemma SAccF1id_monotone {C : CTT}
  (R : Rel2 (level C) (level C)) :
  monotoneF1 (SAccF1 R \+/ id).
Proof.
  ii. unfold rel1'_or, rel1_or in *. des; [left|right].
  - eapply SAccF1_monotone; eauto.
  - apply IMP; auto.
Qed.
Lemma SAccF2_monotone {C : CTT}
  (R : Rel2 (level C) (level C)) :
  monotoneF1 (SAccF2 R).
Proof.
  ii. unfold SAccF2 in *. des. exists Pr. eauto.
Qed.
Lemma SAccF2_monad {C : CTT}
  (R : Rel2 (level C) (level C)) :
  monadF1 (SAccF2 R).
Proof.
  ii. split; ii.
  - unfold SAccF2.
    exists Pr1. split; auto. i.
    apply hpord_hlord. apply BDD. auto.
  - unfold SAccF2 at 1 in R1a. des.
    unfold SAccF2 in *.
    exists Pr1. split; auto. i.
    assert (forall a' : level C, Pr a' -> level_to_hlevel a' <hl= bd) as GOOD. {
      i. specialize (R1a _ H). des. auto. }
    pose proof (hpord_maximization dependent_unique_choice classic bd) as MN.
    destruct MN as [mn MN]. destruct MN as [MN0 MN1].
    etransitivity; eauto.
Qed.
(* SAccF1 and SAccF2 <-> SAccF *)
Lemma SAccF_or1 {C : CTT}
  (R : Rel2 (level C) (level C)) :
  forall self, (SAccF1 R \+/ SAccF2 R) self =R1> SAccF R self.
Proof.
  unfold rel1'_or, rel1_or, SAccF1, SAccF2, SAccF. ii.
  des; eauto.
  do 3 right. eauto.
Qed.
Lemma SAccF_or2 {C : CTT}
  (R : Rel2 (level C) (level C)) :
  forall self, SAccF R self =R1> (SAccF1 R \+/ SAccF2 R) self.
Proof.
  unfold rel1'_or, rel1_or, SAccF1, SAccF2, SAccF. ii.
  des; eauto.
  - right. exists self. split; auto. i. specialize (BDD _ R1a). eapply hpord_hlord in BDD.
    etransitivity; eauto. apply lord_hlord. auto.
  - right. exists (fun _ => False). split; ss. i. apply lord_hlord in R1a.
    etransitivity; eauto. rewrite <- hlevel_bot_level_bot. apply hlord_Pointed.
Qed.
Lemma SAccF_or1' {C : CTT}
  (R : Rel2 (level C) (level C)) :
  forall self, (SAccF1 R \+/ id \+/ SAccF2 R) self =R1> SAccF R self.
Proof.
  unfold rel1'_or, rel1_or. ii. des; apply SAccF_or1.
  - left. auto.
  - right. monad_return (SAccF2 R) (SAccF2_monad R). auto.
  - right. auto.
Qed.
Lemma SAccF_or2' {C : CTT}
  (R : Rel2 (level C) (level C)) :
  forall self, SAccF R self =R1> (SAccF1 R \+/ id \+/ SAccF2 R) self.
Proof.
  ii. apply SAccF_or2 in R1a. unfold rel1'_or, rel1_or in *. des; eauto.
Qed.

(* direct productivity *)
Definition pdirect {C : CTT} (R : Rel2 (level C) (level C)) : Rel2 (level C) (level C) :=
  indprop_cl_rank_lt' (SAccF1 R \+/ id) (SAccF2 R).

Lemma pdirect_acc {C : CTT}
  (R : Rel2 (level C) (level C)) :
  forall n, SAcc R n <-> Acc (pdirect R) n.
Proof.
  split; i.
  - apply SAcc_iff_tfcprop in H. unfold tfc_prop in H. des.
    pose proof (indprop_cl_indprop (SAccF1 R \+/ id) (SAccF2 R) (SAccF1id_monotone R) (SAccF2_monotone R) (SAccF2_monad R) Pr).
    hexploit H1.
    { eapply tfc_indprop_ext. instantiate (1 := SAccF R).
      { split; i; [apply SAccF_or2'|apply SAccF_or1']; auto. }
      { apply SAccF_monotone. }
      auto. }
    i. des.
    apply indprop_cl_rank_lt'_wf; [apply SAccF1id_monotone|apply SAccF2_monotone|apply SAccF2_monad|].
    apply H2 in H0.
    exists Pr3. split; auto.
    eapply tfc_indprop_cl_ext.
    4 : apply H3.
    { split; i; unfold rel1'_or, rel1_or in *; des; eauto. }
    { ii. unfold rel1'_or, rel1_or in *. des; eauto. do 2 left. depgen a. apply SAccF1_monotone. auto. }
    { apply SAccF2_monotone. }
  - apply SAcc_iff_tfcprop.
    apply indprop_cl_rank_lt'_acc_tfc_prop in H; [|apply SAccF1id_monotone|apply SAccF2_monotone|apply SAccF2_monad].
    unfold tfc_prop_cl in H. des.
    depgen n.
    pose proof (indprop_indprop_cl (SAccF1 R \+/ id) (SAccF2 R) (SAccF1id_monotone R) (SAccF2_monotone R) (SAccF2_monad R) Pr).
    hexploit H0.
    { eapply tfc_indprop_cl_ext.
      4 : apply H.
      { split; i; unfold rel1'_or, rel1_or in *; des; eauto. }
      { ii. unfold rel1'_or, rel1_or in *. des; eauto. left. depgen a. apply SAccF1_monotone. auto. }
      { apply SAccF2_monotone. } }
    i. des. clear H0.
    exists Pr3. split; auto.
    eapply tfc_indprop_ext.
    3 : apply H3.
    { split; i; [apply SAccF_or1'|apply SAccF_or2']; auto. }
    { ii. unfold rel1'_or, rel1_or in *. des; eauto.
      { do 2 left. depgen a. apply SAccF1_monotone. auto. }
      { right. depgen a. apply SAccF2_monotone. auto. } }
Qed.

Lemma pdirect_productive {C : CTT}
  (R : Rel2 (level C) (level C)) :
  forall f (PROD : productive R f), productive (pdirect R) f.
Proof.
  i. rename PROD into H.
  unfold productive, productive_at. intro n.
  destruct (classic (tfc_prop_cl (SAccF1 R \+/ id) (SAccF2 R) n)) as [EM|EM].
  2 : { i. enough (c1 = c2). { subst. reflexivity. } apply full_eq_upto. i. apply EQ. right. auto. }
  unfold tfc_prop_cl in EM. des. depgen n.
  induction EM; i.
  - apply EXT in EM0. auto.
  - unfold SAccF2 in EM0. des. specialize (EM1 hlevel_bot).
    hexploit EM1. { i. apply EM0 in Pr_a. ss. } i. rewrite hlevel_bot_level_bot in H0. apply lord_hlord in H0.
    eapply eq_upto_mon; [apply H0|]. apply eq_upto_level_bot.
  - depgen c2 c1 n.
    enough (
      forall n : level C, (SAccF1 R \+/ id) Pr n -> forall c1 c2 : <[ C ]>, (forall m : level C, pdirect R m n -> eq_upto m c1 c2) ->
      eq_upto n (f c1) (f c2)
    ).
    { i. destruct (classic (Pr n)) as [EM'|EM']; auto.
      pose proof (level_join_prop dependent_unique_choice classic (fun hl => exists l, (SAccF1 R \+/ id) Pr l /\ level_to_hlevel l = hl)) as JN.
      destruct JN as [jn JN]. destruct JN as [JN0 [JN1 JN2] ].
      apply eq_upto_heq_upto.
      eapply heq_upto_mon; [|apply -> JN2].
      { unfold SAccF2 in EM0. des. apply EM1. i. apply JN0. exists a'. auto. }
      i. des. subst. apply eq_upto_heq_upto. apply H0; auto. i. apply EQ.
      left. unfold pdirect, indprop_cl_rank_lt' in H1.
      assert (LGOOD : tfc_prop_cl (SAccF1 R \+/ id) (SAccF2 R) l).
      { exists (SAccF2 R ((SAccF1 R \+/ id) Pr)). split.
        { apply Pr_succ_cl; auto. } monad_return (SAccF2 R) (SAccF2_monad R). auto. }
      des; ss.
      eapply indprop_cl_rank_lt_le.
      7 : apply H1.
      { apply SAccF1id_monotone. }
      { apply SAccF2_monotone. }
      { apply SAccF2_monad. }
      { unfold indprop_cl_rank_lt in H1. des. exists Pr0. auto. }
      { auto. }
      { exists (SAccF2 R ((SAccF1 R \+/ id) Pr)). split.
        { apply Pr_succ_cl; auto. } auto. }
      { ii. unfold indprop_cl_rank_lt in H2. des.
        pose proof (rel1_imply_strongly_connected'_cl (SAccF1 R \+/ id) (SAccF2 R) (SAccF1id_monotone R) (SAccF2_monotone R) (SAccF2_monad R) Pr0 Pr).
        hexploit H5; auto. i. des; ss. { apply EM'; auto. }
        clear H5.
        eapply (F_is_succ_pre_cl (SAccF1 R \+/ id) (SAccF2 R) (SAccF1id_monotone R) (SAccF2_monotone R) (SAccF2_monad R)).
        4 : apply H6.
        all : auto.
        pose proof (rel1_imply_strongly_connected'_cl (SAccF1 R \+/ id) (SAccF2 R) (SAccF1id_monotone R) (SAccF2_monotone R) (SAccF2_monad R) (SAccF2 R ((SAccF1 R \+/ id) Pr)) Pr0).
        hexploit H5; auto. { apply Pr_succ_cl. auto. }
        i. des; ss.
        exfalso. apply H4. apply H7. monad_return (SAccF2 R) (SAccF2_monad R). auto.
      }
    }
    i. unfold rel1'_or, rel1_or in H0. des; auto.
    destruct (classic (Pr n)) as [EM'|EM']; auto.
    unfold SAccF1 in H0.
    apply H. i. apply H1. apply H0 in H2.
    unfold pdirect. left. unfold indprop_cl_rank_lt. eauto.
  - depgen c2 c1 n.
    enough (
      forall n : level C,
      (fun a : level C => exists Pr : level C -> Prop, Pr2 Pr /\ Pr a) n ->
      forall c1 c2 : <[ C ]>, (forall m : level C, pdirect R m n -> eq_upto m c1 c2) -> eq_upto n (f c1) (f c2)
    ).
    { i. destruct (classic ((fun a : level C => exists Pr : level C -> Prop, Pr2 Pr /\ Pr a) n)) as [EM'|EM']; auto.
      pose proof (level_join_prop dependent_unique_choice classic (fun hl => exists l, (fun a : level C => exists Pr : level C -> Prop, Pr2 Pr /\ Pr a) l /\ level_to_hlevel l = hl)) as JN.
      destruct JN as [jn JN]. destruct JN as [JN0 [JN1 JN2] ].
      apply eq_upto_heq_upto.
      eapply heq_upto_mon; [|apply -> JN2].
      { unfold SAccF2 in EM0. des. apply EM1. i. apply JN0. exists a'. auto. }
      i. des. subst. apply eq_upto_heq_upto. eapply H0; eauto. i. apply EQ.
      left. unfold pdirect, indprop_cl_rank_lt' in H2.
      assert (LGOOD : tfc_prop_cl (SAccF1 R \+/ id) (SAccF2 R) l).
      { exists (SAccF2 R (fun a : level C => exists Pr : level C -> Prop, Pr2 Pr /\ Pr a)). split.
        { apply Pr_limit_cl; auto. } monad_return (SAccF2 R) (SAccF2_monad R). eauto. }
      des; ss.
      eapply indprop_cl_rank_lt_trans.
      7 : apply H2.
      { apply SAccF1id_monotone. }
      { apply SAccF2_monotone. }
      { apply SAccF2_monad. }
      { unfold indprop_cl_rank_lt in H2. des. exists Pr0. auto. }
      { auto. }
      { exists (SAccF2 R (fun a : level C => exists Pr : level C -> Prop, Pr2 Pr /\ Pr a)). split.
        { apply Pr_limit_cl; auto. } auto. }
      { exists Pr. splits; auto. ii. apply EM'. eauto. }
    }
    i. unfold rel1'_or, rel1_or in H0. des; eauto.
Qed.

Lemma pdirect_cut_closed {A : Type} {C : A -> CTT}
  R
  (Pr : A -> Prop) :
  forall x (ONLYIN_x : @level_only_in A C Pr x) x',
  pdirect (pgrind Pr R) x' x ->
  pdirect (pgrind Pr R) (@level_cut A C Pr x') x.
Proof.
  i. unfold pdirect, indprop_cl_rank_lt' in *.
  des; auto.
  destruct (classic (tfc_prop_cl (SAccF1 (pgrind Pr R) \+/ id) (SAccF2 (pgrind Pr R)) x)) as [EM|EM]; auto.
  assert (TFC : tfc_prop_cl (SAccF1 (pgrind Pr R) \+/ id) (SAccF2 (pgrind Pr R)) x').
  { unfold indprop_cl_rank_lt in H. des. exists Pr0. auto. }
  left. eapply indprop_cl_rank_le_lt.
  8 : apply H.
  { apply SAccF1id_monotone. }
  { apply SAccF2_monotone. }
  { apply SAccF2_monad. }
  all : auto.
  { unfold tfc_prop_cl in TFC. des. exists Pr0. split; auto.
    enough (SAccF2 R Pr0 (level_cut Pr x')).
    { eapply rel1_imply_removecl in H0; eauto.
      { apply SAccF1id_monotone. }
      { apply SAccF2_monotone. }
      { apply SAccF2_monad. }
    }
    unfold SAccF2. exists Pr0. split; auto. i. apply BDD in TFC0.
    etransitivity; [|apply hpord_hlord; apply TFC0]. apply lord_hlord. apply level_cut_smaller.
  }
  ii. unfold indprop_cl_rank_lt in H0. des.
  apply H2.
  eapply rel1_imply_removecl; eauto.
  { apply SAccF1id_monotone. }
  { apply SAccF2_monotone. }
  { apply SAccF2_monad. }
  unfold SAccF2. exists Pr0. split; auto. i. apply BDD in H1.
  etransitivity; [|apply hpord_hlord; apply H1]. apply lord_hlord. apply level_cut_smaller.
Qed.

Lemma pdirect_cut_productivity_acc {A : Type} {C : A -> CTT}
  (R : Rel2 (level (A [|->>] C)) (level (A [|->>] C)))
  (Pr : A -> Prop)
  n
  (ACC : Acc (pdirect (pgrind Pr R)) n)
  (ONLYIN : level_only_in Pr n) :
  Acc (pgrind Pr (pdirect (pgrind Pr R))) n.
Proof.
  apply cut_productivity_acc; auto.
  apply pdirect_cut_closed.
Qed.

Theorem srwf_fixpoint_unique_partial_fun {A : Type} {C : A -> CTT}
  (F : cFun (A [|->>] C) (A [|->>] C))
  R
  (PROD: productive R F)
  (f_default : <[ A [|->>] C ]>)
  (Pr : A -> Prop)
  (SACC_Pr : forall n x (Pr_x : Pr x), SAcc R (level_if (fun x' => x = x') (fun _ => level_each n)))
  (ONLY_Pr : forall (f1 f2 : <[ A [|->>] C ]>) (EQ_at_P : forall x (Pr_x : Pr x), f1 x = f2 x), forall x (Pr_x : Pr x), F f1 x = F f2 x) :
  forall f
    (EQ : forall x (Pr_x : Pr x), F f x = f x)
    x (Pr_x : Pr x),
  f x = cfixpoint_srwf F R f_default x.
Proof.
  (* convert R into refined version *)
  assert (productive (pgrind Pr (pdirect (pgrind Pr R))) F) as PROD'.
  { apply cut_productivity_sound2; auto. apply pdirect_productive. apply cut_productivity_sound2; auto. }
  clear ONLY_Pr.
  unshelve epose proof (fun x (Pr_x : Pr x) => srwf_fixpoint_sound_partial_fun F R PROD f_default x _) as SOUND. {
    i. eapply SACC_Pr. auto. }
  clear PROD.
  assert (forall (n : nat) (x : A), Pr x ->
    Acc (pgrind Pr (pdirect (pgrind Pr R))) (level_if (fun x' : A => x = x') (fun a : A => level_each n))
  ).
  { i. apply pdirect_cut_productivity_acc.
    2 : { unfold level_only_in, level_if. right. eexists. split; [reflexivity|].
      i. ss. des_ifs. reflexivity. }
    apply pdirect_acc.
    eapply cut_productivity_sacc in SACC_Pr. instantiate (3 := Pr) in SACC_Pr.
    all: eauto.
  }
  clear SACC_Pr. rename H into ACC_Pr.
  (* prepare induction *)
  i. eapply NonDgnFunCTT_dimeq. i.
  match goal with
  | |- eq_upto ?x _ _ => remember x as l
  end.
  specialize (ACC_Pr n _ Pr_x). rewrite <- Heql in ACC_Pr.
  assert (level_only_in Pr l) as ONLYIN.
  { subst. unfold level_only_in, level_if. right. eexists. split; [reflexivity |]. i. ss. des_ifs. reflexivity. }
  clear Heql. generalize dependent l.
  clear n. clear dependent x.
  (* perform induction *)
  intros l ACC. induction ACC.
  i. etransitivity. instantiate (1 := F f).
  { destruct x; ss. rewrite_eq_upto. ss. i.
    unfold level_only_in in ONLYIN. des; ss. inv ONLYIN.
    specialize (ONLYIN0 a).
    destruct (classic (Pr a)) as [EM|EM].
    { rewrite EQ; [reflexivity|auto]. }
    { specialize (ONLYIN0 EM). eapply eq_upto_mon; eauto. apply eq_upto_level_bot. }
  }
  etransitivity. instantiate (1 := F (cfixpoint_srwf F R f_default)).
  2 : { destruct x; ss. rewrite_eq_upto. ss. i.
    unfold level_only_in in ONLYIN. des; ss. inv ONLYIN.
    specialize (ONLYIN0 a).
    destruct (classic (Pr a)) as [EM|EM].
    { rewrite SOUND; [reflexivity|auto]. }
    { specialize (ONLYIN0 EM). eapply eq_upto_mon; eauto. apply eq_upto_level_bot. }
  }
  apply PROD'.
  i. apply H0; auto.
  unfold pgrind at 1 in H1. des; subst; ss. apply cut_then_level_only_in.
Qed.

Theorem srwf_fixpoint_unique_partial_fun' {A : Type} {C : A -> CTT}
  (F : cFun (A [|->>] C) (A [|->>] C))
  R
  (PROD: productive R F)
  (f_default : <[ A [|->>] C ]>)
  (Pr : A -> Prop)
  (SACC_Pr : forall n, SAcc R (level_if Pr (fun _ => level_each n)))
  (ONLY_Pr : forall (f1 f2 : <[ A [|->>] C ]>) (EQ_at_P : forall x (Pr_x : Pr x), f1 x = f2 x), forall x (Pr_x : Pr x), F f1 x = F f2 x) :
  forall f
    (EQ : forall x (Pr_x : Pr x), F f x = f x)
    x (Pr_x : Pr x),
  f x = cfixpoint_srwf F R f_default x.
Proof.
  apply srwf_fixpoint_unique_partial_fun; eauto.
  clear ONLY_Pr.
  i. specialize (SACC_Pr n).
  eapply _sacc_cmp; eauto.
  unfold level_if. rewrite_lord. ss. i. des_ifs; try reflexivity. apply level_bot_min.
Qed.

Theorem srwf_fixpoint_exist1 {C}
  (f : cFun C C)
  R
  `{WF: well_founded_s R}
  (PROD: productive R f)
  (c_default : <[ C ]>) :
  exists ! x, f x = x.
Proof.
  exists (cfixpoint_srwf f R c_default). unfold unique. split.
  - apply srwf_fixpoint_sound; ss.
  - i. symmetry. apply srwf_fixpoint_unique; ss.
Qed.

Lemma sacc_squareroot {C : CTT}
  R a (SACC : SAcc (rel_composition R R) a) :
  @SAcc C R a.
Proof.
  induction SACC.
  - eapply _sacc_acc. i. eapply _sacc_acc. i. apply H. unfold rel_composition. eauto.
  - eapply _sacc_cmp; eauto.
  - apply _sacc_base; auto.
  - eapply _sacc_collective; eauto.
Qed.
Lemma well_founded_s_squareroot {C : CTT}
  R (WF : well_founded_s (rel_composition R R)) :
  @well_founded_s C R.
Proof.
  ii. apply sacc_squareroot; ss.
Qed.
Lemma sacc_zeroroot {C : CTT}
  R a (SACC : SAcc eq a) :
  @SAcc C R a.
Proof.
  induction SACC.
  - eapply H; reflexivity.
  - eapply _sacc_cmp; eauto.
  - eapply _sacc_base; auto.
  - eapply _sacc_collective; eauto.
Qed.
Lemma well_founded_s_zeroroot {C : CTT}
  R (WF : @well_founded_s C eq) :
  @well_founded_s C R.
Proof.
  ii. apply sacc_zeroroot; ss.
Qed.
Lemma sacc_nroot' {C : CTT}
  R n a (SACC : forall x' : level C, rel_power R n x' a -> SAcc R x') :
  SAcc R a.
Proof.
  depgen a. induction n; i.
  - ss. eapply SACC; eauto.
  - econs. i. apply IHn. i. apply SACC.
    ss. unfold rel_composition. eauto.
Qed.
Lemma sacc_nroot {C : CTT}
  R n a (SACC : SAcc (rel_power R n) a) :
  @SAcc C R a.
Proof.
  induction SACC.
  - eapply sacc_nroot'. apply H.
  - eapply _sacc_cmp; eauto.
  - eapply _sacc_base; auto.
  - eapply _sacc_collective; eauto.
Qed.
Lemma well_founded_s_nroot {C : CTT}
  R n (WF : well_founded_s (rel_power R n)) :
  @well_founded_s C R.
Proof.
  ii. eapply sacc_nroot; eauto.
Qed.

Lemma sacc_imply {C : CTT}
  R1 R2 (IMP : R1 =R> R2) a (SACC : SAcc R2 a) :
  @SAcc C R1 a.
Proof.
  induction SACC.
  - econs. i. apply H. eauto.
  - eapply _sacc_cmp; eauto.
  - eapply _sacc_base; auto.
  - eapply _sacc_collective; eauto.
Qed.
Lemma well_founded_s_imply {C : CTT}
  R1 R2 (IMP : R1 =R> R2) (WF : well_founded_s R2) :
  @well_founded_s C R1.
Proof.
  ii. eapply sacc_imply; eauto.
Qed.

Lemma produce1_well_founded_s {C : CTT} :
  @well_founded_s C
    (uniformP_G produce1).
Proof.
  ii.
  assert (forall m l (SORD : l <l= level_each m),
    @SAcc C (uniformP_G produce1) l
  ).
  { intro. pattern m. apply (strong_ind). clear m.
    i. eapply _sacc_acc. i.
    eapply uniformP_GG'_R in R_x. 2: eapply produce1_monotone.
    unfold uniformP_G' in R_x. des.
    destruct m.
    { apply _sacc_base. specialize (R_x 0 SORD). ss. }
    { eapply (H m). { nia. } specialize (R_x _ SORD). ss. }
  }
  unshelve eapply _sacc_collective.
  { exact (fun l => exists m, l <l= level_each m). }
  { i. ss. des. eapply H; eauto. }
  i.
  pose proof (@level_join_prop C dependent_unique_choice classic (fun l => exists l' : (level C), l = level_to_hlevel l' /\ exists m : nat, l' <l= level_each m)). des.
  assert (level_join <hp= bd).
  { apply H1. i. des. subst. apply BDD. eauto. }
  etransitivity.
  2 : { apply hpord_hlord. apply H3. }
  apply hpord_hlord.
  etransitivity. { apply hlevel_top_pmax. }
  match goal with
  | |- ?x <hp= ?y =>
    enough (x = y)
  end.
  { rewrite H4. reflexivity. }
  match goal with
  | |- ?x = ?y =>
    assert (forall n : nat, level_to_hlevel (level_each n) <hp= y)
  end.
  { i. apply H0. exists (level_each n). split; ss.
    exists n. reflexivity. }
  match goal with
  | |- ?x = ?y =>
    remember y
  end.
  symmetry. apply hpord_hlevel_each_then_hlevel_top. i. specialize (H4 n).
  rewrite level_each_hlevel_each; auto.
Qed.

Definition cfixpoint_n {C : CTT}
  (f : cFun C C)
  (n : nat)
  (c_default : <[ C ]>) : <[ C ]> :=
  match (strong_em (exists R, productive R f /\
      rel_power R n =R> uniformP_G produce1)
    ) with
    | left EX => cfixpoint_srwf f (proj1_sig (constructive_indefinite_description _ EX)) c_default
    | right _ => c_default
  end.

Lemma srwf_n_fixpoint_sound_pre {C : CTT}
  (f : cFun C C) R
  (c_default : <[ C ]>)
  (PROD : productive R f)
  n
  (COND : rel_power R n =R> uniformP_G produce1) :
  f (cfixpoint_n f n c_default) = cfixpoint_n f n c_default.
Proof.
  unfold cfixpoint_n.
  des_ifs.
  2 : { exfalso. apply n0.
    exists R. split; ss. }
  clear dependent R.
  remember (constructive_indefinite_description _ _).
  destruct s. clear Heqs. ss. clear e. des.
  apply srwf_fixpoint_sound; ss.
  apply (well_founded_s_nroot _ n).
  eapply well_founded_s_imply; eauto.
  apply produce1_well_founded_s.
Qed.

Lemma srwf_n_fixpoint_unique_pre {C : CTT}
  (f : cFun C C) R
  (c_default : <[ C ]>)
  (PROD : productive R f)
  n
  (COND : rel_power R n =R> uniformP_G produce1) :
  forall x (EQ : f x = x), x = cfixpoint_n f n c_default.
Proof.
  unfold cfixpoint_n.
  des_ifs.
  2 : { exfalso. apply n0.
    exists R. split; ss. }
  clear dependent R.
  remember (constructive_indefinite_description _ _).
  destruct s. clear Heqs. ss. clear e. des.
  apply srwf_fixpoint_unique; ss.
  apply (well_founded_s_nroot _ n).
  eapply well_founded_s_imply; eauto.
  apply produce1_well_founded_s.
Qed.

Theorem srwf_n_fixpoint_exist1_pre {C}
  (f : cFun C C) R
  (c_default : <[ C ]>)
  (PROD : productive R f)
  n
  (COND : rel_power R n =R> uniformP_G produce1) :
  exists ! x, f x = x.
Proof.
  exists (cfixpoint_n f n c_default). unfold unique. split.
  - eapply srwf_n_fixpoint_sound_pre; eauto.
  - i. symmetry. eapply srwf_n_fixpoint_unique_pre; eauto.
Qed.

Lemma srwf_n_fixpoint_sound {C : CTT}
  (f : cFun C C) R
  (c_default : <[ C ]>)
  (PROD : productive R f)
  n
  (COND : compn R n =R> uniformP_G produce1) :
  f (cfixpoint_n f n c_default) = cfixpoint_n f n c_default.
Proof.
  apply (srwf_n_fixpoint_sound_pre f R c_default PROD).
  ii. apply COND. apply rel_power_iff_compn. ss.
Qed.

Theorem srwf_n_fixpoint_unique {C : CTT}
  (f : cFun C C) R
  (c_default : <[ C ]>)
  (PROD : productive R f)
  n
  (COND : compn R n =R> uniformP_G produce1) :
  forall x (EQ : f x = x), x = cfixpoint_n f n c_default.
Proof.
  apply (srwf_n_fixpoint_unique_pre f R c_default PROD).
  ii. apply COND. apply rel_power_iff_compn. ss.
Qed.

Theorem srwf_n_fixpoint_exist1 {C}
  (f : cFun C C) R
  (c_default : <[ C ]>)
  (PROD : productive R f)
  n
  (COND : compn R n =R> uniformP_G produce1) :
  exists ! x, f x = x.
Proof.
  exists (cfixpoint_n f n c_default). unfold unique. split.
  - eapply srwf_n_fixpoint_sound; eauto.
  - i. symmetry. eapply srwf_n_fixpoint_unique; eauto.
Qed.

Lemma sacc_dimwise {A} {C : A -> CTT} R (p : forall a, level (C a))
  (SORD : forall a : A, exists l : level (A [|->>] C),
    SAcc R l /\
    @lord (A [|->>] C) (level_if (fun a' => a = a') p) l) :
  SAcc R (Some p).
Proof.
  eapply _sacc_collective; i; eauto.
  ss. des_ifs; i.
  - specialize (SORD a). des. specialize (BDD l SORD).
    unfold level_if in SORD0. unfold lord in SORD0. ss.
    unfold option_map in BDD. des_ifs.
    + specialize (SORD0 a). des_ifs. etransitivity.
      * eapply lord_hlord. eapply SORD0.
      * eapply hpord_hlord. eapply BDD.
    + specialize (SORD0 a). des_ifs. etransitivity.
      * eapply lord_hlord. eapply SORD0.
      * rewrite <- hlevel_bot_level_bot. eapply hlevel_bot_min.
  - specialize (SORD a). des. specialize (BDD l SORD).
    unfold level_if in SORD0. unfold lord in SORD0. ss.
    unfold option_map in BDD. des_ifs.
    specialize (SORD0 a). des_ifs. etransitivity.
    + eapply lord_hlord. eapply SORD0.
    + rewrite <- hlevel_bot_level_bot. eapply hlevel_bot_min.
Qed.

Theorem srwf_fixpoint_sound_NonDgnFun {A : Type} {C : A -> CTT}
  (f : cFun (A [|->>] C) (A [|->>] C))
  R x
  (SACC : forall n, SAcc R (level_if (fun a' : A => x = a') (fun _ => level_each n)))
  (PROD: productive R f)
  (c_default : <[ A [|->>] C ]>) :
  f (cfixpoint_srwf f R c_default) x = cfixpoint_srwf f R c_default x.
Proof.
  eapply NonDgnFunCTT_dimeq.
  i. eapply (srwf_fixpoint_sound_pre); ss.
Qed.

(* relative SAcc *)
Inductive rSAcc {C : CTT} (R : Rel2 (level C) (level C)) (b : level C) : level C -> Prop :=
  | _rsacc_acc (x : (level C)) (CHLD : forall x' (R_x : R x' x), rSAcc R b x') : rSAcc R b x
  | _rsacc_cmp (x x' : (level C)) (CMP : @lord C x x') (LRG : rSAcc R b x') : rSAcc R b x
  | _rsacc_base x (CMP : lord x b) : rSAcc R b x
  | _rsacc_collective (Pr : level C -> Prop) (CHLD : forall x' (Pr_x : Pr x'), rSAcc R b x')
      x (BD : forall bd (BDD : forall x' (Pr_x : Pr x'), level_to_hlevel x' <hp= bd), level_to_hlevel x <hl= bd) : rSAcc R b x
.

Lemma rSAcc_antitone {C : CTT} (R1 R2 : Rel2 (level C) (level C))
  (LE : R2 =R> R1) :
  rSAcc R1 =R> rSAcc R2.
Proof.
  ii. induction R1ab.
  - apply _rsacc_acc; auto.
  - eapply _rsacc_cmp; eauto.
  - apply _rsacc_base; auto.
  - eapply _rsacc_collective; eauto.
Qed.

Lemma rSAcc_level_bot {C : CTT} (R : Rel2 (level C) (level C)) (l : level C) :
  rSAcc R level_bot l <-> SAcc R l.
Proof.
  split; i.
  - induction H.
    + apply _sacc_acc; auto.
    + eapply _sacc_cmp; eauto.
    + apply _sacc_base; auto.
    + eapply _sacc_collective; eauto.
  - induction H.
    + apply _rsacc_acc; auto.
    + eapply _rsacc_cmp; eauto.
    + apply _rsacc_base; auto.
    + eapply _rsacc_collective; eauto.
Qed.

Lemma rSAcc_trans {C : CTT} (R : Rel2 (level C) (level C)) (l1 l2 l3 : level C)
  (RSACC1 : rSAcc R l1 l2) (RSACC2 : rSAcc R l2 l3) :
  rSAcc R l1 l3.
Proof.
  depgen l1. induction RSACC2; i.
  - apply _rsacc_acc; auto.
  - eapply _rsacc_cmp; eauto.
  - eapply _rsacc_cmp; eauto.
  - eapply _rsacc_collective; eauto.
Qed.













(* Below : possibly to be moved to other file *)

(* about cmatch *)
Program Definition level_lefter {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A) (k : forall a, L a + R a)
  (n : level (A' [|->>] (fun a' => C (pi a')))) :
  level ({ a' : A' & L a' } [|->>] (fun a' => C (pi (projT1 a')))) :=
  match n with
  | None => None
  | Some f => Some
    (fun a'l => match a'l with | existT _ a' l =>
      match (strong_em (k a' = inl l)) with
      | left _ => f a'
      | right _ => level_bot
      end end)
  end.
Program Definition level_righter {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A) (k : forall a, L a + R a)
  (n : level (A' [|->>] (fun a' => C (pi a')))) :
  level ({ a' : A' & R a' } [|->>] (fun a' => C (pi (projT1 a')))) :=
  match n with
  | None => None
  | Some f => Some
    (fun a'r => match a'r with | existT _ a' r =>
      match (strong_em (k a' = inr r)) with
      | left _ => f a'
      | right _ => level_bot
      end end)
  end.
Lemma level_lefter_righter {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A) (k : forall a, L a + R a)
  (n : level (A' [|->>] (fun a' => C (pi a')))) :
  level_lefter pi k n =
  level_righter pi (fun a' : A' => match k a' with
    | inl l => inr l
    | inr r => inl r
    end) n.
Proof.
  unfold level_lefter, level_righter. des_ifs. f_equal. extensionality a'r. destruct a'r. des_ifs.
Qed.
Lemma level_righter_lefter {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A) (k : forall a, L a + R a)
  (n : level (A' [|->>] (fun a' => C (pi a')))) :
  level_righter pi k n =
  level_lefter pi (fun a' : A' => match k a' with
    | inl l => inr l
    | inr r => inl r
    end) n.
Proof.
  unfold level_lefter, level_righter. des_ifs. f_equal. extensionality a'r. destruct a'r. des_ifs.
Qed.
Lemma level_lefter_rel_sol {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A) (k : forall a, L a + R a)
  (n : level (A' [|->>] (fun a' => C (pi a')))) n' :
  level_lefter_rel pi k n n' <-> n' = level_lefter pi k n.
Proof.
  unfold level_lefter_rel, level_lefter.
  split; i.
  - des; subst; ss. f_equal. extensionality a'l. destruct a'l. specialize (H1 x l). des_ifs; des; ss.
  - des_ifs; eauto. right. do 2 eexists. splits; try reflexivity. i. destruct (classic (k a' = inl l0)); [left|right]; split; auto; des_ifs.
Qed.
Lemma level_righter_rel_sol {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A) (k : forall a, L a + R a)
  (n : level (A' [|->>] (fun a' => C (pi a')))) n' :
  level_righter_rel pi k n n' <-> n' = level_righter pi k n.
Proof.
  unfold level_righter_rel, level_righter.
  split; i.
  - des; subst; ss. f_equal. extensionality a'r. destruct a'r. specialize (H1 x r). des_ifs; des; ss.
  - des_ifs; eauto. right. do 2 eexists. splits; try reflexivity. i. destruct (classic (k a' = inr r)); [left|right]; split; auto; des_ifs.
Qed.
Definition productivity_cmatch' {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A) (k : forall a, L a + R a)
  (p1 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & L a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  (p2 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & R a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a')))) :=
  fun m n =>
    exists n' (EQ : n = Some n'), (p1 m (level_lefter pi k n) /\ ~level_lefter pi k n <l= level_bot) \/ (p2 m (level_righter pi k n) /\ ~level_righter pi k n <l= level_bot).
Definition productivity_cmatch_eq {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A) (k : forall a, L a + R a)
  (p1 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & L a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  (p2 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & R a' } [|->>] (fun a' => C (pi (projT1 a')))))) :
  productivity_cmatch pi k p1 p2 <=R> productivity_cmatch' pi k p1 p2.
Proof.
  unfold productivity_cmatch, productivity_cmatch'.
  split; ii; des; subst.
  - apply level_lefter_rel_sol in R1ab1. subst. eauto.
  - apply level_righter_rel_sol in R1ab1. subst. eauto.
  - exists n'. exists eq_refl. left. exists (level_lefter pi k (Some n')). splits; auto. apply level_lefter_rel_sol; auto.
  - exists n'. exists eq_refl. right. exists (level_righter pi k (Some n')). splits; auto. apply level_righter_rel_sol; auto.
Qed.
Definition productivity_cmatch_comm {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A) (k : forall a, L a + R a)
  (p1 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & L a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  (p2 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & R a' } [|->>] (fun a' => C (pi (projT1 a')))))) :
  productivity_cmatch' pi k p1 p2 <=R>
  productivity_cmatch' pi (fun a => match k a with
    | inl l => inr l
    | inr r => inl r
    end) p2 p1.
Proof.
  unfold productivity_cmatch'. split; ii; des; exists _, EQ; [right|left|right|left].
  - rewrite <- level_lefter_righter. auto.
  - rewrite <- level_righter_lefter. auto.
  - rewrite level_righter_lefter. auto.
  - rewrite level_lefter_righter. auto.
Qed.

(* level_proj *)
Definition level_proj {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (n : level (A' [|->>] (fun a' => C (pi a'))))
  (b : level (A [|->>] C)) : level (A [|->>] C) :=
  match n with
  | None => Some (fun a : A =>
      match kl a with
      | None => match b with
        | None => level_bot
        | Some f' => f' a
        end
      | Some a' => level_bot
      end)
  | Some f => Some (fun a : A =>
      match kl a as kla return (kla = kl a -> level (C a)) with
      | None => fun _ => match b with
        | None => level_bot
        | Some f' => f' a
        end
      | Some a' => fun Heq => (@eq_rect _ _ (fun a => level (C a)) (f a') _ (pi_kl _ _ Heq))
      end eq_refl)
  end.
Definition level_proj_rel {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (n : level (A' [|->>] (fun a' => C (pi a'))))
  (b : level (A [|->>] C))
  (x : level (A [|->>] C)) : Prop :=
  (exists f', n = None /\ x = Some f' /\
    forall a, kl a = None /\ f' a = (match b with | None => level_bot | Some f'' => f'' a end)
      \/ exists a' (Heq : Some a' = kl a), f' a = level_bot) \/
  (exists f f', n = Some f /\ x = Some f' /\
    forall a, kl a = None /\ f' a = (match b with | None => level_bot | Some f'' => f'' a end)
      \/ exists a' (Heq : Some a' = kl a), f' a = (@eq_rect _ _ (fun a => level (C a)) (f a') _ (pi_kl _ _ Heq))).
Lemma level_proj_equiv {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (n : level (A' [|->>] (fun a' => C (pi a'))))
  (b : level (A [|->>] C)) :
  forall x, x = level_proj pi kl pi_kl n b <-> level_proj_rel pi kl pi_kl n b x.
Proof.
  unfold level_proj_rel, level_proj. split; i.
  - subst. destruct n.
    2 : { left. eexists. splits; try reflexivity. i. des_ifs; eauto. }
    right. do 2 eexists. splits; try reflexivity.
    i. pose (kl a). assert (o = kl a) by ss. destruct o.
    + right. eexists. exists H.
      etransitivity.
      instantiate (1 := match kl a as kla return (kla = kl a -> level (C a))
        with
        | Some a' => fun _ => eq_rect (pi a0) (fun a1 : A => level (C a1)) (l a0) a (pi_kl a a0 H)
        | None => fun _ => match b with
          | Some f' => f' a
          | None => level_bot
          end
        end eq_refl
      ).
      * remember (fun a' (Heq : Some a' = kl a) => eq_rect (pi a') (fun a1 : A => level (C a1)) (l a') a (pi_kl a a' Heq)) as mf1.
        remember (fun a' (_ : Some a' = kl a) => eq_rect (pi a0) (fun a1 : A => level (C a1)) (l a0) a (pi_kl a a0 H)) as mf2.
        etransitivity.
        instantiate (1 := match kl a as kla return (kla = kl a -> level (C a))
          with
          | Some a' => mf1 a'
          | None => fun _ => match b with
            | Some f' => f' a
            | None => level_bot
            end
          end eq_refl
        ).
        { rewrite Heqmf1; ss. }
        etransitivity.
        instantiate (1 := match kl a as kla return (kla = kl a -> level (C a))
          with
          | Some a' => mf2 a'
          | None => fun _ => match b with
            | Some f' => f' a
            | None => level_bot
            end
          end eq_refl
        ).
        2 : { rewrite Heqmf2; ss. }
        enough (mf1 = mf2). { clear Heqmf1 Heqmf2; subst; ss. }
        subst. extensionality a'. extensionality Heq.
        assert (a0 = a'). { rewrite <- H in Heq. inv Heq; ss. } subst.
        assert (H = Heq) by apply UIP. subst; ss.
      * match goal with | |- _ = ?x => remember x as l0 end. clear Heql0. des_ifs.
    + left. split; ss.
      etransitivity.
      instantiate (1 := match kl a as kla return (kla = kl a -> level (C a))
        with
        | Some a' => fun _ => level_bot
        | None => fun _ => match b with
          | Some f' => f' a
          | None => level_bot
          end
        end eq_refl
      ).
      * remember (fun a' (Heq : Some a' = kl a) => eq_rect (pi a') (fun a1 : A => level (C a1)) (l a') a (pi_kl a a' Heq)) as mf1.
        etransitivity.
        instantiate (1 := match kl a as kla return (kla = kl a -> level (C a))
          with
          | Some a' => mf1 a'
          | None => fun _ => match b with
            | Some f' => f' a
            | None => level_bot
            end
          end eq_refl
        ).
        { rewrite Heqmf1; ss. }
        clear Heqmf1. des_ifs.
      * des_ifs.
  - des; subst; eauto.
    { f_equal. extensionality a. specialize (H1 a). des; des_ifs. }
    f_equal. extensionality a. specialize (H1 a). des.
    + rewrite H0. clear dependent f'.
      etransitivity.
      instantiate (1 := match kl a as kla return (kla = kl a -> level (C a))
        with
        | Some a' => fun _ => level_bot
        | None => fun _ => match b with
          | Some f' => f' a
          | None => level_bot
          end
        end eq_refl
      ).
      * des_ifs.
      * remember (fun a' (Heq : Some a' = kl a) => eq_rect (pi a') (fun a1 : A => level (C a1)) (f a') a (pi_kl a a' Heq)) as mf1.
        etransitivity.
        instantiate (1 := match kl a as kla return (kla = kl a -> level (C a))
          with
          | Some a' => mf1 a'
          | None => fun _ => match b with
            | Some f' => f' a
            | None => level_bot
            end
          end eq_refl
        ).
        2 : { rewrite Heqmf1; ss. }
        clear Heqmf1. des_ifs.
    + rewrite H1. clear dependent f'.
      etransitivity.
      instantiate (1 := match kl a as kla return (kla = kl a -> level (C a))
        with
        | Some a'0 => fun _ => eq_rect (pi a') (fun a1 : A => level (C a1)) (f a') a (pi_kl a a' Heq)
        | None => fun _ => match b with
          | Some f' => f' a
          | None => level_bot
          end
        end eq_refl
      ).
      * remember (fun a'0 (_ : Some a'0 = kl a) => eq_rect (pi a') (fun a1 : A => level (C a1)) (f a') a (pi_kl a a' Heq)) as mf1.
        etransitivity.
        instantiate (1 := match kl a as kla return (kla = kl a -> level (C a))
          with
          | Some a'0 => mf1 a'0
          | None => fun _ => match b with
            | Some f' => f' a
            | None => level_bot
            end
          end eq_refl
        ).
        2 : { rewrite Heqmf1; ss. }
        etransitivity. instantiate (1 := mf1 a' Heq).
        { rewrite Heqmf1; ss. }
        clear Heqmf1. des_ifs. assert (a' = a0) by (inv Heq; ss). subst. f_equal. apply UIP.
      * remember (fun a'0 (_ : Some a'0 = kl a) => eq_rect (pi a') (fun a1 : A => level (C a1)) (f a') a (pi_kl a a' Heq)) as mf1.
        remember (fun a'0 (Heq0 : Some a'0 = kl a) => eq_rect (pi a'0) (fun a0 : A => level (C a0)) (f a'0) a (pi_kl a a'0 Heq0)) as mf2.
        etransitivity.
        instantiate (1 := match kl a as kla return (kla = kl a -> level (C a))
          with
          | Some a'0 => mf1 a'0
          | None => fun _ => match b with
            | Some f' => f' a
            | None => level_bot
            end
          end eq_refl
        ).
        { rewrite Heqmf1; ss. }
        etransitivity.
        instantiate (1 := match kl a as kla return (kla = kl a -> level (C a))
          with
          | Some a'0 => mf2 a'0
          | None => fun _ => match b with
            | Some f' => f' a
            | None => level_bot
            end
          end eq_refl
        ).
        2 : { rewrite Heqmf2; ss. }
        enough (mf1 = mf2). { clear Heqmf1 Heqmf2; subst; ss. }
        subst. extensionality a'0. extensionality Heq0.
        assert (a'0 = a'). { rewrite <- Heq0 in Heq. inv Heq; ss. } subst.
        assert (Heq0 = Heq) by apply UIP. subst; ss.
Qed.

Definition id_pi_kl {A : Type} : forall (a : A) (a' : A) (EQ : Some a' = Some a), a' = a.
Proof.
  i. inv EQ. reflexivity.
Defined. (* Change to Qed if no problem *)

Lemma level_proj_id1 {A : Type} {C : A -> CTT} :
  forall n (b : level (A [|->>] C)), level_proj id Some id_pi_kl n b <l= n.
Proof.
  i. unfold level_proj. des_ifs; rewrite_lord; ss; i; reflexivity.
Qed.
Lemma level_proj_id2 {A : Type} {C : A -> CTT} :
  forall n (b : level (A [|->>] C)), n <l= level_proj id Some id_pi_kl n b.
Proof.
  i. unfold level_proj. des_ifs; rewrite_lord; ss; i; reflexivity.
Qed.
Lemma level_proj_bot {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a) :
  forall (b : level (A [|->>] C)), level_proj pi kl pi_kl level_bot b <l= b.
Proof.
  i. unfold level_proj. ss. des_ifs; rewrite_lord; ss; i; des_ifs; try reflexivity; apply level_bot_min.
Qed.
Lemma level_proj_pi_kl {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl1 pi_kl2 : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  xp
  (b : level (A [|->>] C)) :
  level_proj pi kl pi_kl1 xp b = level_proj pi kl pi_kl2 xp b.
Proof.
  match goal with | |- ?x = ?y => remember x; remember y end.
  apply level_proj_equiv in Heql, Heql0.
  unfold level_proj_rel in Heql, Heql0.
  des; subst; f_equal; extensionality a; specialize (Heql4 a); specialize (Heql2 a); try solve [des; ss].
  - des.
    + rewrite Heql3, Heql1; ss.
    + exfalso. rewrite Heql2 in Heq. ss.
    + exfalso. rewrite Heql4 in Heq. ss.
    + rewrite Heql4, Heql2; ss.
  - des.
    + rewrite Heql3, Heql1; ss.
    + exfalso. clear Heql4. rewrite Heql2 in Heq. ss.
    + exfalso. clear Heql2. rewrite Heql4 in Heq. ss.
    + rewrite Heql4, Heql2; ss. depdes Heql0.
      enough (a' = a'0).
      { subst. assert (pi_kl1 a a'0 Heq0 = pi_kl2 a a'0 Heq) by apply UIP. rewrite H. ss. }
      clear Heql2 Heql4.
      rewrite <- Heq in Heq0. depdes Heq0. ss.
Qed.

(* nondegenerate function SAcc *)
Inductive fSAcc {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (R : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a')))))
  (b : level (A [|->>] C)) : level (A [|->>] C) -> Prop :=
  | _fsacc_acc (x : (level (A [|->>] C))) (xp : (level (A' [|->>] (fun a' => C (pi a')))))
    (CHLD : forall x' (R_x : R x' xp), fSAcc pi kl pi_kl R b x')
    (EFF : xp = None \/ exists xpf, xp = Some xpf /\ forall (a' : A') (NEX : ~exists a, kl a = Some a'), xpf a' = level_bot)
    (EQ : x = level_proj pi kl pi_kl xp b) : fSAcc pi kl pi_kl R b x
  | _fsacc_cmp (x x' : (level (A [|->>] C))) (CMP : @lord (A [|->>] C) x x') (LRG : fSAcc pi kl pi_kl R b x') : fSAcc pi kl pi_kl R b x
  | _fsacc_base : fSAcc pi kl pi_kl R b b
  | _fsacc_collective (Pr : level (A [|->>] C) -> Prop) (CHLD : forall x' (Pr_x : Pr x'), fSAcc pi kl pi_kl R b x')
      x (BD : forall bd (BDD : forall x' (Pr_x : Pr x'), level_to_hlevel x' <hp= bd), level_to_hlevel x <hl= bd) : fSAcc pi kl pi_kl R b x
.

Lemma fSAcc_pi_kl {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl1 pi_kl2 : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (R : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a')))))
  (b n : level (A [|->>] C))
  (FSACC : fSAcc pi kl pi_kl1 R b n) : fSAcc pi kl pi_kl2 R b n.
Proof.
  induction FSACC.
  - eapply _fsacc_acc; eauto. subst. apply level_proj_pi_kl.
  - eapply _fsacc_cmp; eauto.
  - apply _fsacc_base.
  - eapply _fsacc_collective; eauto.
Qed.

Lemma fSAcc_rSAcc {A : Type} {C : A -> CTT}
  (R : Rel2 (level (A [|->>] C)) (level (A [|->>] C))) :
  forall l1 l2, fSAcc id Some id_pi_kl R l1 l2 <-> rSAcc R l1 l2.
Proof.
  split; i.
  - induction H.
    + subst. eapply _rsacc_cmp. apply level_proj_id1. apply _rsacc_acc. i. apply H. auto.
    + eapply _rsacc_cmp; eauto.
    + apply _rsacc_base; auto. reflexivity.
    + eapply _rsacc_collective; eauto.
  - induction H.
    + eapply _fsacc_cmp. apply level_proj_id2. eapply _fsacc_acc; eauto.
      destruct x; eauto. right. eexists. split; try reflexivity. i. exfalso. apply NEX. eauto.
    + eapply _fsacc_cmp; eauto.
    + eapply _fsacc_cmp; eauto. apply _fsacc_base; auto.
    + eapply _fsacc_collective; eauto.
Qed.

Lemma fSAcc_proj {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (R : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a')))))
  (l1 l2 : level (A [|->>] C)) xp
  (FSACC : fSAcc pi kl pi_kl R l1 l2) :
  level_proj pi kl pi_kl xp l2 <l= level_proj pi kl pi_kl xp l1.
Proof.
  match goal with | |- lord ?x ?y => remember x as l2'; remember y as l1' end.
  assert (RL1 : level_proj_rel pi kl pi_kl xp l1 l1'). { apply level_proj_equiv; ss. }
  assert (RL2 : level_proj_rel pi kl pi_kl xp l2 l2'). { apply level_proj_equiv; ss. }
  clear Heql1' Heql2'.
  depgen l2' l1'.
  enough (l1 = None /\ (l2 = None \/ exists f', l2 = Some f' /\ forall a (Heq : kl a = None), f' a <l= level_bot)
    \/ exists f, l1 = Some f /\ (l2 = None \/ exists f', l2 = Some f' /\ forall a (Heq : kl a = None), f' a <l= f a)
  ).
  { i. des; subst; ss.
    { enough (l1' = l2'). { rewrite H; reflexivity. } apply level_proj_equiv in RL1, RL2. subst; ss. }
    { unfold level_proj_rel in RL1, RL2. des; subst; ss; rewrite_lord; ss; i.
      { specialize (RL5 a). specialize (RL3 a). des; ss.
        { rewrite RL0. rewrite RL1. apply H1; auto. }
        { rewrite <- Heq in RL3; ss. }
        { rewrite RL5 in Heq; ss. }
        { rewrite RL3. apply level_bot_min. }
      }
      { depdes RL2. specialize (RL5 a). specialize (RL3 a). des; ss.
        { rewrite RL0. rewrite RL1. apply H1; auto. }
        { rewrite <- Heq in RL3; ss. }
        { clear RL3. rewrite RL5 in Heq; ss. }
        { assert (a'0 = a'). { clear RL3. rewrite <- Heq0 in Heq. depdes Heq; ss. } subst.
          rewrite RL3, RL5. assert (Heq = Heq0) by apply UIP. rewrite H. reflexivity. }
      }
    }
    { unfold level_proj_rel in RL1, RL2. des; subst; ss; rewrite_lord; ss; i.
      { specialize (RL5 a). specialize (RL3 a). des; ss.
        { rewrite RL0. apply level_bot_min. }
        { rewrite <- Heq in RL3; ss. }
        { rewrite RL5 in Heq; ss. }
        { rewrite RL3. apply level_bot_min. }
      }
      { depdes RL2. specialize (RL5 a). specialize (RL3 a). des; ss.
        { rewrite RL0. rewrite RL1. apply level_bot_min. }
        { rewrite <- Heq in RL3; ss. }
        { clear RL3. rewrite RL5 in Heq; ss. }
        { assert (a'0 = a'). { clear RL3. rewrite <- Heq0 in Heq. depdes Heq; ss. } subst.
          rewrite RL3, RL5. assert (Heq = Heq0) by apply UIP. rewrite H. reflexivity. }
      }
    }
    { unfold level_proj_rel in RL1, RL2. des; subst; ss; rewrite_lord; ss; i.
      { specialize (RL5 a). specialize (RL3 a). des; ss.
        { rewrite RL0, RL1. apply H1; auto. }
        { rewrite <- Heq in RL3; ss. }
        { rewrite RL5 in Heq; ss. }
        { rewrite RL3. apply level_bot_min. }
      }
      { depdes RL2. specialize (RL5 a). specialize (RL3 a). des; ss.
        { rewrite RL0. rewrite RL1. apply H1; auto. }
        { rewrite <- Heq in RL3; ss. }
        { clear RL3. rewrite RL5 in Heq; ss. }
        { assert (a'0 = a'). { clear RL3. rewrite <- Heq0 in Heq. depdes Heq; ss. } subst.
          rewrite RL3, RL5. assert (Heq = Heq0) by apply UIP. rewrite H. reflexivity. }
      }
    }
  }
  induction FSACC.
  - apply level_proj_equiv in EQ. unfold level_proj_rel in EQ.
    des; subst; ss; des_ifs.
    + right. eexists. split; try reflexivity. right. eexists. split; try reflexivity. i.
      specialize (EQ1 a). des; ss. { rewrite EQ0. reflexivity. } rewrite EQ1. apply level_bot_min.
    + left. split; try reflexivity. right. eexists. split; try reflexivity. i.
      specialize (EQ1 a). des; ss. { rewrite EQ0. reflexivity. } rewrite EQ1. apply level_bot_min.
    + right. eexists. split; try reflexivity. right. eexists. split; try reflexivity. i.
      specialize (EQ1 a). des; ss. { rewrite EQ0. reflexivity. } rewrite <- Heq0 in Heq; ss.
    + left. split; try reflexivity. right. eexists. split; try reflexivity. i.
      specialize (EQ1 a). des; ss. { rewrite EQ0. reflexivity. } rewrite <- Heq0 in Heq; ss.
  - des; subst; ss.
    + left. split; try reflexivity. destruct x; eauto.
      right. eexists. split; try reflexivity. i. rewrite_lord in CMP; ss.
    + left. split; try reflexivity. destruct x; eauto.
      right. eexists. split; try reflexivity. i. rewrite_lord in CMP; ss.
      specialize (CMP a). etransitivity; eauto.
    + right. eexists. split; try reflexivity. destruct x; eauto.
      right. eexists. split; try reflexivity. i. rewrite_lord in CMP; ss.
      specialize (CMP a). etransitivity; eauto. apply level_bot_min.
    + right. eexists. split; try reflexivity. destruct x; eauto.
      right. eexists. split; try reflexivity. i. rewrite_lord in CMP; ss.
      specialize (CMP a). etransitivity; eauto.
  - destruct l1; eauto.
    right. eexists. split; try reflexivity. right. eexists. split; try reflexivity.
  - destruct l1.
    + right. eexists. split; try reflexivity. destruct x; eauto.
      right. eexists. split; try reflexivity. i.
      pose proof (hpord_maximization dependent_unique_choice classic (
        (Some (fun a => match (kl a) with | Some _ => hlevel_top | None => level_to_hlevel (l a) end)) : hlevel (A [|->>] C)
        )) as MN.
      destruct MN as [mn MN]. destruct MN as [MN0 MN1].
      specialize (BD mn).
      hexploit BD.
      { i. apply MN1. rewrite_hlord; ss. clear dependent mn.
        specialize (H _ Pr_x). des; des_ifs; ss.
        i. depdes Heq0. des_ifs.
        { apply hlevel_top_max. }
        apply lord_hlord. auto. }
      i.
      match goal with
      | H1 : ?x <hl= mn, H2 : mn <hl= ?y |- _ =>
        assert (x <hl= y) by (etransitivity; eauto)
      end.
      clear dependent mn.
      rewrite_hlord in H1; ss. specialize (H1 a). des_ifs.
      apply lord_hlord; auto.
    + left. split; try reflexivity. destruct x; eauto.
      right. eexists. split; try reflexivity. i.
      pose proof (hpord_maximization dependent_unique_choice classic (
        (Some (fun a => match (kl a) with | Some _ => hlevel_top | None => hlevel_bot end)) : hlevel (A [|->>] C)
        )) as MN.
      destruct MN as [mn MN]. destruct MN as [MN0 MN1].
      specialize (BD mn).
      hexploit BD.
      { i. apply MN1. rewrite_hlord; ss. clear dependent mn.
        specialize (H _ Pr_x). des; des_ifs; ss.
        i. depdes Heq0. des_ifs.
        { apply hlevel_top_max. }
        rewrite hlevel_bot_level_bot. apply lord_hlord. auto. }
      i.
      match goal with
      | H1 : ?x <hl= mn, H2 : mn <hl= ?y |- _ =>
        assert (x <hl= y) by (etransitivity; eauto)
      end.
      clear dependent mn.
      rewrite_hlord in H1; ss. specialize (H1 a). des_ifs.
      rewrite hlevel_bot_level_bot in H1. apply lord_hlord; auto.
Qed.

Lemma fSAcc_trans {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (R : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a')))))
  (l1 l2 l3 : level (A [|->>] C))
  (FSACC1 : fSAcc pi kl pi_kl R l1 l2) (FSACC2 : fSAcc pi kl pi_kl R l2 l3) :
  fSAcc pi kl pi_kl R l1 l3.
Proof.
  depgen l1. induction FSACC2; i.
  - subst. eapply _fsacc_cmp. instantiate (1 := level_proj pi kl pi_kl xp l1).
    { eapply fSAcc_proj; eauto. }
    eapply _fsacc_acc; eauto.
  - subst. eapply _fsacc_cmp; eauto.
  - auto.
  - subst. eapply _fsacc_collective; eauto.
Qed.

Lemma fSAcc_antitone {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (p1 p2 : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a')))))
  (LE : p1 =R> p2)
  l1 l2 (FSACC : fSAcc pi kl pi_kl p2 l1 l2) :
  fSAcc pi kl pi_kl p1 l1 l2.
Proof.
  induction FSACC.
  - eapply _fsacc_acc; eauto.
  - eapply _fsacc_cmp; eauto.
  - apply _fsacc_base.
  - eapply _fsacc_collective; eauto.
Qed.

Definition option_indomain {A A' : Type}
  (f : A -> option A') : A -> Prop :=
  fun a => exists a', f a = Some a'.
Lemma option_indomain_some {A : Type} :
  forall a, @option_indomain A A Some a.
Proof.
  i. unfold option_indomain. eauto.
Qed.

Definition fSAcc_nats_0 {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (K : A -> Prop)
  (p : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a'))))) : Prop :=
  fSAcc pi kl pi_kl p
      (level_ifel K (fun _ => level_each 0) (fun _ => level_bot))
      (level_ifel (fun a => K a \/ option_indomain kl a) (fun _ => level_each 0) (fun _ => level_bot)).
Definition fSAcc_nats_S {A A' : Type} {C : A -> CTT} (n : nat)
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (K : A -> Prop)
  (p : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a'))))) : Prop :=
  fSAcc pi kl pi_kl p
      (level_ifel K (fun _ => level_each (S n)) (fun _ => level_each n))
      (level_ifel (fun a => K a \/ option_indomain kl a) (fun _ => level_each (S n)) (fun _ => level_each n)).
(* fSAcc_nats for modularity *)
Definition fSAcc_nats {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (K : A -> Prop)
  (p : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a'))))) : Prop :=
  fSAcc_nats_0 pi kl pi_kl K p /\ forall n, fSAcc_nats_S n pi kl pi_kl K p.

Lemma fSAcc_nats_antitone {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (K : A -> Prop)
  (p1 p2 : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a')))))
  (LE : p1 =R> p2)
  (FSACC : fSAcc_nats pi kl pi_kl K p2) :
  fSAcc_nats pi kl pi_kl K p1.
Proof.
  unfold fSAcc_nats, fSAcc_nats_0, fSAcc_nats_S in *. des. split; i.
  - clear FSACC0. eapply fSAcc_antitone; eauto.
  - clear FSACC. specialize (FSACC0 n). eapply fSAcc_antitone; eauto.
Qed.
Lemma fSAcc_nats_replace {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl1 kl2 : A -> option A')
  (pi_kl1 : forall (a : A) (a' : A') (EQ : Some a' = kl1 a), pi a' = a)
  (pi_kl2 : forall (a : A) (a' : A') (EQ : Some a' = kl2 a), pi a' = a)
  (K1 K2 : A -> Prop)
  (p : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a')))))
  (EQ_kl : kl1 = kl2)
  (EQ_K : forall a, K1 a <-> K2 a)
  (FSACC : fSAcc_nats pi kl1 pi_kl1 K1 p) :
  fSAcc_nats pi kl2 pi_kl2 K2 p.
Proof.
  subst.
  unfold fSAcc_nats, fSAcc_nats_0, fSAcc_nats_S in *. des. split; i.
  - clear FSACC0. eapply fSAcc_pi_kl. instantiate (1 := pi_kl1).
    eapply fSAcc_trans. eapply fSAcc_trans. 2 : apply FSACC.
    + eapply _fsacc_cmp; [|apply _fsacc_base].
      unfold level_ifel. rewrite_lord; ss. i. des_ifs; try reflexivity; exfalso; apply n; apply EQ_K; auto.
    + eapply _fsacc_cmp; [|apply _fsacc_base].
      unfold level_ifel. rewrite_lord; ss. i. des_ifs; try reflexivity; exfalso; apply n; des; eauto; left; apply EQ_K; auto.
  - clear FSACC. specialize (FSACC0 n). eapply fSAcc_pi_kl. instantiate (1 := pi_kl1).
    eapply fSAcc_trans. eapply fSAcc_trans. 2 : apply FSACC0.
    + eapply _fsacc_cmp; [|apply _fsacc_base].
      unfold level_ifel. rewrite_lord; ss. i. des_ifs; try reflexivity; exfalso; apply n0; apply EQ_K; auto.
    + eapply _fsacc_cmp; [|apply _fsacc_base].
      unfold level_ifel. rewrite_lord; ss. i. des_ifs; try reflexivity; exfalso; apply n0; des; eauto; left; apply EQ_K; auto.
Qed.

Definition pi_kl_lefter {A A' : Type} {L R : A' -> Type}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (k : forall a, L a + R a)
  : forall (a : A) (a'l : {a' : A' & L a'})
    (EQ : Some a'l = match kl a with
      | Some a' => match k a' with
        | inl l => Some (existT _ a' l)
        | inr _ => None
      end
      | None => None
    end), pi (projT1 a'l) = a.
Proof.
  i. destruct a'l. des_ifs. depdes H0. apply pi_kl. ss.
Defined. (* Change to Qed if no problem *)
Definition pi_kl_righter {A A' : Type} {L R : A' -> Type}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (k : forall a, L a + R a)
  : forall (a : A) (a'r : {a' : A' & R a'})
    (EQ : Some a'r = match kl a with
      | Some a' => match k a' with
        | inr r => Some (existT _ a' r)
        | inl _ => None
      end
      | None => None
    end), pi (projT1 a'r) = a.
Proof.
  i. destruct a'r. des_ifs. depdes H0. apply pi_kl. ss.
Defined. (* Change to Qed if no problem *)

Lemma fSAcc_nats_cmatch_pre_0 {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (k : forall a, L a + R a)
  (K : A -> Prop)
  (p1 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & L a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  (p2 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & R a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  (w1 : forall (a : A) (a'l : {a' : A' & L a'})
    (EQ : Some a'l = match kl a with
      | Some a' => match k a' with
        | inl l => Some (existT _ a' l)
        | inr _ => None
      end
      | None => None
    end), pi (projT1 a'l) = a)
  (w2 : forall (a : A) (a'r : {a' : A' & R a'})
    (EQ : Some a'r = match kl a with
      | Some a' => match k a' with
        | inr r => Some (existT _ a' r)
        | inl _ => None
      end
      | None => None
    end), pi (projT1 a'r) = a)
  (FSACC1 : fSAcc_nats_0
    (fun a'l => pi (projT1 a'l))
    (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => Some (existT _ a' l) | inr r => None end end)
    w1 K p1)
  (FSACC2 : fSAcc_nats_0
    (fun a'l => pi (projT1 a'l))
    (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => None | inr r => Some (existT _ a' r) end end)
    w2 (fun a => K a \/ option_indomain (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => Some (existT _ a' l) | inr r => None end end) a) p2) :
  fSAcc_nats_0 pi kl pi_kl K (productivity_cmatch' pi k p1 p2).
Proof.
  unfold fSAcc_nats_0 in *.
  eapply (fSAcc_trans _ _ _ _ _ (level_ifel (fun a => K a \/ option_indomain (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => Some (existT _ a' l) | inr r => None end end) a) (fun _ => level_each 0) (fun _ => level_bot))).
  - clear FSACC2.
    match type of FSACC1 with
    | fSAcc _ _ _ _ ?l1' ?l2' => remember l1' as l1; remember l2' as l2
    end.
    match goal with
    | |- fSAcc _ _ _ _ ?l1' ?l2' => remember l1' as l3; remember l2' as l4
    end.
    assert (l1 = l3) by (subst; ss).
    assert (l2 = l4) by (subst; ss).
    clear Heql1 Heql2 Heql3 Heql4.
    subst.
    induction FSACC1.
    + eapply _fsacc_collective.
      instantiate (1 := (fun l => l = level_proj pi kl pi_kl (match xp with | None => None | Some xpf => Some (fun a' => match k a' with | inl l => xpf (existT _ a' l) | inr _ => level_bot end) end) l3 \/ l = l3)).
      2 : { i. pose proof (BDD l3). specialize (BDD (level_proj pi kl pi_kl (match xp with | None => None | Some xpf => Some (fun a' => match k a' with | inl l => xpf (existT _ a' l) | inr _ => level_bot end) end) l3)). ss.
        hexploit BDD. { eauto. } i. clear BDD.
        hexploit H0. { eauto. } i. clear H0.
        unfold option_map in H1, H2.
        des_ifs; i.
        { unfold option_map in Heq. des_ifs. symmetry in Heq1, Heq0. apply level_proj_equiv in Heq1, Heq0.
          unfold level_proj_rel in Heq1, Heq0. des; ss. depdes Heq0 Heq2. specialize (Heq5 a). specialize (Heq3 a).
          des; ss; des_ifs; try solve [clear Heq3; rewrite Heq5 in Heq; ss].
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { specialize (H1 a). specialize (H2 a). destruct a'. ss.
            assert (x = a'0). { clear Heq3. rewrite <- Heq0 in Heq. depdes Heq. rewrite Heq1 in x. ss. depdes x. ss. } subst.
            assert (l0 = l1). { clear Heq3. rewrite <- Heq0 in Heq. depdes Heq. rewrite Heq1 in x. ss. depdes x. ss. } subst.
            assert (f'0 a = f' a). { rewrite Heq3, Heq5. f_equal. apply UIP. }
            rewrite <- H0. apply hpord_hlord; auto. }
          { clear Heq3. rewrite <- Heq0 in Heq. rewrite Heq1 in Heq. ss. }
        }
        { unfold option_map in Heq. des_ifs. symmetry in Heq1, Heq0. apply level_proj_equiv in Heq1, Heq0.
          unfold level_proj_rel in Heq1, Heq0. des; ss. depdes Heq0 Heq2. specialize (Heq5 a). specialize (Heq3 a).
          des; ss; des_ifs.
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { specialize (H1 a). specialize (H2 a). rewrite Heq3. rewrite <- hlevel_bot_level_bot. apply hlevel_bot_min. }
        }
        { unfold option_map in Heq. des_ifs. symmetry in Heq1, Heq2. apply level_proj_equiv in Heq1, Heq2.
          unfold level_proj_rel in Heq1, Heq2. des; ss. depdes Heq1 Heq3. specialize (Heq6 a). specialize (Heq4 a).
          des; ss; des_ifs; try solve [clear Heq4; rewrite Heq6 in Heq; ss];
          try solve [rewrite Heq0; rewrite <- hlevel_bot_level_bot; apply hlevel_bot_min].
          { specialize (H1 a). destruct a'. ss.
            assert (x = a'0). { clear Heq4. rewrite <- Heq0 in Heq. depdes Heq. rewrite Heq1 in x. ss. depdes x. ss. } subst.
            assert (l0 = l). { clear Heq4. rewrite <- Heq0 in Heq. depdes Heq. rewrite Heq1 in x. ss. depdes x. ss. } subst.
            assert (f'0 a = f' a). { rewrite Heq4, Heq6. f_equal. apply UIP. }
            rewrite <- H0. apply hpord_hlord; auto. }
          { clear Heq4. rewrite <- Heq0 in Heq. rewrite Heq1 in Heq. ss. }
        }
        { unfold option_map in Heq. des_ifs. symmetry in Heq1, Heq2. apply level_proj_equiv in Heq1, Heq2.
          unfold level_proj_rel in Heq1, Heq2. des; ss. depdes Heq3. specialize (Heq6 a). specialize (Heq4 a).
          des; ss; des_ifs; try solve [rewrite Heq3; rewrite <- hlevel_bot_level_bot; apply hlevel_bot_min].
          { rewrite Heq4; rewrite <- hlevel_bot_level_bot; apply hlevel_bot_min. }
        }
      }
      i. ss. destruct Pr_x.
      2 : { subst. apply _fsacc_base. }
      des; ss. { subst. eapply _fsacc_cmp; [|apply _fsacc_base]. apply level_proj_bot. }
      rewrite H0. eapply _fsacc_acc; try reflexivity.
      i. unfold productivity_cmatch' in R_x. des; des_ifs; ss.
      * apply H.
        match type of R_x with | _ _ (Some ?a) => enough (a = xpf) end. { rewrite <- H0. ss. }
        extensionality a'l. destruct a'l. des_ifs. ss.
        specialize (EFF0 (existT _ x l)).
        hexploit EFF0.
        { ii. des. des_ifs. depdes H0. ss. } ss.
      * exfalso. apply R_x0. rewrite_lord; ss. i. destruct a.
        des_ifs; reflexivity.
      * des_ifs. right. eexists. split; try reflexivity. i. ss. des_ifs.
        specialize (EFF0 (existT _ a' l)).
        hexploit EFF0.
        { ii. des; des_ifs. depdes H0. apply NEX. eauto. } ss.
    + eapply _fsacc_cmp; eauto.
    + apply _fsacc_base.
    + eapply _fsacc_collective; eauto.
  - clear FSACC1.
    match type of FSACC2 with
    | fSAcc _ _ _ _ ?l1' ?l2' => remember l1' as l1; remember l2' as l2
    end.
    match goal with
    | |- fSAcc _ _ _ _ ?l1' ?l2' => remember l1' as l3; remember l2' as l4
    end.
    assert (l1 = l3) by (subst; ss).
    assert (l2 = l4).
    { subst. unfold level_ifel. f_equal. extensionality a. des_ifs; exfalso.
      { apply n. des; ss; eauto; unfold option_indomain in o; des; des_ifs; unfold option_indomain; right; eauto. }
      { apply n. des; ss; eauto; unfold option_indomain in o; des; des_ifs; unfold option_indomain.
        rewrite o. remember (k a'). destruct s; eauto. }
    }
    clear Heql1 Heql2 Heql3 Heql4.
    subst.
    induction FSACC2.
    + eapply _fsacc_collective.
      instantiate (1 := (fun l => l = level_proj pi kl pi_kl (match xp with | None => None | Some xpf => Some (fun a' => match k a' with | inr r => xpf (existT _ a' r) | inl _ => level_bot end) end) l3 \/ l = l3)).
      2 : { i. pose proof (BDD l3). specialize (BDD (level_proj pi kl pi_kl (match xp with | None => None | Some xpf => Some (fun a' => match k a' with | inr r => xpf (existT _ a' r) | inl _ => level_bot end) end) l3)). ss.
        hexploit BDD. { eauto. } i. clear BDD.
        hexploit H0. { eauto. } i. clear H0.
        unfold option_map in H1, H2.
        des_ifs; i.
        { unfold option_map in Heq. des_ifs. symmetry in Heq1, Heq0. apply level_proj_equiv in Heq1, Heq0.
          unfold level_proj_rel in Heq1, Heq0. des; ss. depdes Heq0 Heq2. specialize (Heq5 a). specialize (Heq3 a).
          des; ss; des_ifs; try solve [clear Heq3; rewrite Heq5 in Heq; ss].
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { clear Heq3. rewrite <- Heq0 in Heq. rewrite Heq1 in Heq. ss. }
          { specialize (H1 a). specialize (H2 a). destruct a'. ss.
            assert (x = a'0). { clear Heq3. rewrite <- Heq0 in Heq. depdes Heq. rewrite Heq1 in x. ss. depdes x. ss. } subst.
            assert (r0 = r). { clear Heq3. rewrite <- Heq0 in Heq. depdes Heq. rewrite Heq1 in x. ss. depdes x. ss. } subst.
            assert (f'0 a = f' a). { rewrite Heq3, Heq5. f_equal. apply UIP. }
            rewrite <- H0. apply hpord_hlord; auto. }
        }
        { unfold option_map in Heq. des_ifs. symmetry in Heq1, Heq0. apply level_proj_equiv in Heq1, Heq0.
          unfold level_proj_rel in Heq1, Heq0. des; ss. depdes Heq0 Heq2. specialize (Heq5 a). specialize (Heq3 a).
          des; ss; des_ifs.
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { specialize (H1 a). specialize (H2 a). rewrite Heq3. rewrite <- hlevel_bot_level_bot. apply hlevel_bot_min. }
        }
        { unfold option_map in Heq. des_ifs. symmetry in Heq1, Heq2. apply level_proj_equiv in Heq1, Heq2.
          unfold level_proj_rel in Heq1, Heq2. des; ss. depdes Heq1 Heq3. specialize (Heq6 a). specialize (Heq4 a).
          des; ss; des_ifs; try solve [clear Heq4; rewrite Heq6 in Heq; ss];
          try solve [rewrite Heq0; rewrite <- hlevel_bot_level_bot; apply hlevel_bot_min].
          { clear Heq4. rewrite <- Heq0 in Heq. rewrite Heq1 in Heq. ss. }
          { specialize (H1 a). destruct a'. ss.
            assert (x = a'0). { clear Heq4. rewrite <- Heq0 in Heq. depdes Heq. rewrite Heq1 in x. ss. depdes x. ss. } subst.
            assert (r0 = r). { clear Heq4. rewrite <- Heq0 in Heq. depdes Heq. rewrite Heq1 in x. ss. depdes x. ss. } subst.
            assert (f'0 a = f' a). { rewrite Heq4, Heq6. f_equal. apply UIP. }
            rewrite <- H0. apply hpord_hlord; auto. }
        }
        { unfold option_map in Heq. des_ifs. symmetry in Heq1, Heq2. apply level_proj_equiv in Heq1, Heq2.
          unfold level_proj_rel in Heq1, Heq2. des; ss. depdes Heq3. specialize (Heq6 a). specialize (Heq4 a).
          des; ss; des_ifs; try solve [rewrite Heq3; rewrite <- hlevel_bot_level_bot; apply hlevel_bot_min].
          { rewrite Heq4; rewrite <- hlevel_bot_level_bot; apply hlevel_bot_min. }
        }
      }
      i. ss. destruct Pr_x.
      2 : { subst. apply _fsacc_base. }
      des; ss. { subst. eapply _fsacc_cmp; [|apply _fsacc_base]. apply level_proj_bot. }
      rewrite H0. eapply _fsacc_acc; try reflexivity.
      i. unfold productivity_cmatch' in R_x. des; des_ifs; ss.
      * exfalso. apply R_x0. rewrite_lord; ss. i. destruct a.
        des_ifs; reflexivity.
      * apply H.
        match type of R_x with | _ _ (Some ?a) => enough (a = xpf) end. { rewrite <- H0. ss. }
        extensionality a'l. destruct a'l. des_ifs. ss.
        specialize (EFF0 (existT _ x r)).
        hexploit EFF0.
        { ii. des. des_ifs. depdes H0. ss. } ss.
      * des_ifs. right. eexists. split; try reflexivity. i. ss. des_ifs.
        specialize (EFF0 (existT _ a' r)).
        hexploit EFF0.
        { ii. des; des_ifs. depdes H0. apply NEX. eauto. } ss.
    + eapply _fsacc_cmp; eauto.
    + apply _fsacc_base.
    + eapply _fsacc_collective; eauto.
Qed.
Lemma fSAcc_nats_cmatch_pre_S {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (k : forall a, L a + R a)
  (K : A -> Prop)
  (p1 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & L a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  (p2 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & R a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  (w1 : forall (a : A) (a'l : {a' : A' & L a'})
    (EQ : Some a'l = match kl a with
      | Some a' => match k a' with
        | inl l => Some (existT _ a' l)
        | inr _ => None
      end
      | None => None
    end), pi (projT1 a'l) = a)
  (w2 : forall (a : A) (a'r : {a' : A' & R a'})
    (EQ : Some a'r = match kl a with
      | Some a' => match k a' with
        | inr r => Some (existT _ a' r)
        | inl _ => None
      end
      | None => None
    end), pi (projT1 a'r) = a)
  (n : nat)
  (FSACC1 : fSAcc_nats_S n
    (fun a'l => pi (projT1 a'l))
    (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => Some (existT _ a' l) | inr r => None end end)
    w1 K p1)
  (FSACC2 : fSAcc_nats_S n
    (fun a'l => pi (projT1 a'l))
    (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => None | inr r => Some (existT _ a' r) end end)
    w2 (fun a => K a \/ option_indomain (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => Some (existT _ a' l) | inr r => None end end) a) p2) :
  fSAcc_nats_S n pi kl pi_kl K (productivity_cmatch' pi k p1 p2).
Proof.
  unfold fSAcc_nats_S in *. i.
  eapply (fSAcc_trans _ _ _ _ _ (level_ifel (fun a => K a \/ option_indomain (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => Some (existT _ a' l) | inr r => None end end) a) (fun _ => level_each (S n)) (fun _ => level_each n))).
  - clear FSACC2.
    match type of FSACC1 with
    | fSAcc _ _ _ _ ?l1' ?l2' => remember l1' as l1; remember l2' as l2
    end.
    match goal with
    | |- fSAcc _ _ _ _ ?l1' ?l2' => remember l1' as l3; remember l2' as l4
    end.
    assert (l1 = l3) by (subst; ss).
    assert (l2 = l4) by (subst; ss).
    clear Heql1 Heql2 Heql3 Heql4 n.
    subst.
    induction FSACC1.
    + eapply _fsacc_collective.
      instantiate (1 := (fun l => l = level_proj pi kl pi_kl (match xp with | None => None | Some xpf => Some (fun a' => match k a' with | inl l => xpf (existT _ a' l) | inr _ => level_bot end) end) l3 \/ l = l3)).
      2 : { i. pose proof (BDD l3). specialize (BDD (level_proj pi kl pi_kl (match xp with | None => None | Some xpf => Some (fun a' => match k a' with | inl l => xpf (existT _ a' l) | inr _ => level_bot end) end) l3)). ss.
        hexploit BDD. { eauto. } i. clear BDD.
        hexploit H0. { eauto. } i. clear H0.
        unfold option_map in H1, H2.
        des_ifs; i.
        { unfold option_map in Heq. des_ifs. symmetry in Heq1, Heq0. apply level_proj_equiv in Heq1, Heq0.
          unfold level_proj_rel in Heq1, Heq0. des; ss. depdes Heq0 Heq2. specialize (Heq5 a). specialize (Heq3 a).
          des; ss; des_ifs; try solve [clear Heq3; rewrite Heq5 in Heq; ss].
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { specialize (H1 a). specialize (H2 a). destruct a'. ss.
            assert (x = a'0). { clear Heq3. rewrite <- Heq0 in Heq. depdes Heq. rewrite Heq1 in x. ss. depdes x. ss. } subst.
            assert (l0 = l1). { clear Heq3. rewrite <- Heq0 in Heq. depdes Heq. rewrite Heq1 in x. ss. depdes x. ss. } subst.
            assert (f'0 a = f' a). { rewrite Heq3, Heq5. f_equal. apply UIP. }
            rewrite <- H0. apply hpord_hlord; auto. }
          { clear Heq3. rewrite <- Heq0 in Heq. rewrite Heq1 in Heq. ss. }
        }
        { unfold option_map in Heq. des_ifs. symmetry in Heq1, Heq0. apply level_proj_equiv in Heq1, Heq0.
          unfold level_proj_rel in Heq1, Heq0. des; ss. depdes Heq0 Heq2. specialize (Heq5 a). specialize (Heq3 a).
          des; ss; des_ifs.
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { specialize (H1 a). specialize (H2 a). rewrite Heq3. rewrite <- hlevel_bot_level_bot. apply hlevel_bot_min. }
        }
        { unfold option_map in Heq. des_ifs. symmetry in Heq1, Heq2. apply level_proj_equiv in Heq1, Heq2.
          unfold level_proj_rel in Heq1, Heq2. des; ss. depdes Heq1 Heq3. specialize (Heq6 a). specialize (Heq4 a).
          des; ss; des_ifs; try solve [clear Heq4; rewrite Heq6 in Heq; ss];
          try solve [rewrite Heq0; rewrite <- hlevel_bot_level_bot; apply hlevel_bot_min].
          { specialize (H1 a). destruct a'. ss.
            assert (x = a'0). { clear Heq4. rewrite <- Heq0 in Heq. depdes Heq. rewrite Heq1 in x. ss. depdes x. ss. } subst.
            assert (l0 = l). { clear Heq4. rewrite <- Heq0 in Heq. depdes Heq. rewrite Heq1 in x. ss. depdes x. ss. } subst.
            assert (f'0 a = f' a). { rewrite Heq4, Heq6. f_equal. apply UIP. }
            rewrite <- H0. apply hpord_hlord; auto. }
          { clear Heq4. rewrite <- Heq0 in Heq. rewrite Heq1 in Heq. ss. }
        }
        { unfold option_map in Heq. des_ifs. symmetry in Heq1, Heq2. apply level_proj_equiv in Heq1, Heq2.
          unfold level_proj_rel in Heq1, Heq2. des; ss. depdes Heq3. specialize (Heq6 a). specialize (Heq4 a).
          des; ss; des_ifs; try solve [rewrite Heq3; rewrite <- hlevel_bot_level_bot; apply hlevel_bot_min].
          { rewrite Heq4; rewrite <- hlevel_bot_level_bot; apply hlevel_bot_min. }
        }
      }
      i. ss. destruct Pr_x.
      2 : { subst. apply _fsacc_base. }
      des; ss. { subst. eapply _fsacc_cmp; [|apply _fsacc_base]. apply level_proj_bot. }
      rewrite H0. eapply _fsacc_acc; try reflexivity.
      i. unfold productivity_cmatch' in R_x. des; des_ifs; ss.
      * apply H.
        match type of R_x with | _ _ (Some ?a) => enough (a = xpf) end. { rewrite <- H0. ss. }
        extensionality a'l. destruct a'l. des_ifs. ss.
        specialize (EFF0 (existT _ x l)).
        hexploit EFF0.
        { ii. des. des_ifs. depdes H0. ss. } ss.
      * exfalso. apply R_x0. rewrite_lord; ss. i. destruct a.
        des_ifs; reflexivity.
      * des_ifs. right. eexists. split; try reflexivity. i. ss. des_ifs.
        specialize (EFF0 (existT _ a' l)).
        hexploit EFF0.
        { ii. des; des_ifs. depdes H0. apply NEX. eauto. } ss.
    + eapply _fsacc_cmp; eauto.
    + apply _fsacc_base.
    + eapply _fsacc_collective; eauto.
  - clear FSACC1.
    match type of FSACC2 with
    | fSAcc _ _ _ _ ?l1' ?l2' => remember l1' as l1; remember l2' as l2
    end.
    match goal with
    | |- fSAcc _ _ _ _ ?l1' ?l2' => remember l1' as l3; remember l2' as l4
    end.
    assert (l1 = l3) by (subst; ss).
    assert (l2 = l4).
    { subst. unfold level_ifel. f_equal. extensionality a. des_ifs; exfalso.
      { apply n0. des; ss; eauto; unfold option_indomain in o; des; des_ifs; unfold option_indomain; right; eauto. }
      { apply n0. des; ss; eauto; unfold option_indomain in o; des; des_ifs; unfold option_indomain.
        rewrite o. remember (k a'). destruct s; eauto. }
    }
    clear Heql1 Heql2 Heql3 Heql4 n.
    subst.
    induction FSACC2.
    + eapply _fsacc_collective.
      instantiate (1 := (fun l => l = level_proj pi kl pi_kl (match xp with | None => None | Some xpf => Some (fun a' => match k a' with | inr r => xpf (existT _ a' r) | inl _ => level_bot end) end) l3 \/ l = l3)).
      2 : { i. pose proof (BDD l3). specialize (BDD (level_proj pi kl pi_kl (match xp with | None => None | Some xpf => Some (fun a' => match k a' with | inr r => xpf (existT _ a' r) | inl _ => level_bot end) end) l3)). ss.
        hexploit BDD. { eauto. } i. clear BDD.
        hexploit H0. { eauto. } i. clear H0.
        unfold option_map in H1, H2.
        des_ifs; i.
        { unfold option_map in Heq. des_ifs. symmetry in Heq1, Heq0. apply level_proj_equiv in Heq1, Heq0.
          unfold level_proj_rel in Heq1, Heq0. des; ss. depdes Heq0 Heq2. specialize (Heq5 a). specialize (Heq3 a).
          des; ss; des_ifs; try solve [clear Heq3; rewrite Heq5 in Heq; ss].
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { clear Heq3. rewrite <- Heq0 in Heq. rewrite Heq1 in Heq. ss. }
          { specialize (H1 a). specialize (H2 a). destruct a'. ss.
            assert (x = a'0). { clear Heq3. rewrite <- Heq0 in Heq. depdes Heq. rewrite Heq1 in x. ss. depdes x. ss. } subst.
            assert (r0 = r). { clear Heq3. rewrite <- Heq0 in Heq. depdes Heq. rewrite Heq1 in x. ss. depdes x. ss. } subst.
            assert (f'0 a = f' a). { rewrite Heq3, Heq5. f_equal. apply UIP. }
            rewrite <- H0. apply hpord_hlord; auto. }
        }
        { unfold option_map in Heq. des_ifs. symmetry in Heq1, Heq0. apply level_proj_equiv in Heq1, Heq0.
          unfold level_proj_rel in Heq1, Heq0. des; ss. depdes Heq0 Heq2. specialize (Heq5 a). specialize (Heq3 a).
          des; ss; des_ifs.
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { specialize (H1 a). specialize (H2 a). rewrite Heq0. apply hpord_hlord; auto. }
          { specialize (H1 a). specialize (H2 a). rewrite Heq3. rewrite <- hlevel_bot_level_bot. apply hlevel_bot_min. }
        }
        { unfold option_map in Heq. des_ifs. symmetry in Heq1, Heq2. apply level_proj_equiv in Heq1, Heq2.
          unfold level_proj_rel in Heq1, Heq2. des; ss. depdes Heq1 Heq3. specialize (Heq6 a). specialize (Heq4 a).
          des; ss; des_ifs; try solve [clear Heq4; rewrite Heq6 in Heq; ss];
          try solve [rewrite Heq0; rewrite <- hlevel_bot_level_bot; apply hlevel_bot_min].
          { clear Heq4. rewrite <- Heq0 in Heq. rewrite Heq1 in Heq. ss. }
          { specialize (H1 a). destruct a'. ss.
            assert (x = a'0). { clear Heq4. rewrite <- Heq0 in Heq. depdes Heq. rewrite Heq1 in x. ss. depdes x. ss. } subst.
            assert (r0 = r). { clear Heq4. rewrite <- Heq0 in Heq. depdes Heq. rewrite Heq1 in x. ss. depdes x. ss. } subst.
            assert (f'0 a = f' a). { rewrite Heq4, Heq6. f_equal. apply UIP. }
            rewrite <- H0. apply hpord_hlord; auto. }
        }
        { unfold option_map in Heq. des_ifs. symmetry in Heq1, Heq2. apply level_proj_equiv in Heq1, Heq2.
          unfold level_proj_rel in Heq1, Heq2. des; ss. depdes Heq3. specialize (Heq6 a). specialize (Heq4 a).
          des; ss; des_ifs; try solve [rewrite Heq3; rewrite <- hlevel_bot_level_bot; apply hlevel_bot_min].
          { rewrite Heq4; rewrite <- hlevel_bot_level_bot; apply hlevel_bot_min. }
        }
      }
      i. ss. destruct Pr_x.
      2 : { subst. apply _fsacc_base. }
      des; ss. { subst. eapply _fsacc_cmp; [|apply _fsacc_base]. apply level_proj_bot. }
      rewrite H0. eapply _fsacc_acc; try reflexivity.
      i. unfold productivity_cmatch' in R_x. des; des_ifs; ss.
      * exfalso. apply R_x0. rewrite_lord; ss. i. destruct a.
        des_ifs; reflexivity.
      * apply H.
        match type of R_x with | _ _ (Some ?a) => enough (a = xpf) end. { rewrite <- H0. ss. }
        extensionality a'l. destruct a'l. des_ifs. ss.
        specialize (EFF0 (existT _ x r)).
        hexploit EFF0.
        { ii. des. des_ifs. depdes H0. ss. } ss.
      * des_ifs. right. eexists. split; try reflexivity. i. ss. des_ifs.
        specialize (EFF0 (existT _ a' r)).
        hexploit EFF0.
        { ii. des; des_ifs. depdes H0. apply NEX. eauto. } ss.
    + eapply _fsacc_cmp; eauto.
    + apply _fsacc_base.
    + eapply _fsacc_collective; eauto.
Qed.
Lemma fSAcc_nats_cmatch_lfirst_pre {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (k : forall a, L a + R a)
  (K : A -> Prop)
  (p1 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & L a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  (p2 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & R a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  (w1 : forall (a : A) (a'l : {a' : A' & L a'})
    (EQ : Some a'l = match kl a with
      | Some a' => match k a' with
        | inl l => Some (existT _ a' l)
        | inr _ => None
      end
      | None => None
    end), pi (projT1 a'l) = a)
  (w2 : forall (a : A) (a'r : {a' : A' & R a'})
    (EQ : Some a'r = match kl a with
      | Some a' => match k a' with
        | inr r => Some (existT _ a' r)
        | inl _ => None
      end
      | None => None
    end), pi (projT1 a'r) = a)
  (FSACC1 : fSAcc_nats
    (fun a'l => pi (projT1 a'l))
    (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => Some (existT _ a' l) | inr r => None end end)
    w1 K p1)
  (FSACC2 : fSAcc_nats
    (fun a'l => pi (projT1 a'l))
    (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => None | inr r => Some (existT _ a' r) end end)
    w2 (fun a => K a \/ option_indomain (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => Some (existT _ a' l) | inr r => None end end) a) p2) :
  fSAcc_nats pi kl pi_kl K (productivity_cmatch' pi k p1 p2).
Proof.
  unfold fSAcc_nats in *. split.
  - des; eapply fSAcc_nats_cmatch_pre_0; eauto.
  - i. des; eapply fSAcc_nats_cmatch_pre_S; eauto.
Qed.

Lemma fSAcc_nats_cmatch_rfirst_pre {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (k : forall a, L a + R a)
  (K : A -> Prop)
  (p1 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & L a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  (p2 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & R a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  (w1 : forall (a : A) (a'l : {a' : A' & L a'})
    (EQ : Some a'l = match kl a with
      | Some a' => match k a' with
        | inl l => Some (existT _ a' l)
        | inr _ => None
      end
      | None => None
    end), pi (projT1 a'l) = a)
  (w2 : forall (a : A) (a'r : {a' : A' & R a'})
    (EQ : Some a'r = match kl a with
      | Some a' => match k a' with
        | inr r => Some (existT _ a' r)
        | inl _ => None
      end
      | None => None
    end), pi (projT1 a'r) = a)
  (FSACC1 : fSAcc_nats
    (fun a'l => pi (projT1 a'l))
    (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => Some (existT _ a' l) | inr r => None end end)
    w1 (fun a => K a \/ option_indomain (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inr r => Some (existT _ a' r) | inl _ => None end end) a) p1)
  (FSACC2 : fSAcc_nats
    (fun a'l => pi (projT1 a'l))
    (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => None | inr r => Some (existT _ a' r) end end)
    w2 K p2) :
  fSAcc_nats pi kl pi_kl K (productivity_cmatch' pi k p1 p2).
Proof.
  enough (fSAcc_nats pi kl pi_kl K (productivity_cmatch' pi (fun a => match (k a) with | inl l => inr l | inr r => inl r end) p2 p1)).
  { eapply fSAcc_nats_antitone; eauto.
    apply productivity_cmatch_comm.
  }
  unshelve eapply fSAcc_nats_cmatch_lfirst_pre.
  { i. apply w2. des_ifs. }
  { i. apply w1. des_ifs. }
  - clear FSACC1.
    match goal with
    | |- fSAcc_nats _ _ ?w _ _ => remember w
    end.
    clear Heqe.
    eapply fSAcc_nats_replace; eauto.
    extensionality a. des_ifs.
  - clear FSACC2.
    match goal with
    | |- fSAcc_nats _ _ ?w _ _ => remember w
    end.
    clear Heqe.
    eapply fSAcc_nats_replace; eauto.
    + extensionality a. des_ifs.
    + split; i; ss; des; eauto; right; unfold option_indomain in *; des; exists a'; des_ifs.
Qed.

Lemma fSAcc_nats_cmatch_lfirst {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (k : forall a, L a + R a)
  (K : A -> Prop)
  (p1 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & L a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  (p2 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & R a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  (FSACC1 : fSAcc_nats
    (fun a'l => pi (projT1 a'l))
    (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => Some (existT _ a' l) | inr r => None end end)
    (pi_kl_lefter pi kl pi_kl k) K p1)
  (FSACC2 : fSAcc_nats
    (fun a'l => pi (projT1 a'l))
    (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => None | inr r => Some (existT _ a' r) end end)
    (pi_kl_righter pi kl pi_kl k) (fun a => K a \/ option_indomain (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => Some (existT _ a' l) | inr r => None end end) a) p2) :
  fSAcc_nats pi kl pi_kl K (productivity_cmatch pi k p1 p2).
Proof.
  assert (fSAcc_nats pi kl pi_kl K (productivity_cmatch' pi k p1 p2)).
  { eapply fSAcc_nats_cmatch_lfirst_pre; eauto. }
  eapply fSAcc_nats_antitone; eauto. apply productivity_cmatch_eq.
Qed.
Lemma fSAcc_nats_cmatch_rfirst {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (k : forall a, L a + R a)
  (K : A -> Prop)
  (p1 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & L a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  (p2 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & R a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  (FSACC1 : fSAcc_nats
    (fun a'l => pi (projT1 a'l))
    (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => Some (existT _ a' l) | inr r => None end end)
    (pi_kl_lefter pi kl pi_kl k) (fun a => K a \/ option_indomain (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inr r => Some (existT _ a' r) | inl _ => None end end) a) p1)
  (FSACC2 : fSAcc_nats
    (fun a'l => pi (projT1 a'l))
    (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => None | inr r => Some (existT _ a' r) end end)
    (pi_kl_righter pi kl pi_kl k) K p2) :
  fSAcc_nats pi kl pi_kl K (productivity_cmatch pi k p1 p2).
Proof.
  assert (fSAcc_nats pi kl pi_kl K (productivity_cmatch' pi k p1 p2)).
  { eapply fSAcc_nats_cmatch_rfirst_pre; eauto. }
  eapply fSAcc_nats_antitone; eauto. apply productivity_cmatch_eq.
Qed.

Lemma fSAcc_nats_fSAcc_prepre {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (ALLIN : forall a, option_indomain kl a)
  (p : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a')))))
  (FSACC : fSAcc_nats pi kl pi_kl (fun _ => False) p) :
  forall n, fSAcc pi kl pi_kl p level_bot (level_each n).
Proof.
  unfold fSAcc_nats, fSAcc_nats_0, fSAcc_nats_S in FSACC. des. induction n.
  - eapply fSAcc_trans. eapply fSAcc_trans. 2 : apply FSACC.
    + eapply _fsacc_cmp; [| apply _fsacc_base].
      unfold level_ifel. rewrite_lord; ss. i. des_ifs. reflexivity.
    + eapply _fsacc_cmp; [| apply _fsacc_base].
      unfold level_ifel. rewrite_lord; ss. i. des_ifs; try reflexivity.
      exfalso. apply n. eauto.
  - specialize (FSACC0 n).
    eapply fSAcc_trans. apply IHn. clear IHn.
    eapply fSAcc_trans. eapply fSAcc_trans. 2 : apply FSACC0.
    + eapply _fsacc_cmp; [| apply _fsacc_base].
      unfold level_ifel. rewrite_lord; ss. i. des_ifs. reflexivity.
    + eapply _fsacc_cmp; [| apply _fsacc_base].
      unfold level_ifel. rewrite_lord; ss. i. des_ifs; try reflexivity.
      exfalso. apply n0. eauto.
Qed.
Lemma fSAcc_nats_fSAcc_pre {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (ALLIN : forall a, option_indomain kl a)
  (p : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a')))))
  (FSACC : fSAcc_nats pi kl pi_kl (fun _ => False) p) :
  forall l, fSAcc pi kl pi_kl p level_bot l.
Proof.
  pose proof (fSAcc_nats_fSAcc_prepre pi kl pi_kl ALLIN p FSACC).
  i. eapply _fsacc_collective.
  instantiate (1 := fun l => exists n, l = level_each n).
  - i. ss. des. subst. auto.
  - i. clear H. enough (bd = hlevel_top). { subst. apply hlevel_top_max. }
    clear pi kl pi_kl ALLIN p FSACC l. remember (A [|->>] C). clear Heqc C. rename c into C.
    ss. depgen bd.
    induction C; i; ss.
    + unfold hlevel_top; ss. destruct bd; ss. exfalso. specialize (BDD (S n)).
      hexploit BDD; eauto. i. nia.
    + unfold hlevel_top; ss. destruct bd; ss.
      * f_equal. extensionality a. apply H. i. des. subst.
        specialize (BDD (Some (fun _ => level_each n))).
        hexploit BDD. { eauto. } ss.
      * exfalso. specialize (BDD (Some (fun _ => level_each 0))).
        hexploit BDD. { eauto. } ss.
Qed.
Lemma fSAcc_nats_fSAcc {A : Type} {C : A -> CTT}
  (p : Rel2 (level (A [|->>] C)) (level (A [|->>] C)))
  (FSACC : fSAcc_nats id Some id_pi_kl (fun _ => False) p) :
  forall l, fSAcc id Some id_pi_kl p level_bot l.
Proof.
  apply fSAcc_nats_fSAcc_pre; auto. apply option_indomain_some.
Qed.
Lemma fSAcc_nats_SAcc {A : Type} {C : A -> CTT}
  (p : Rel2 (level (A [|->>] C)) (level (A [|->>] C)))
  (FSACC : fSAcc_nats id Some id_pi_kl (fun _ => False) p) :
  forall l, SAcc p l.
Proof.
  i. apply rSAcc_level_bot. apply fSAcc_rSAcc. apply fSAcc_nats_fSAcc; auto.
Qed.

Lemma fSAcc_nats_one_prod {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (K : A -> Prop)
  (p : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a')))))
  (ONE_PROD : p =R> (uniformP_G (produce 1))) :
  fSAcc_nats pi kl pi_kl K p.
Proof.
  unfold fSAcc_nats, fSAcc_nats_0, fSAcc_nats_S. split; i.
  - enough (fSAcc pi kl pi_kl p (level_ifel K (fun _ => level_each 0) (fun _ => level_bot)) (level_ifel (option_indomain kl) (fun _ => level_each 0) (fun _ => level_bot))).
    { eapply _fsacc_collective. instantiate (1 := fun l => l = level_ifel (option_indomain kl) (fun _ => level_each 0) (fun _ => level_bot) \/ l = level_ifel K (fun _ => level_each 0) (fun _ => level_bot)).
      { i. ss. des; subst; auto. apply _fsacc_base. }
      { i. pose proof (BDD (level_ifel (option_indomain kl) (fun _ => level_each 0) (fun _ => level_bot))).
        specialize (BDD (level_ifel K (fun _ => level_each 0) (fun _ => level_bot))).
        ss. hexploit BDD. { eauto. } i. hexploit H0. { eauto. } i.
        des_ifs. i. specialize (H1 a). specialize (H2 a). des_ifs; des; ss; try solve [apply hpord_hlord; auto].
        exfalso. eauto. }
    }
    assert (@fSAcc A A' C pi kl pi_kl (uniformP_G (produce 1)) (level_ifel K (fun _ => level_each 0) (fun _ => level_bot)) (level_ifel (option_indomain kl) (fun _ => level_each 0) (fun _ => level_bot))).
    { eapply fSAcc_trans; [eapply _fsacc_cmp; [|apply _fsacc_base] |]. apply level_bot_min.
      eapply _fsacc_acc. instantiate (1 := (Some (fun a' => match (strong_em (exists a, kl a = Some a')) with | left _ => level_each 0 | right _ => level_bot end))).
      2 : { right. eexists. split; [reflexivity|]. i. ss. des_ifs. }
      { i. unfold uniformP_G in R_x. ss. des. unfold produce in R_x.
        hexploit R_x. { des_ifs; nia. } instantiate (1 := fun _ => 0). { i. ss. }
        { rewrite_lord; ss. i. des_ifs; try apply level_bot_min.
          rewrite level_each_fun_to_level. reflexivity. }
        i. eapply _fsacc_cmp; eauto. apply _fsacc_base. }
      { apply level_proj_equiv. unfold level_proj_rel. right. do 2 eexists. splits; try reflexivity.
        i. des_ifs.
        { unfold option_indomain in o. des. right. exists a'. exists (eq_sym o). des_ifs.
          { assert (pi a' = a) by auto. subst. assert (pi_kl (pi a') a' (eq_sym o) = eq_refl) by apply UIP. rewrite H. auto. }
          { exfalso; apply n; eauto. }
        }
        { unfold option_indomain in n. left. split; ss. remember (kl a). destruct o; eauto. exfalso. apply n; eauto. }
      }
    }
    eapply fSAcc_antitone; eauto.
  - enough (fSAcc pi kl pi_kl p (level_ifel K (fun _ => level_each (S n)) (fun _ => level_each n)) (level_ifel (option_indomain kl) (fun _ => level_each (S n)) (fun _ => level_each n))).
    { eapply _fsacc_collective. instantiate (1 := fun l => l = level_ifel (option_indomain kl) (fun _ => level_each (S n)) (fun _ => level_each n) \/ l = level_ifel K (fun _ => level_each (S n)) (fun _ => level_each n)).
      { i. ss. des; subst; auto. apply _fsacc_base. }
      { i. pose proof (BDD (level_ifel (option_indomain kl) (fun _ => level_each (S n)) (fun _ => level_each n))).
        specialize (BDD (level_ifel K (fun _ => level_each (S n)) (fun _ => level_each n))).
        ss. hexploit BDD. { eauto. } i. hexploit H0. { eauto. } i.
        des_ifs. i. specialize (H1 a). specialize (H2 a). des_ifs; des; ss; try solve [apply hpord_hlord; auto].
        exfalso. eauto. }
    }
    assert (@fSAcc A A' C pi kl pi_kl (uniformP_G (produce 1)) (level_ifel K (fun _ => level_each (S n)) (fun _ => level_each n)) (level_ifel (option_indomain kl) (fun _ => level_each (S n)) (fun _ => level_each n))).
    { eapply fSAcc_trans; [eapply _fsacc_cmp; [|apply _fsacc_base] |]. instantiate (1 := level_each n). { unfold level_ifel. rewrite_lord; ss. i. des_ifs; try reflexivity. apply each_lord_mon. nia. }
      eapply _fsacc_acc. instantiate (1 := (Some (fun a' => match (strong_em (exists a, kl a = Some a')) with | left _ => level_each (S n) | right _ => level_bot end))).
      2 : { right. eexists. split; [reflexivity|]. i. ss. des_ifs. }
      { i. unfold uniformP_G in R_x. ss. des. unfold produce in R_x0.
        hexploit R_x0; auto. instantiate (1 := n). instantiate (1 := fun _ => S n). { i. ss. des_ifs. nia. }
        { rewrite_lord; ss. i. des_ifs; try apply level_bot_min.
          rewrite level_each_fun_to_level. reflexivity. }
        i. eapply _fsacc_cmp; eauto. apply _fsacc_base. }
      { apply level_proj_equiv. unfold level_proj_rel. right. do 2 eexists. splits; try reflexivity.
        i. des_ifs.
        { unfold option_indomain in o. des. right. exists a'. exists (eq_sym o). des_ifs.
          { assert (pi a' = a) by auto. subst. assert (pi_kl (pi a') a' (eq_sym o) = eq_refl) by apply UIP. rewrite H. auto. }
          { exfalso; apply n0; eauto. }
        }
        { unfold option_indomain in n0. left. split; ss. remember (kl a). destruct o; eauto. exfalso. apply n0; eauto. depdes Heq. auto. }
      }
    }
    eapply fSAcc_antitone; eauto.
Qed.

(* M x y : x mentions y *)
(* M and mention_order M has opposite order *)
Definition mention_order {A A' : Type}
  (kl : A -> option A')
  (K : A -> Prop)
  (M : Rel2 A' A) : Rel2 A' A' :=
  fun x' y' => exists x y, kl x = Some x' /\ kl y = Some y' /\ M y' x /\ ~K x.
Definition propagating {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (K : A -> Prop)
  (M : Rel2 A' A)
  (DM : A -> Prop)
  (p : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a'))))) : Prop :=
  forall (a : A) (a' : A') (EQ : kl a = Some a') l l' (p_rel : p l (level_at a' l')),
    (propagateP_G (fun ad => K ad \/ M a' ad /\ DM ad) l l').
Lemma fSAcc_nats_0_mention {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (K : A -> Prop)
  (p : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a')))))
  (M : Rel2 A' A)
  (WFM : forall (a : A) (a' : A') (EQ : kl a = Some a'), Acc (mention_order kl K M) a')
  (PROPAGATE_PROD : propagating pi kl K M (option_indomain kl) p) :
  fSAcc_nats_0 pi kl pi_kl K p.
Proof.
  unfold propagating.
  unfold fSAcc_nats_0.
  enough (
    forall (a : A) (a' : A') (EQ : kl a = Some a'),
    fSAcc pi kl pi_kl p
    (level_ifel K (fun _ => level_each 0) (fun _ => level_bot))
    (level_ifel (fun ax => K ax \/ ax = a) (fun _ => level_each 0) (fun _ => level_bot))
  ).
  { eapply _fsacc_collective. instantiate (1 := fun l => (l = level_ifel K (fun _ => level_each 0) (fun _ => level_bot)) \/ (exists a a', kl a = Some a' /\ l = level_ifel (fun ax => K ax \/ ax = a) (fun _ => level_each 0) (fun _ => level_bot))).
    { i. ss. des; subst; eauto. apply _fsacc_base. }
    { i. ss. des_ifs; i; des_ifs.
      { des.
        { hexploit BDD. left; reflexivity. i. ss. specialize (H0 a). des_ifs. apply hpord_hlord; auto. }
        { unfold option_indomain in o. des. hexploit BDD. right. exists a, a'. split; [auto|reflexivity]. i. ss. specialize (H0 a). des_ifs.
          { apply hpord_hlord; auto. }
          { exfalso. apply n. eauto. }
        }
      }
      { hexploit BDD. left; reflexivity. i. ss. specialize (H0 a). des_ifs.
        { exfalso. apply n; eauto. }
        { apply hpord_hlord; auto. }
      }
      { des.
        { hexploit BDD. left; reflexivity. i. ss. }
        { unfold option_indomain in o. des. hexploit BDD. right. exists a, a'. split; [auto|reflexivity]. i. ss. }
      }
      { hexploit BDD. left; reflexivity. i. ss. }
    }
  }
  i. specialize (WFM a a' EQ).
  enough (
    fSAcc pi kl pi_kl p
    (level_ifel K (fun _ => level_each 0) (fun _ => level_bot))
    (level_ifel (fun ax => ax = a) (fun _ => level_each 0) (fun _ => level_bot))
  ).
  { eapply _fsacc_collective. instantiate (1 := fun l => (l = level_ifel K (fun _ => level_each 0) (fun _ => level_bot)) \/ (l = level_ifel (fun ax => ax = a) (fun _ => level_each 0) (fun _ => level_bot))).
    { i. ss. des; subst; eauto. apply _fsacc_base. }
    { i. ss. pose proof (BDD (level_ifel K (fun _ => level_each 0) (fun _ => level_bot))). specialize (BDD (level_ifel (fun ax => ax = a) (fun _ => level_each 0) (fun _ => level_bot))).
      hexploit H0. { eauto. } i. clear H0. hexploit BDD. { eauto. } i. clear BDD.
      ss. des_ifs. i. specialize (H1 a0). specialize (H0 a0). des_ifs; apply hpord_hlord; des; ss; eauto.
      exfalso. apply n; eauto.
    }
  }
  depgen a. induction WFM.
  i. destruct (classic (K a)).
  { eapply _fsacc_cmp; [|apply _fsacc_base]. unfold level_ifel. rewrite_lord; ss. i. des_ifs; try reflexivity.
    apply level_bot_min. }
  eapply _fsacc_cmp; [|eapply _fsacc_acc].
  4 : reflexivity.
  instantiate (1 := (level_ififel (fun a' => exists a, kl a = Some a') (fun a' => a' = x) (fun _ => level_each 0) (fun _ => level_bot))).
  { match goal with
    | |- _ <l= ?x => remember x
    end.
    apply level_proj_equiv in Heql.
    unfold level_proj_rel in Heql. des; unfold level_ififel in Heql; depdes Heql. subst.
    rewrite_lord; ss. i. pose proof (Heql1 a). specialize (Heql1 a0).
    destruct H2. { destruct H2. rewrite EQ in H2. ss. }
    destruct H2. destruct H2. assert (x = x0). { clear H2. rewrite EQ in x1. depdes x1. ss. } subst.
    destruct Heql1; des.
    { des_if; subst. { rewrite EQ in H3. ss. } rewrite H4. clear H4 H2. des_ifs; try reflexivity.
      apply level_bot_min. }
    des. rewrite H3. clear H3.
    des_if; subst.
    { assert (a' = x0). { clear H2. rewrite <- Heq in x1. depdes x1. ss. } subst.
      des_if.
      2 : { exfalso. apply n. eauto. }
      clear e. des_if; ss.
      assert (pi x0 = a) by auto. subst. assert (pi_kl (pi x0) x0 Heq = eq_refl) by apply UIP. rewrite H3. ss. reflexivity.
    }
    { des_if.
      2 : { exfalso. apply n0. eauto. }
      des_if; subst.
      { assert (pi x0 = a0) by auto. subst. assert (pi_kl (pi x0) x0 Heq = eq_refl) by apply UIP. rewrite H3. ss. apply level_bot_min. }
      { assert (pi a' = a0) by auto. subst. assert (pi_kl (pi a') a' Heq = eq_refl) by apply UIP. rewrite H3. ss. apply level_bot_min. }
    }
  }
  2 : { right. eexists. split; try reflexivity. i. ss. des_ifs. }
  i.
  unfold level_ififel in R_x.
  specialize (PROPAGATE_PROD _ _ EQ x' (level_each 0)).
  hexploit PROPAGATE_PROD.
  { eapply eq_ind; eauto. unfold level_at. f_equal. extensionality a'. des_ifs.
    { assert (e0 = eq_refl) by apply UIP. rewrite H2. ss. }
    exfalso. apply n. eauto. }
  i. clear PROPAGATE_PROD R_x. unfold propagateP_G in H2. des.
  hexploit H2. { reflexivity. } i. eapply _fsacc_cmp; [apply H4|].
  assert (forall (ad : A) (COND : M x ad /\ option_indomain kl ad),
    fSAcc pi kl pi_kl p
    (level_ifel K (fun _ => level_each 0) (fun _ => level_bot))
    (level_ifel (fun ax => ax = ad) (fun _ => level_each 0) (fun _ => level_bot))
  ).
  { i. des. unfold option_indomain in COND0. des.
    destruct (classic (K ad)).
    { eapply _fsacc_cmp; [|apply _fsacc_base]. unfold level_ifel. rewrite_lord; ss. i. des_ifs; des; subst; ss; try reflexivity. apply level_bot_min. }
    eapply H0; eauto. unfold mention_order.
    exists ad, a. eauto. }
  eapply _fsacc_collective.
  instantiate (1 := (fun l => l = level_ifel K (fun _ => level_each 0) (fun _ => level_bot) \/ exists ad, M x ad /\ option_indomain kl ad /\ l = level_ifel (fun ax => ax = ad) (fun _ => level_each 0) (fun _ => level_bot))).
  { i. ss. des; subst; eauto. apply _fsacc_base. }
  i. ss. pose proof (BDD (level_ifel K (fun _ => level_each 0) (fun _ => level_bot))).
  hexploit H6. { eauto. } i. clear H6. des_ifs. depdes Heq.
  i. des_ifs; i; specialize (H7 a0).
  { destruct o.
    { des_ifs; apply hpord_hlord; auto. }
    specialize (BDD (level_ifel (fun ax => ax = a0) (fun _ => level_each 0) (fun _ => level_bot))).
    hexploit BDD. { right. exists a0. des; eauto. } i. clear BDD. des_ifs; depdes Heq.
    { specialize (H8 a0). des_ifs. apply hpord_hlord; auto. }
    { specialize (H8 a0). des_ifs. apply hpord_hlord; auto. }
  }
  { etransitivity; [|apply hpord_hlord; apply H7].
    apply lord_hlord. des_ifs; apply level_bot_min. }
Qed.
Lemma fSAcc_nats_S_mention {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (K : A -> Prop)
  (p : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a')))))
  (M : Rel2 A' A)
  (WFM : forall (a : A) (a' : A') (EQ : kl a = Some a'), Acc (mention_order kl K M) a')
  (PROPAGATE_PROD : propagating pi kl K M (option_indomain kl) p) :
  forall n, fSAcc_nats_S n pi kl pi_kl K p.
Proof.
  unfold propagating.
  unfold fSAcc_nats_S. i.
  enough (
    forall (a : A) (a' : A') (EQ : kl a = Some a'),
    fSAcc pi kl pi_kl p
    (level_ifel K (fun _ => level_each (S n)) (fun _ => level_each n))
    (level_ifel (fun ax => K ax \/ ax = a) (fun _ => level_each (S n)) (fun _ => level_each n))
  ).
  { eapply _fsacc_collective. instantiate (1 := fun l => (l = level_ifel K (fun _ => level_each (S n)) (fun _ => level_each n)) \/ (exists a a', kl a = Some a' /\ l = level_ifel (fun ax => K ax \/ ax = a) (fun _ => level_each (S n)) (fun _ => level_each n))).
    { i. ss. des; subst; eauto. apply _fsacc_base. }
    { i. ss. des_ifs; i; des_ifs.
      { des.
        { hexploit BDD. left; reflexivity. i. ss. specialize (H0 a). des_ifs. apply hpord_hlord; auto. }
        { unfold option_indomain in o. des. hexploit BDD. right. exists a, a'. split; [auto|reflexivity]. i. ss. specialize (H0 a). des_ifs.
          { apply hpord_hlord; auto. }
          { exfalso. apply n0. eauto. }
        }
      }
      { hexploit BDD. left; reflexivity. i. ss. specialize (H0 a). des_ifs.
        { exfalso. apply n0; eauto. }
        { apply hpord_hlord; auto. }
      }
      { des.
        { hexploit BDD. left; reflexivity. i. ss. }
        { unfold option_indomain in o. des. hexploit BDD. right. exists a, a'. split; [auto|reflexivity]. i. ss. }
      }
      { hexploit BDD. left; reflexivity. i. ss. }
    }
  }
  i. specialize (WFM a a' EQ).
  enough (
    fSAcc pi kl pi_kl p
    (level_ifel K (fun _ => level_each (S n)) (fun _ => level_each n))
    (level_ifel (fun ax => ax = a) (fun _ => level_each (S n)) (fun _ => level_each n))
  ).
  { eapply _fsacc_collective. instantiate (1 := fun l => (l = level_ifel K (fun _ => level_each (S n)) (fun _ => level_each n)) \/ (l = level_ifel (fun ax => ax = a) (fun _ => level_each (S n)) (fun _ => level_each n))).
    { i. ss. des; subst; eauto. apply _fsacc_base. }
    { i. ss. pose proof (BDD (level_ifel K (fun _ => level_each (S n)) (fun _ => level_each n))). specialize (BDD (level_ifel (fun ax => ax = a) (fun _ => level_each (S n)) (fun _ => level_each n))).
      hexploit H0. { eauto. } i. clear H0. hexploit BDD. { eauto. } i. clear BDD.
      ss. des_ifs. i. specialize (H1 a0). specialize (H0 a0). des_ifs; apply hpord_hlord; des; ss; eauto.
      exfalso. apply n0; eauto.
    }
  }
  depgen a. induction WFM.
  i. destruct (classic (K a)).
  { eapply _fsacc_cmp; [|apply _fsacc_base]. unfold level_ifel. rewrite_lord; ss. i. des_ifs; try reflexivity.
    apply each_lord_mon; nia. }
  enough (fSAcc pi kl pi_kl p (level_ifel K (fun _ => level_each (S n)) (fun _ => level_each n)) (level_ifel (fun ax : A => ax = a) (fun _ => level_each (S n)) (fun _ => level_bot))).
  { eapply _fsacc_collective.
    instantiate (1 := fun l => (l = level_ifel (fun ax : A => ax = a) (fun _ => level_each (S n)) (fun _ => level_bot)) \/ (l = level_ifel K (fun _ => level_each (S n)) (fun _ => level_each n))).
    { i. ss. des; subst; auto. apply _fsacc_base. }
    { i. ss. pose proof (BDD (level_ifel (fun ax : A => ax = a) (fun _ => level_each (S n)) (fun _ => level_bot))). specialize (BDD (level_ifel K (fun _ => level_each (S n)) (fun _ => level_each n))).
      hexploit BDD. { eauto. } i. hexploit H3. { eauto. } i. clear BDD H3.
      des_ifs. depdes Heq0 Heq. i. specialize (H4 a0). specialize (H5 a0). des_ifs.
      { apply hpord_hlord; auto. }
      { etransitivity; [|apply hpord_hlord; apply H4]. apply lord_hlord. apply each_lord_mon; nia. }
      { apply hpord_hlord; auto. }
    }
  }
  eapply _fsacc_cmp; [|eapply _fsacc_acc].
  4 : reflexivity.
  instantiate (1 := (level_at x (level_each (S n)))).
  { match goal with
    | |- _ <l= ?x => remember x
    end.
    apply level_proj_equiv in Heql.
    unfold level_proj_rel in Heql. des; unfold level_at in Heql; depdes Heql. subst.
    rewrite_lord; ss. i. pose proof (Heql1 a). specialize (Heql1 a0).
    destruct H2. { destruct H2. rewrite EQ in H2. ss. }
    destruct H2. destruct H2. assert (x = x0). { clear H2. rewrite EQ in x1. depdes x1. ss. } subst.
    destruct Heql1; des.
    { des_if; subst. { rewrite EQ in H3. ss. } rewrite H4. clear H4 H2. apply level_bot_min. }
    des. rewrite H3. clear H3.
    des_if; subst.
    { assert (a' = x0). { clear H2. rewrite <- Heq in x1. depdes x1. ss. } subst.
      des_ifs.
      assert (e = eq_refl) by apply UIP. rewrite H3. ss.
      assert (pi x0 = a) by auto. subst. assert (pi_kl (pi x0) x0 Heq = eq_refl) by apply UIP. rewrite H3. ss. reflexivity.
    }
    { apply level_bot_min. }
  }
  2 : { right. eexists. split; try reflexivity. i. ss. des_ifs. exfalso. apply NEX; eauto. }
  i.
  specialize (PROPAGATE_PROD _ _ EQ x' _ R_x).
  unfold propagateP_G in PROPAGATE_PROD. des.
  specialize (PROPAGATE_PROD0 n). hexploit PROPAGATE_PROD0. { reflexivity. } i. clear PROPAGATE_PROD0.
  eapply _fsacc_cmp; [apply H2|].
  assert (forall (ad : A) (COND : M x ad /\ option_indomain kl ad),
    fSAcc pi kl pi_kl p
    (level_ifel K (fun _ => level_each (S n)) (fun _ => level_each n))
    (level_ifel (fun ax => ax = ad) (fun _ => level_each (S n)) (fun _ => level_each n))
  ).
  { i. des. unfold option_indomain in COND0. des.
    destruct (classic (K ad)).
    { eapply _fsacc_cmp; [|apply _fsacc_base]. unfold level_ifel. rewrite_lord; ss. i. des_ifs; des; subst; ss; try reflexivity. apply each_lord_mon; nia. }
    eapply H0; eauto. unfold mention_order.
    exists ad, a. eauto. }
  eapply _fsacc_collective.
  instantiate (1 := (fun l => l = level_ifel K (fun _ => level_each (S n)) (fun _ => level_each n) \/ exists ad, M x ad /\ option_indomain kl ad /\ l = level_ifel (fun ax => ax = ad) (fun _ => level_each (S n)) (fun _ => level_each n))).
  { i. ss. des; subst; eauto. apply _fsacc_base. }
  i. ss. pose proof (BDD (level_ifel K (fun _ => level_each (S n)) (fun _ => level_each n))).
  hexploit H4. { eauto. } i. clear H4. des_ifs. depdes Heq.
  i. des_ifs; i; specialize (H5 a0).
  { destruct o.
    { des_ifs; apply hpord_hlord; auto. }
    specialize (BDD (level_ifel (fun ax => ax = a0) (fun _ => level_each (S n)) (fun _ => level_each n))).
    hexploit BDD. { right. exists a0. des; eauto. } i. clear BDD. des_ifs; depdes Heq.
    { specialize (H6 a0). des_ifs. apply hpord_hlord; auto. }
    { specialize (H6 a0). des_ifs. apply hpord_hlord; auto. }
  }
  { etransitivity; [|apply hpord_hlord; apply H5].
    apply lord_hlord. des_ifs; apply each_lord_mon; nia. }
Qed.
Lemma fSAcc_nats_mention {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (K : A -> Prop)
  (p : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a')))))
  (M : Rel2 A' A)
  (WFM : forall (a : A) (a' : A') (EQ : kl a = Some a'), Acc (mention_order kl K M) a')
  (PROPAGATE_PROD : propagating pi kl K M (option_indomain kl) p) :
  fSAcc_nats pi kl pi_kl K p.
Proof.
  split.
  - eapply fSAcc_nats_0_mention; eauto.
  - eapply fSAcc_nats_S_mention; eauto.
Qed.

Lemma propagating_cnswap {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (K : A -> Prop)
  (p : forall a' : A', Rel2 (level (A [|->>] C)) (level (C (pi a'))))
  (M : Rel2 A' A)
  (PROPAGATE_PROD : forall (a : A) (a' : A') (EQ : kl a = Some a'), p a' =R> (propagateP_G (fun ad => K ad \/ M a' ad /\ option_indomain kl ad))) :
  propagating pi kl K M (option_indomain kl) (productivity_cnswap p).
Proof.
  ii. specialize (PROPAGATE_PROD _ _ EQ).
  apply PROPAGATE_PROD. unfold productivity_cnswap in p_rel. des. unfold level_at in EQn. depdes EQn. des_ifs. exfalso. apply p_rel. reflexivity.
Qed.
Lemma fSAcc_nats_mention_cnswap {A A' : Type} {C : A -> CTT}
  (pi : A' -> A)
  (kl : A -> option A')
  (pi_kl : forall (a : A) (a' : A') (EQ : Some a' = kl a), pi a' = a)
  (K : A -> Prop)
  (p : forall a' : A', Rel2 (level (A [|->>] C)) (level (C (pi a'))))
  (M : Rel2 A' A)
  (WFM : forall (a : A) (a' : A') (EQ : kl a = Some a'), Acc (mention_order kl K M) a')
  (PROPAGATE_PROD : forall (a : A) (a' : A') (EQ : kl a = Some a'), p a' =R> (propagateP_G (fun ad => K ad \/ M a' ad /\ option_indomain kl ad))) :
  fSAcc_nats pi kl pi_kl K (productivity_cnswap p).
Proof.
  eapply fSAcc_nats_mention; eauto. apply propagating_cnswap; ss.
Qed.
Lemma propagating_cmatch {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A)
  (kl : A -> option A')
  (k : forall a, L a + R a)
  (K : A -> Prop)
  (p1 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & L a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  (p2 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & R a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  (M1 : Rel2 { a' : A' & L a' } A)
  (M2 : Rel2 { a' : A' & R a' } A)
  (DM : A -> Prop)
  (PROPAGATE_PROD1 : propagating
    (fun a'l => pi (projT1 a'l))
    (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => Some (existT _ a' l) | inr r => None end end)
    K M1 DM p1)
  (PROPAGATE_PROD2 : propagating
    (fun a'l => pi (projT1 a'l))
    (fun a => match (kl a) with | None => None | Some a' => match (k a') with | inl l => None | inr r => Some (existT _ a' r) end end)
    K M2 DM p2) :
  propagating pi kl K (fun x y => match k x with | inl l => M1 (existT _ x l) y | inr r => M2 (existT _ x r) y end) DM (productivity_cmatch pi k p1 p2).
Proof.
  unfold propagating, propagateP_G in *. i.
  split; i.
  - remember (k a'). destruct s.
    + clear PROPAGATE_PROD2.
      specialize (PROPAGATE_PROD1 a (existT _ a' l0)). rewrite EQ, <- Heqs in PROPAGATE_PROD1.
      specialize (PROPAGATE_PROD1 eq_refl l l').
      hexploit PROPAGATE_PROD1.
      { unfold productivity_cmatch in p_rel. unfold level_at. des.
        { unfold level_lefter_rel in p_rel1. des; subst.
          { exfalso. apply p_rel0. rewrite_lord; ss. }
          assert (f = n'). { rewrite p_rel1 in EQ0. depdes EQ0. ss. } subst.
          depdes p_rel1. eapply eq_ind; [apply p_rel|].
          f_equal. extensionality a'0. destruct a'0. clear EQ0. des_ifs.
          { depdes e. ss. specialize (p_rel3 a' l0). des; des_ifs; ss.
            { assert (e = eq_refl) by apply UIP. rewrite H in p_rel1. ss. }
            { rewrite <- Heqs in p_rel3. ss. }
          }
          { specialize (p_rel3 x l1). des; des_ifs; eauto. ss. rewrite <- Heqs in p_rel3. depdes p_rel3. ss. }
        }
        { unfold level_righter_rel in p_rel1. des; subst.
          { exfalso. apply p_rel0. rewrite_lord; ss. }
          assert (f = n'). { rewrite p_rel1 in EQ0. depdes EQ0. ss. } subst.
          depdes p_rel1. exfalso. apply p_rel0.
          rewrite_lord; ss. i. destruct a0. specialize (p_rel3 x r). des; des_ifs; ss.
          { rewrite p_rel3 in Heqs; ss. }
          { rewrite p_rel1. apply level_bot_min. }
          { rewrite p_rel1. apply level_bot_min. }
        }
      } i. clear PROPAGATE_PROD1.
      des. specialize (H UNIF). etransitivity; eauto.
      unfold level_ifel. rewrite_lord; ss. i. des_ifs; try reflexivity; try apply level_bot_min.
    + clear PROPAGATE_PROD1.
      specialize (PROPAGATE_PROD2 a (existT _ a' r)). rewrite EQ, <- Heqs in PROPAGATE_PROD2.
      specialize (PROPAGATE_PROD2 eq_refl l l').
      hexploit PROPAGATE_PROD2.
      { unfold productivity_cmatch in p_rel. unfold level_at. des.
        { unfold level_lefter_rel in p_rel1. des; subst.
          { exfalso. apply p_rel0. rewrite_lord; ss. }
          assert (f = n'). { rewrite p_rel1 in EQ0. depdes EQ0. ss. } subst.
          depdes p_rel1. exfalso. apply p_rel0.
          rewrite_lord; ss. i. destruct a0. specialize (p_rel3 x l0). des; des_ifs; ss.
          { rewrite p_rel3 in Heqs; ss. }
          { rewrite p_rel1. apply level_bot_min. }
          { rewrite p_rel1. apply level_bot_min. }
        }
        { unfold level_righter_rel in p_rel1. des; subst.
          { exfalso. apply p_rel0. rewrite_lord; ss. }
          assert (f = n'). { rewrite p_rel1 in EQ0. depdes EQ0. ss. } subst.
          depdes p_rel1. eapply eq_ind; [apply p_rel|].
          f_equal. extensionality a'0. destruct a'0. clear EQ0. des_ifs.
          { depdes e. ss. specialize (p_rel3 a' r). des; des_ifs; ss.
            { assert (e = eq_refl) by apply UIP. rewrite H in p_rel1. ss. }
            { rewrite <- Heqs in p_rel3. ss. }
          }
          { specialize (p_rel3 x r0). des; des_ifs; eauto. ss. rewrite <- Heqs in p_rel3. depdes p_rel3. ss. }
        }
      } i. clear PROPAGATE_PROD2.
      des. specialize (H UNIF). etransitivity; eauto.
      unfold level_ifel. rewrite_lord; ss. i. des_ifs; try reflexivity; try apply level_bot_min.
  - remember (k a'). destruct s.
    + clear PROPAGATE_PROD2.
      specialize (PROPAGATE_PROD1 a (existT _ a' l0)). rewrite EQ, <- Heqs in PROPAGATE_PROD1.
      specialize (PROPAGATE_PROD1 eq_refl l l').
      hexploit PROPAGATE_PROD1.
      { unfold productivity_cmatch in p_rel. unfold level_at. des.
        { unfold level_lefter_rel in p_rel1. des; subst.
          { exfalso. apply p_rel0. rewrite_lord; ss. }
          assert (f = n'). { rewrite p_rel1 in EQ0. depdes EQ0. ss. } subst.
          depdes p_rel1. eapply eq_ind; [apply p_rel|].
          f_equal. extensionality a'0. destruct a'0. clear EQ0. des_ifs.
          { depdes e. ss. specialize (p_rel3 a' l0). des; des_ifs; ss.
            { assert (e = eq_refl) by apply UIP. rewrite H in p_rel1. ss. }
            { rewrite <- Heqs in p_rel3. ss. }
          }
          { specialize (p_rel3 x l1). des; des_ifs; eauto. ss. rewrite <- Heqs in p_rel3. depdes p_rel3. ss. }
        }
        { unfold level_righter_rel in p_rel1. des; subst.
          { exfalso. apply p_rel0. rewrite_lord; ss. }
          assert (f = n'). { rewrite p_rel1 in EQ0. depdes EQ0. ss. } subst.
          depdes p_rel1. exfalso. apply p_rel0.
          rewrite_lord; ss. i. destruct a0. specialize (p_rel3 x r). des; des_ifs; ss.
          { rewrite p_rel3 in Heqs; ss. }
          { rewrite p_rel1. apply level_bot_min. }
          { rewrite p_rel1. apply level_bot_min. }
        }
      } i. clear PROPAGATE_PROD1.
      des. specialize (H0 _ UNIF). etransitivity; eauto.
      unfold level_ifel. rewrite_lord; ss. i. des_ifs; try reflexivity; try apply level_bot_min; try solve [apply each_lord_mon; nia].
    + clear PROPAGATE_PROD1.
      specialize (PROPAGATE_PROD2 a (existT _ a' r)). rewrite EQ, <- Heqs in PROPAGATE_PROD2.
      specialize (PROPAGATE_PROD2 eq_refl l l').
      hexploit PROPAGATE_PROD2.
      { unfold productivity_cmatch in p_rel. unfold level_at. des.
        { unfold level_lefter_rel in p_rel1. des; subst.
          { exfalso. apply p_rel0. rewrite_lord; ss. }
          assert (f = n'). { rewrite p_rel1 in EQ0. depdes EQ0. ss. } subst.
          depdes p_rel1. exfalso. apply p_rel0.
          rewrite_lord; ss. i. destruct a0. specialize (p_rel3 x l0). des; des_ifs; ss.
          { rewrite p_rel3 in Heqs; ss. }
          { rewrite p_rel1. apply level_bot_min. }
          { rewrite p_rel1. apply level_bot_min. }
        }
        { unfold level_righter_rel in p_rel1. des; subst.
          { exfalso. apply p_rel0. rewrite_lord; ss. }
          assert (f = n'). { rewrite p_rel1 in EQ0. depdes EQ0. ss. } subst.
          depdes p_rel1. eapply eq_ind; [apply p_rel|].
          f_equal. extensionality a'0. destruct a'0. clear EQ0. des_ifs.
          { depdes e. ss. specialize (p_rel3 a' r). des; des_ifs; ss.
            { assert (e = eq_refl) by apply UIP. rewrite H in p_rel1. ss. }
            { rewrite <- Heqs in p_rel3. ss. }
          }
          { specialize (p_rel3 x r0). des; des_ifs; eauto. ss. rewrite <- Heqs in p_rel3. depdes p_rel3. ss. }
        }
      } i. clear PROPAGATE_PROD2.
      des. specialize (H0 _ UNIF). etransitivity; eauto.
      unfold level_ifel. rewrite_lord; ss. i. des_ifs; try reflexivity; try apply level_bot_min; try solve [apply each_lord_mon; nia].
Qed.