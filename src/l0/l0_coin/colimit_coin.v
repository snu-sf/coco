Require Import l0catall.
Require Import eq_upto_coin.
From Coq Require Import RelationClasses Lia.
From Paco Require Import paco.
Require Import sflib.
(* Axioms *)
From Coq Require Import FunctionalExtensionality Eqdep ClassicalDescription IndefiniteDescription.
Require Import decidable_equality_classical.

Section Colimit.

Variable C: SPE.
Variable I: Type.
Variable R: I -> I -> Prop.
Variable PRE : PreOrder R.

(* R represents <= *)

Program Definition colimit_coin_pre :
  forall i, ({ Pr : I -> Prop & (exists i' : I, Pr i') & forall (i' : I) (Pr_i' : Pr i'), <[ C | i ]>}) ->
    <[ C | i ]> :=
  coalg_morphism C
    (fun i => { Pr : I -> Prop & (exists i' : I, Pr i') & forall (i' : I) (Pr_i' : Pr i'), <[ C | i ]>})
    (fun i Pr => _).
Next Obligation.
  rename X into INH. rename X0 into f.
  destruct (excluded_middle_informative
    (exists i' (Pr_i' : Pr i') a, forall i'' (Pr_i'' : Pr i'') (R_i : R i' i''),
    exists chl, f i'' Pr_i'' = ccons (@node C (coin C) _ a chl))) as [EM|EM].
  - destruct (constructive_indefinite_description _ EM) as [i' EM'].
    destruct (constructive_indefinite_description _ EM') as [Pri' EM''].
    destruct (constructive_indefinite_description _ EM'') as [sh EM'''].
    clear EM EM' EM''. rename EM''' into EM.
    apply Ctn_to_F. eapply (node sh). i.
    eapply (existT2 _ _ (fun i''' => Pr i''' /\ R i' i''')).
    * exists i'. split; ss. reflexivity.
    * intros i'' [Pri'' Rii].
      pose proof (EM _ Pri'' Rii) as H1.
      destruct (constructive_indefinite_description _ H1) as [x _].
      exact (x j X).
  - destruct (constructive_indefinite_description _ INH) as [i' Pri']. clear INH.
    apply Ctn_to_F. destruct (cdes (f i' Pri')).
    eapply (node a). i.
    eapply (existT2 _ _ (fun _ => True)).
    * exists i'. auto.
    * i. exact (chl j X).
Defined.
Definition colimit_coin_pre_c_diag_commute :
  c_diag_commute C
    (fun i => { Pr : I -> Prop & (exists i' : I, Pr i') & forall (i' : I) (Pr_i' : Pr i'), <[ C | i ]>})
    _ colimit_coin_pre :=
  coalg_morhpism_c_diag_commutes _ _ _.

Definition colimit_coin {i: C.(speI)}
  (default : <[ C | i ]>) (* for empty I *) :
  (I -> <[ C | i ]>) -> <[ C | i ]> :=
  fun X => match (excluded_middle_informative (inhabited I)) with
    | left INH => colimit_coin_pre i (existT2 _ _ (fun _ => True) (inhabited_to_exists INH) (fun i' _ => X i'))
    | right _ => default
  end.

Theorem colimit_coin_pre_is_ub_pre {i : C.(speI)} : forall
  (n : nat)
  (Strongly_Connected : forall i1 i2, R i1 i2 \/ R i2 i1)
  (Pr : I -> Prop)
  (EX_Pr : exists i, Pr i)
  (ds: forall (i' : I) (Pr_i' : Pr i'), <[ C | i ]>)
  (c : <[ C | i ]>)
  (EX : exists (i' : I), Pr i' /\ forall (i'' : I) (Pr_i'' : Pr i'') (LE : R i' i''), eq_upto_coin n c (ds i'' Pr_i'')),
  (eq_upto_coin n c (colimit_coin_pre i (existT2 _ _ Pr EX_Pr ds))).
Proof.
  intro n. depgen i.
  induction n; ss.
  i. destruct EX as [i' [Pr_i' EX]]. des.
  rewrite <-(colimit_coin_pre_c_diag_commute).
  Opaque colimit_coin_pre_obligation_1.
  rj2. unfold spemap. mcom.
  destruct (NT Tr (coin_unfold c)) eqn:Heqy.
  match goal with
  | |- container_rel _ _ (map _ ?x) =>
    destruct x eqn:Heqc
  end.
  ss. unfold sigTimply. ss.
  Transparent colimit_coin_pre_obligation_1.
  ss. des_ifs; swap 1 2.
  - exfalso. apply n0. destruct (cdes (ds i' Pr_i')) eqn:Heqc1.
    hexploit (EX i'  Pr_i'). { reflexivity. }
    intro Hrel. exists i'. exists Pr_i'. exists a0.
    i. unfold Ctn_to_F in Heqc. bj2 Heqc. ss. depdes Heqc.
    specialize (EX _ Pr_i'' R_i). rj2 EX. rewrite Heqy in EX.
    unfold coin_unfold, Ctn_to_F in EX. bj2 EX. inv EX. depdes H2. rename H0 into EUC. rename H1 into EQ1. rename x into EQ2.
    rj2 Hrel. rewrite Heqy in Hrel. unfold coin_unfold, Ctn_to_F in Hrel.
    bj2 Hrel. rewrite Heqc1 in Hrel. ss. inv Hrel. depdes EQ1 H3. rename H0 into EEUC'.
    exists f2.
    pose proof (@f_equal _ _ ex_to_node _ _ EQ2) as EQ2'. ss. rewrite EQ2'.
    rewrite node_ex_node. rewrite <- ccons_cdes. reflexivity.
  - rename x1 into i00. rename x2 into Pr_i00.
    unfold Ctn_to_F in Heqc. bj2 Heqc. ss. depdes Heqc.
    pose proof (Strongly_Connected i' i00) as SC.
    assert (x = x0). {
      des.
      - specialize (EX _ Pr_i00 SC). hexploit (e2 i00). { reflexivity. }
        intro exEQ. des.
        rj2 EX. rewrite Heqy in EX. rewrite exEQ in EX.
        unfold coin_unfold, Ctn_to_F in EX. bj2 EX. rewrite <- cdes_ccons in EX. ss. inv EX. reflexivity.
      - hexploit (EX i' Pr_i'). { reflexivity. } intro Hrel. pose proof (e2 _ Pr_i' SC) as exEQ. des.
        rj2 Hrel. rewrite Heqy in Hrel. unfold coin_unfold, Ctn_to_F in Hrel. bj2 Hrel. rewrite exEQ in Hrel. rewrite <- cdes_ccons in Hrel. ss. inv Hrel. ss.
    }
    subst. econs. i. des.
    + apply IHn; eauto. exists i00. split.
      * split; eauto. reflexivity.
      * i. des. des_ifs.
        unshelve epose proof (EX i'' Pr_i'' _) as EX'. {
          etransitivity; eauto. }
        rj2 EX'. rewrite Heqy in EX'. unfold coin_unfold, Ctn_to_F in EX'. bj2 EX'. rewrite e3 in EX'. rewrite <- cdes_ccons in EX'. ss. inv EX'. depdes H1 H2. ss.
    + apply IHn; ss.
      exists i'. split.
      { split; eauto. }
      i. des.
      des_ifs.
      specialize (EX i'' Pr_i'').
      hexploit EX. { ss. } i.
      rj2 H. rewrite Heqy in H. unfold coin_unfold, Ctn_to_F in H. bj2 H. rewrite e3 in H. rewrite <- cdes_ccons in H. ss. inv H. depdes H2 H3. ss.
Qed.

Theorem colimit_coin_pre_is_ub_eq_upto_coin {i : C.(speI)} : forall
  (Strongly_Connected : forall i1 i2, R i1 i2 \/ R i2 i1)
  (INH : inhabited I)
  (ds: I -> <[ C | i ]>)
  (c : <[ C | i ]>)
  (n : nat)
  (EX : exists (i' : I), forall (i'' : I) (LE : R i' i''), eq_upto_coin n c (ds i'')),
  eq_upto_coin n c (colimit_coin_pre i (existT2 _ _ (fun _ => True) (inhabited_to_exists INH) (fun i' _ => ds i'))).
Proof.
  i. apply colimit_coin_pre_is_ub_pre; ss.
  des. exists i'. split; auto.
Qed.

Theorem colimit_coin_is_ub_eq_upto_coin {i : C.(speI)} : forall
  (Strongly_Connected : forall i1 i2, R i1 i2 \/ R i2 i1)
  (default : <[ C | i ]>) (* for empty I *)
  (ds: I -> <[ C | i ]>)
  (c : <[ C | i ]>)
  (n : nat)
  (EX : exists (i' : I), forall (i'' : I) (LE : R i' i''), eq_upto_coin n c (ds i'')),
  eq_upto_coin n c (colimit_coin default ds).
Proof.
  i. unfold colimit_coin. des_ifs.
  - apply colimit_coin_pre_is_ub_eq_upto_coin; ss.
  - exfalso. apply n0. des; ss.
Qed.

End Colimit.