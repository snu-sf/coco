Require Import l0all ctt.
From Coq Require Import Arith Lia RelationClasses ChoiceFacts ClassicalFacts FinFun.
Require Import sflib.
(* Axioms *)
From Coq Require Import FunctionalExtensionality Classical ClassicalUniqueChoice.

Open Scope cocosym_scope.
(* productive *)

Definition productive_at {C D} (p : Rel2 (level C) (level D)) (n : level D) (f : cFun C D) :=
  forall (c1 c2 : <[ C ]>)
  (EQ : forall (m : level C), p m n -> eq_upto m c1 c2),
  eq_upto n (f c1) (f c2).

Lemma productive_at_inclusion {C D} (p1 p2 : Rel2 (level C) (level D))
    n (f : cFun C D) (PROD : productive_at p1 n f)
    (INC : p1 =R> p2) :
  productive_at p2 n f.
Proof.
  ii. eapply PROD. i. eapply EQ. eauto.
Qed.

Lemma productive_at_inclusion'' {C D} (p1 : Rel2 (level C) (level D))
  n (f : cFun C D) (PROD : productive_at p1 n f) :
  productive_at (fun m n => ~ (n <l= level_bot) /\ (p1 m n)) n f.
Proof.
  ii. destruct (classic (n <l= level_bot)).
  - eapply eq_upto_mon; eauto. eapply eq_upto_level_bot.
  - eapply PROD. i. eauto.
Qed.

Definition productive {C D} (p : Rel2 (level C) (level D)) (f : cFun C D) : Prop :=
  forall (n : level D), productive_at p n f.

Lemma productive_inclusion {C D} (p1 p2 : Rel2 (level C) (level D))
    (f : cFun C D) (PROD : productive p1 f)
    (INC : p1 =R> p2) :
  productive p2 f.
Proof.
  ii. eapply PROD. i. eapply EQ. eauto.
Qed.

Lemma productive_inclusion' {C D} (p1 p2 : Rel2 (level C) (level D))
  (f : cFun C D) (PROD : productive p1 f)
  (INC : p1 /R\ (fun _ n => is_effective n) =R> p2) :
  productive p2 f.
Proof.
  ii. destruct (classic (n <l= level_bot)).
  - eapply eq_upto_mon; eauto. eapply eq_upto_level_bot.
  - eapply PROD. i. eapply EQ. eapply INC. split; ss. apply not_lord_bot_is_effective; auto. ii; apply classic.
Qed.

Lemma productive_inclusion'' {C D} (p1 : Rel2 (level C) (level D))
  (f : cFun C D) (PROD : productive p1 f) :
  productive (fun m n => ~ (n <l= level_bot) /\ (p1 m n)) f.
Proof.
  intro n. eapply productive_at_inclusion''. auto.
Qed.

Definition rel_imply_semantic {C1 C2 : CTT}
  (R1 R2 : Rel2 (level C1) (level C2)) : Prop :=
  forall (f : cFun C1 C2)
  (PROD : productive R1 f),
  productive R2 f.
Notation "R1 =Rs> R2" := (rel_imply_semantic R1 R2) (at level 78, no associativity).
Definition rel_imply_semantic_at {C1 C2 : CTT}
  (R1 R2 : Rel2 (level C1) (level C2)) : Prop :=
  forall (f : cFun C1 C2)
  n
  (PROD : productive_at R1 n f),
  productive_at R2 n f.
Notation "R1 =Rsat> R2" := (rel_imply_semantic_at R1 R2) (at level 78, no associativity).

Lemma Rsat_imply_Rs {C1 C2 : CTT}
  (R1 R2 : Rel2 (level C1) (level C2)) :
  (R1 =Rsat> R2) -> (R1 =Rs> R2).
Proof.
  intros H_Rsat f PROD n. eapply H_Rsat. eauto.
Qed.

#[export] Program Instance rel_imply_semantic_at_Reflexive {A B} :
  Reflexive (@rel_imply_semantic_at A B).
Next Obligation.
  ss.
Qed.
#[export] Program Instance rel_imply_semantic_at_Transitive {A B} :
  Transitive (@rel_imply_semantic_at A B).
Next Obligation.
  unfold "=Rsat>" in *. i. auto.
Qed.

(* collective *)

Definition scollective_dominant {C} (Pr : (level C) -> Prop) (m : level C) : Prop :=
  forall bd (BDD : forall m', (Pr m') -> level_to_hlevel m' <hl= bd), level_to_hlevel m <hl= bd.

Definition semantic_collective_dominant {C} (Pr : (level C) -> Prop) (m : level C) : Prop :=
  forall c1 c2 (BDD : forall m', (Pr m') -> eq_upto m' c1 c2), eq_upto m c1 c2.

Lemma scollective_dominant_then_semantic_collective_dominant {C}
  (DFRR : DependentFunctionalRelReification) (EXMID : excluded_middle) (Pr : (level C) -> Prop) m :
  forall (SD : scollective_dominant Pr m), (semantic_collective_dominant Pr m).
Proof.
  unfold scollective_dominant, semantic_collective_dominant in *. i.
  destruct (@level_join_prop C DFRR EXMID (fun l => exists l', Pr l' /\ l = level_to_hlevel l'))
    as [level_join [hpLE [_ hequpto_EQUIV] ] ].
  apply eq_upto_heq_upto.
  assert (level_to_hlevel m <hl= level_join). {
    apply SD. i. apply hpord_hlord. apply hpLE. eauto. }
  eapply heq_upto_mon; eauto.
  apply -> hequpto_EQUIV. i. des. subst. apply eq_upto_heq_upto. auto.
Qed.

Definition rel_imply_domain_collective_domioffdeg {C1 C2 : CTT}
  (R1 R2 : Rel2 (level C1) (level C2)) : Prop :=
  forall m (NODROP : ~ m <l= level_bot) n (R1mn : R1 m n),
    scollective_dominant (fun x => R2 x n) m.
Notation "R1 =Rdcdod> R2" := (rel_imply_domain_collective_domioffdeg R1 R2) (at level 78, no associativity).

Theorem productive_at_Rdcdod {C1 C2 : CTT} :
  forall (R1 R1' : Rel2 (level C1) (level C2))
  (MON: R1 =Rdcdod> R1')
  (f1 : cFun C1 C2)
  n
  (PROD12 : productive_at R1 n f1),
  productive_at R1' n f1.
Proof.
  unfold productive_at in *. i.
  unfold "=Rdcdod>" in MON.
  apply PROD12. i.
  destruct (classic (m <l= level_bot)).
  - eapply eq_upto_mon; eauto. eapply eq_upto_level_bot.
  - specialize (MON _ H0 _ H). apply (scollective_dominant_then_semantic_collective_dominant dependent_unique_choice classic) in MON. eapply MON. i. eauto.
Qed.

Lemma Rdcdod_Rsat {C1 C2 : CTT}
  (R1 R2 : Rel2 (level C1) (level C2))
  (Rddod : R1 =Rdcdod> R2) :
  R1 =Rsat> R2.
Proof.
  unfold "=Rsat>" in *. i. eapply productive_at_Rdcdod; eauto.
Qed.

(* esurjective for effectively surjective *)
(* Definition esurjective {C1 C2 : CTT} (R : Rel2 (level C1) (level C2)) : Prop :=
  forall l, l <l= level_bot \/ exists m, R m l. *)

(* Standard (well-known) productivities *)

Definition trivialP {C D} : Rel2 (level C) (level D) :=
  fun n m => True.
Lemma trivial_productive {C D} (f : cFun C D) :
  productive trivialP f.
Proof.
  unfold trivialP. ii. enough (c1 = c2).
  - subst. reflexivity.
  - eapply full_eq_upto. i. eauto.
Qed.

(* uniformP *)

(* uniformP f =R> uniformP_G f =R> uniformP_G' f =Rsat> uniformP_G'' f =Rsat> uniformP f *)
(* uniformP_G'' f =Rsat> uniformP_G' f =R> uniformP_G f *)

(* used in goal *)
(* uniformP_G'' in v3 *)
Definition uniformP_G {C D} (f : nat -> option nat) : Rel2 (level C) (level D) := fun m n =>
  (forall (l : level_A D -> nat) (EQf0 : f 0 = None) (EQ : forall a, f (l a) = None) (UNIF : n <l= fun_to_level l),
    m <l= level_bot) /\
  (forall (l : level_A D -> nat) fl (EQf0 : match f 0 with | None => True | Some f0 => f0 <= fl end) (EQ : forall a, match f (l a) with | None => True | Some fl' => fl' <= fl end) (UNIF : n <l= fun_to_level l),
    m <l= level_each fl).

(* used in intermediate steps *)
Definition uniformP_G' {C D} (f : nat -> option nat) : Rel2 (level C) (level D) := fun m n =>
  (forall l, (n <l= level_each l) -> match (f l) with
    | None => m <l= level_bot
    | Some fl => m <l= level_each fl
    end) /\
  ((forall l, f l = None) -> m <l= level_bot) /\
  (forall max, (forall l fl, (f l = Some fl) -> fl <= max) -> m <l= level_each max).
(* Definition uniformP_G'' {C D} (f : nat -> option nat) : Rel2 (level C) (level D) := fun m n =>
  ~ (n <l= level_bot) /\ (uniformP_G' f m n). *)

(* used in hypothesis *)
Definition uniformP {C D} (f : nat -> option nat) : Rel2 (level C) (level D) :=
  fun m n => is_effective n /\
    ((exists f0, f 0 = Some f0 /\ m = level_each f0 /\ n <l= level_each 0) \/
    (exists (a : level_A D) fl, level_fun n a > 0 /\ f (level_fun n a) = Some fl /\ m = level_each fl)).

Definition op_monotone (f : nat -> option nat) : Prop :=
  forall (m n : nat) (LE : m <= n),
  f m = None \/ (exists m' n', f m = Some m' /\ f n = Some n' /\ m' <= n').
Definition op_monotone' (f : nat -> option nat) : Prop :=
  forall (m n : nat) (LE : m <= n) (m' : nat) (EQm : f m = Some m'),
  f n <> None /\ forall n' (EQn : f n = Some n'), m' <= n'.

Lemma op_monotone_then_op_monotone' (f : nat -> option nat)
  (MON' : op_monotone f) : op_monotone' f.
Proof.
  unfold op_monotone, op_monotone' in *. i. specialize (MON' _ _ LE).
  des; clarify. rewrite MON'0. split; ss.
  i. inv EQn. nia.
Qed.
Lemma op_monotone'_then_op_monotone (f : nat -> option nat)
  (MON' : op_monotone' f) : op_monotone f.
Proof.
  unfold op_monotone, op_monotone' in *. i. specialize (MON' _ _ LE).
  destruct (f m) as [fm|]; [right|left]; auto.
  destruct (MON' fm eq_refl) as [M1 M2].
  destruct (f n) as [fn|]; clarify.
  specialize (M2 _ eq_refl).
  do 2 eexists. ss.
Qed.

Definition op_diverge (f : nat -> option nat) : Prop :=
  forall (m : nat), exists (n : nat) (l : nat), f n = Some l /\ m <= l.


Lemma uniformP_GG'_R {C D} (f : nat -> option nat) (MON : op_monotone f) :
  (@uniformP_G C D f) =R> uniformP_G' f.
Proof.
  unfold uniformP_G, uniformP_G'. ii. des. splits; ss; i.
  - destruct (f l) as [fl|] eqn: EQfl.
    + eapply (R1ab0 (level_fun b)); eauto.
      * destruct (f 0) as [f0|] eqn:EQf0; auto. destruct (MON 0 l); try nia; clarify.
        des. clarify.
      * i. destruct (f (level_fun b a0)) eqn:EQfb; ss.
        destruct (MON (level_fun b a0) l); clarify.
        --eapply level_fun_lord_each. ss.
        --des. clarify.
      * eapply fun_to_level_level_fun.
    + eapply (R1ab (fun _ => l)); eauto.
      * destruct (MON 0 l); try nia; des; clarify.
      * rewrite <-level_each_fun_to_level. auto.
  - eapply (R1ab (level_fun b)); eauto. eapply fun_to_level_level_fun.
  - eapply (R1ab0 (level_fun b)).
    + des_ifs. eauto.
    + i. destruct (f (level_fun b a0)) eqn:EQfb; ss. eauto.
    + eapply fun_to_level_level_fun.
Qed.

Lemma uniformP_G'G_R {C D} (f : nat -> option nat) (MON : op_monotone f) :
  (@uniformP_G' C D f) =R> uniformP_G f.
Proof.
  unfold uniformP_G, uniformP_G'. ii. des. splits; ss; i.
  - destruct (classic (exists k, forall a, l a <= k)).
    + apply (wellorder_minimum_for_nat classic) in H. des.
      unshelve epose proof (R1ab x _) as R1ab. {
        etransitivity; eauto. rewrite level_each_fun_to_level.
        eapply fun_to_level_mon. ss. }
      des_ifs. destruct x as [|x]; clarify. exfalso.
      unshelve epose proof (not_all_ex_not _ _ (H0 x _)); try nia. des.
      assert (H1' : l n0 = S x). {
        specialize (H n0). nia. }
      clear H1. rewrite <-H1' in Heq.
      specialize (EQ n0). clarify.
    + eapply R1ab0. i. pose proof (not_ex_all_not _ _ H l0) as H'. ss.
      pose proof (not_all_ex_not _ _ H') as H''. des. clear H H'.
      destruct (MON l0 (l n)); try nia; clarify. des. rewrite EQ in H0. clarify.
  - destruct (classic (exists k, forall a, l a <= k)).
    + apply (wellorder_minimum_for_nat classic) in H. des.
      assert (UNIF' : b <l= level_each x). {
        etransitivity; eauto. rewrite level_each_fun_to_level.
        eapply fun_to_level_mon. eauto. }
      destruct x.
      * specialize (R1ab 0 UNIF'). des_ifs.
        --etransitivity; eauto. eapply each_lord_mon. ss.
        --etransitivity; eauto. eapply level_bot_min.
      * assert (exists aa, l aa = S x). {
          hexploit (H0 x); try nia; i. clear H0.
          pose proof (not_all_ex_not _ _ H1) as H1'. clear H1. ss.
          destruct H1' as [ld H1']. exists ld. specialize (H ld). nia. }
        des. clear H0 H UNIF EQf0. rewrite <-H1 in *. clear H1.
        specialize (EQ aa). specialize (R1ab _ UNIF').
        destruct (f (l aa)).
        --etransitivity; eauto. eapply each_lord_mon. ss.
        --etransitivity; eauto. eapply level_bot_min.
    + eapply R1ab1. i. pose proof (not_ex_all_not _ _ H l0) as H'. clear H. ss.
      pose proof (not_all_ex_not _ _ H') as H. clear H'. ss. des.
      specialize (EQ n). destruct (MON l0 (l n)); try nia; clarify.
      des. rewrite H0 in H1. inv H1. rewrite H2 in EQ. nia.
Qed.

Lemma uniformP_HG_R {C D} f (MON : op_monotone f) :
  @uniformP C D f =R> uniformP_G f.
Proof.
  ii. eapply uniformP_G'G_R; ss.
  unfold uniformP_G', uniformP in *.
  des; split; try solve [apply is_effective_not_lord_bot; ss]; i; subst; des_ifs.
  - hexploit (MON 0 l); try nia. i; des; clarify.
    apply each_lord_mon; auto.
  - hexploit (MON 0 l); try nia. i; des; clarify.
  - splits; i.
    + specialize (H 0). clarify.
    + specialize (H 0 _ R1ab0). apply each_lord_mon; auto.
  - hexploit (MON (level_fun b a0) l); try nia.
    + apply level_fun_lord_each. ss.
    +  i; des; clarify. apply each_lord_mon; auto.
  - hexploit (MON (level_fun b a0) l); try nia.
    + apply level_fun_lord_each. ss.
    + i; des; clarify.
  - splits; i.
    + specialize (H (level_fun b a0)). clarify.
    + specialize (H (level_fun b a0) _ R1ab1). apply each_lord_mon; auto.
Qed.
Lemma uniformP_HG_at {C D} f (MON : op_monotone f) :
  (@uniformP C D f) =Rsat> (uniformP_G f).
Proof.
  ii. eapply productive_at_inclusion; eauto.
  eapply uniformP_HG_R. ss.
Qed.
Lemma uniformP_HG {C D} f (MON : op_monotone f) (ff : cFun C D) (PROD : productive (uniformP f) ff) :
  productive (uniformP_G f) ff.
Proof.
  eapply productive_inclusion; eauto.
  eapply uniformP_HG_R. ss.
Qed.

Lemma uniformP_GH_at {C D} f (MON : op_monotone f) :
  (@uniformP_G C D f) =Rsat> (uniformP f).
Proof.
  etransitivity. {
    intros ff n PROD. eapply productive_at_inclusion; eauto.
    eapply uniformP_GG'_R. auto. }
  etransitivity. {
    intros ff n. eapply productive_at_inclusion''. }
  eapply Rdcdod_Rsat.
  unfold uniformP_G', uniformP in *.
  ii. des.

  assert (forall x fx,
      (f (S x) = Some fx) ->
      (exists a : level_A D, S x <= level_fun n a) ->
      level_to_hlevel (level_each fx) <hl= bd) as HLE. {
    intros x fx EQfx [a LE].
    destruct (MON (S x) (level_fun n a) LE); clarify.
    des. rewrite H in EQfx. inv EQfx.
    etransitivity. instantiate (1 := level_to_hlevel (level_each n')).
    { apply lord_hlord. apply each_lord_mon. eauto. }
    eapply BDD. split.
    - apply (not_lord_bot_is_effective classic); auto.
    - right. exists a, n'. split; ss. nia.
  }

  destruct (classic (exists l, n <l= level_each l)).
  - apply (wellorder_minimum_for_nat classic) in H.
    des. specialize (R1mn0 x H). destruct (f x) as [fx|] eqn:EQfx; clarify.
    destruct x.
    + etransitivity; [eapply lord_hlord; eapply R1mn0|].
      eapply BDD. split.
        * apply (not_lord_bot_is_effective classic); auto.
        * left. exists fx. split; ss.
    + clear H. enough (exists a, S x <= level_fun n a) as G. {
        etransitivity; [eapply lord_hlord; eauto|].
        eapply HLE; eauto. }
      apply NNPP. intro N. pose proof (not_ex_all_not _ _ N) as N'. ss.
      unshelve eapply (H0 x _). {nia. }
      eapply lord_each_level_fun. i. specialize (N' a). nia.

  - pose proof (not_ex_all_not _ _ H) as H'. clear H. ss.
    assert (forall x fx, (f (S x) = Some fx) -> level_to_hlevel (level_each fx) <hl= bd) as HLE'. { clear R1mn0 R1mn1 R1mn2 NODROP.
      i. specialize (H' (S x)). eapply HLE; eauto.
      apply NNPP. intros N. pose proof (not_ex_all_not _ _ N) as N'. ss.
      eapply H'. eapply lord_each_level_fun.
      i. specialize (N' a). nia.
    } clear H' R1mn0 R1mn HLE.
    destruct (classic (op_diverge f)) as [DIV | NDIV].
    + eapply hord_infinity.
      intro fx. specialize (DIV fx). des.
      hexploit (MON n0 (S n0)); try nia. i.
      des; clarify.
      etransitivity; eauto. eapply lord_hlord. eapply each_lord_mon. nia.
    + pose proof (not_all_ex_not _ _ NDIV) as NDIV'. ss. clear NDIV.
      eapply (wellorder_minimum_for_nat classic) in NDIV'. des.
      destruct x.
      * etransitivity; [|eapply hlevel_bot_min].
        rewrite hlevel_bot_level_bot. eapply lord_hlord.
        apply R1mn1. i.
        pose proof (not_ex_all_not _ _ NDIV' l) as NDIV. ss. clear NDIV'.
        destruct (f l); ss.
        exfalso. eapply (not_ex_all_not _ _ NDIV). split; ss. nia.
      * unshelve epose proof (R1mn2 x _) as R1mn2. {
          i. eapply NNPP. ii. eapply NDIV'. exists l, fl. split; ss. nia. }
        etransitivity; [eapply lord_hlord; eapply R1mn2|].
        enough (G : exists l, f (S l) = Some x). {
          des. eapply HLE'. eauto. }
        apply NNPP. intro N. eapply (NDIV'0 x); try nia. ii. des.
        hexploit (MON n0 (S n0)); try nia. i. des; clarify.
        eapply NDIV'. exists (S n0), n'. split; ss.
        enough (n' <> x). {nia. }
        epose proof (not_ex_all_not _ _ N n0) as N'. clear N. ss.
        rewrite H2 in N'. ii. subst. clarify.
Qed.
Lemma uniformP_GH {C D} f (MON : op_monotone f) (ff : cFun C D) (PROD : productive (uniformP_G f) ff) :
  productive (uniformP f) ff.
Proof.
  ii. specialize (PROD n). eapply uniformP_GH_at; eauto.
Qed.

Lemma uniformP_HG'_at {C D} n f (MON : op_monotone f) (ff : cFun C D) (PROD : productive_at (uniformP f) n ff) :
  productive_at (uniformP_G' f) n ff.
Proof.
  eapply uniformP_HG_at in PROD; ss. eapply productive_at_inclusion; eauto.
  eapply uniformP_GG'_R; ss.
Qed.

Lemma uniformP_HG' {C D} f (MON : op_monotone f) (ff : cFun C D) (PROD : productive (uniformP f) ff) :
  productive (uniformP_G' f) ff.
Proof.
  intro n. eapply uniformP_HG'_at; eauto.
Qed.

Lemma uniformP_G'H_at {C D} n f (MON : op_monotone f) (ff : cFun C D) (PROD : productive_at (uniformP_G' f) n ff) :
  productive_at (uniformP f) n ff.
Proof.
  eapply uniformP_GH_at; ss. eapply productive_at_inclusion; eauto.
  eapply uniformP_G'G_R; ss.
Qed.
Lemma uniformP_G'H {C D} f (MON : op_monotone f) (ff : cFun C D) (PROD : productive (uniformP_G' f) ff) :
  productive (uniformP f) ff.
Proof.
  intro n. eapply uniformP_G'H_at; eauto.
Qed.

(* Z-productivities *)

Definition consume (k: nat) : nat -> option nat :=
  fun (n : nat) => Some (n + k).
Definition produce (k: nat) : nat -> option nat :=
  fun (n : nat) => if k <=? n then Some (n - k) else None.
Definition produce0 : nat -> option nat :=
  fun (n : nat) => Some n.
Definition produce1 : nat -> option nat :=
  fun (n : nat) => match n with | O => None | S n' => Some n' end.

Lemma consume_monotone :
  forall m:nat, op_monotone (consume m).
Proof.
  unfold op_monotone. i. right. do 2 eexists. splits; ss. nia.
Qed.

Lemma produce_monotone :
  forall k:nat, op_monotone (produce k).
Proof.
  unfold op_monotone, produce. i.
  destruct (k<=?m) eqn: Le1; destruct (k<=?n) eqn: Le2.
  - right. do 2 eexists. splits; ss. nia.
  - right. do 2 eexists. splits; ss.
    apply Nat.leb_le in Le1. apply Nat.leb_nle in Le2. nia.
  - left. ss.
  - left. ss.
Qed.

Lemma produce0_eq : produce0 = produce 0.
Proof.
  unfold produce0, produce. extensionality x. ss. f_equal. nia.
Qed.
Lemma produce0_eq' : produce0 = consume 0.
Proof.
  unfold produce0, consume. extensionality x. ss. f_equal. nia.
Qed.
Lemma produce0_monotone :
  op_monotone produce0.
Proof.
  rewrite produce0_eq. apply produce_monotone.
Qed.

Lemma produce1_eq : produce1 = produce 1.
Proof.
  unfold produce1, produce. extensionality x. ss. des_ifs. f_equal. nia.
Qed.
Lemma produce1_monotone :
  op_monotone produce1.
Proof.
  unfold op_monotone. i. destruct m; [left|right]; ss.
  destruct n; try nia.
  do 2 eexists. splits; ss. nia.
Qed.

(* caseP *)

(* for hypothesis *)
Definition caseP {C1 C2 D} (p1 : Rel2 (level C1) (level D)) (p2 : Rel2 (level C2) (level D)) : Rel2 (level (C1 [*] C2)) (level D) := fun m n =>
  exists m' (EQ : m = Some m'), (p1 (m' true) n /\ p2 (m' false) n) \/ (p1 (m' true) n /\ m' false = level_bot) \/ (p2 (m' false) n /\ m' true = level_bot).
(* for goal *)
Definition caseP_G {C1 C2 D} (p1 : Rel2 (level C1) (level D)) (p2 : Rel2 (level C2) (level D)) : Rel2 (level (C1 [*] C2)) (level D) := fun m n =>
  forall m' (EQ : m = Some m'), (forall (NLE : ~m' true <l= level_bot), p1 (m' true) n) /\ (forall (NLE : ~m' false <l= level_bot), p2 (m' false) n).

Lemma caseP_HG_R {C1 C2 D} (p1 : Rel2 (level C1) (level D)) (p2 : Rel2 (level C2) (level D)) :
  (@caseP C1 C2 D p1 p2) =R> caseP_G p1 p2.
Proof.
  unfold caseP, caseP_G. ii.
  split; i; subst; des; inversion EQ; subst; eauto; exfalso; apply NLE; rewrite R1ab0; reflexivity.
Qed.

Lemma caseP_preserves_at {C1 C2 D} (p1 p1' : Rel2 (level C1) (level D)) (p2 p2' : Rel2 (level C2) (level D))
  (AT1 : p1 =Rsat> p1') (AT2 : p2 =Rsat> p2') :
  caseP p1 p2 =Rsat> caseP p1' p2'.
Proof.
  unfold "=Rsat>", productive_at, caseP in *. i.
  destruct c1 as [c11 c12]. destruct c2 as [c21 c22]. fold (@cttType) in c11, c12, c21, c22.
  etransitivity. instantiate (1 := f (c21, c12)).
  - apply (AT1 (fun c1 => f (c1, c12))); i.
    + apply PROD; i. des; subst.
      * specialize (EQ0 (m' true)). rewrite_eq_upto. ss.
        split; try reflexivity. eauto.
      * specialize (EQ0 (m' true)). rewrite_eq_upto. ss.
        split; try reflexivity. eauto.
      * specialize (EQ0 (m' true)). rewrite_eq_upto. ss.
        split; try reflexivity. rewrite H0. apply eq_upto_level_bot.
    + unshelve hexploit EQ.
      * apply Some. intro a. destruct a. exact m. exact level_bot.
      * eexists. exists eq_refl. eauto.
      * i. rewrite_eq_upto in H0. ss. des. auto.
  - apply (AT2 (fun c2 => f (c21, c2))); i.
    + apply PROD; i. des; subst.
      * specialize (EQ0 (m' false)). rewrite_eq_upto. ss.
        split; try reflexivity. eauto.
      * specialize (EQ0 (m' false)). rewrite_eq_upto. ss.
        split; try reflexivity. rewrite H0. apply eq_upto_level_bot.
      * specialize (EQ0 (m' false)). rewrite_eq_upto. ss.
        split; try reflexivity. eauto.
    + unshelve hexploit EQ.
      * apply Some. intro a. destruct a. exact level_bot. exact m.
      * eexists. exists eq_refl. eauto.
      * i. rewrite_eq_upto in H0. ss. des. auto.
Qed.
Lemma caseP_preserves {C1 C2 D} (p1 p1' : Rel2 (level C1) (level D)) (p2 p2' : Rel2 (level C2) (level D))
  (AT1 : p1 =Rs> p1') (AT2 : p2 =Rs> p2') :
  caseP p1 p2 =Rs> caseP p1' p2'.
Proof.
  unfold "=Rs>", productive, productive_at, caseP in *. i.
  destruct c1 as [c11 c12]. destruct c2 as [c21 c22]. fold (@cttType) in c11, c12, c21, c22.
  etransitivity. instantiate (1 := f (c21, c12)).
  - apply (AT1 (fun c1 => f (c1, c12))); i.
    + apply PROD; i. des; subst.
      * specialize (EQ0 (m' true)). rewrite_eq_upto. ss.
        split; try reflexivity. eauto.
      * specialize (EQ0 (m' true)). rewrite_eq_upto. ss.
        split; try reflexivity. eauto.
      * specialize (EQ0 (m' true)). rewrite_eq_upto. ss.
        split; try reflexivity. rewrite H0. apply eq_upto_level_bot.
    + unshelve hexploit EQ.
      * apply Some. intro a. destruct a. exact m. exact level_bot.
      * eexists. exists eq_refl. eauto.
      * i. rewrite_eq_upto in H0. ss. des. auto.
  - apply (AT2 (fun c2 => f (c21, c2))); i.
    + apply PROD; i. des; subst.
      * specialize (EQ0 (m' false)). rewrite_eq_upto. ss.
        split; try reflexivity. eauto.
      * specialize (EQ0 (m' false)). rewrite_eq_upto. ss.
        split; try reflexivity. rewrite H0. apply eq_upto_level_bot.
      * specialize (EQ0 (m' false)). rewrite_eq_upto. ss.
        split; try reflexivity. eauto.
    + unshelve hexploit EQ.
      * apply Some. intro a. destruct a. exact level_bot. exact m.
      * eexists. exists eq_refl. eauto.
      * i. rewrite_eq_upto in H0. ss. des. auto.
Qed.

Lemma caseP_HG_at {C1 C2 D} (p1 : Rel2 (level C1) (level D)) (p2 : Rel2 (level C2) (level D)) :
  caseP p1 p2 =Rsat> caseP_G p1 p2.
Proof.
  intros f n H. eapply productive_at_inclusion; eauto.
  apply caseP_HG_R.
Qed.
Lemma caseP_HG {C1 C2 D} (p1 : Rel2 (level C1) (level D)) (p2 : Rel2 (level C2) (level D)) :
  caseP p1 p2 =Rs> caseP_G p1 p2.
Proof.
  intros f n H. eapply caseP_HG_at; eauto.
Qed.

Lemma caseP_GH_at {C1 C2 D} (p1 : Rel2 (level C1) (level D)) (p2 : Rel2 (level C2) (level D)) :
  caseP_G p1 p2 =Rsat> caseP p1 p2.
Proof.
  ii. apply PROD. i. destruct m; [| ss].
  unfold caseP_G in H. des.
  destruct (classic (l true <l= level_bot));
  destruct (classic (l false <l= level_bot)).
  - rewrite_eq_upto. ss. split; eapply eq_upto_mon; eauto; apply eq_upto_level_bot.
  - rewrite_eq_upto. ss. split.
    + eapply eq_upto_mon; eauto; apply eq_upto_level_bot.
    + unshelve hexploit EQ.
      * apply Some. intro. destruct a. exact level_bot. exact (l false).
      * unfold caseP. eexists. exists eq_refl. right; right. split; ss.
        specialize (H l eq_refl). des; eauto.
      * i. rewrite_eq_upto in H2. ss. des; ss.
  - rewrite_eq_upto. ss. split.
    + unshelve hexploit EQ.
      * apply Some. intro. destruct a. exact (l true). exact level_bot.
      * unfold caseP. eexists. exists eq_refl. right; left. split; ss.
        specialize (H l eq_refl). des; eauto.
      * i. rewrite_eq_upto in H2. ss. des; ss.
    + eapply eq_upto_mon; eauto; apply eq_upto_level_bot.
  - apply EQ. unfold caseP. eexists. exists eq_refl.
    left. pose proof (H l eq_refl). des; eauto.
Qed.
Lemma caseP_GH {C1 C2 D} (p1 : Rel2 (level C1) (level D)) (p2 : Rel2 (level C2) (level D)) :
  caseP_G p1 p2 =Rs> caseP p1 p2.
Proof.
  intros f n H. eapply caseP_GH_at; eauto.
Qed.

Lemma caseP_GH2_at {C1 C2 D} (p1 p1' : Rel2 (level C1) (level D)) (p2 p2' : Rel2 (level C2) (level D))
  (AT1 : p1 =Rsat> p1') (AT2 : p2 =Rsat> p2') :
  caseP_G p1 p2 =Rsat> caseP p1' p2'.
Proof.
  intros f n PROD. apply caseP_GH_at in PROD.
  eapply caseP_preserves_at; eauto.
Qed.
Lemma caseP_GH2 {C1 C2 D} (p1 p1' : Rel2 (level C1) (level D)) (p2 p2' : Rel2 (level C2) (level D))
  (AT1 : p1 =Rs> p1') (AT2 : p2 =Rs> p2') :
  caseP_G p1 p2 =Rs> caseP p1' p2'.
Proof.
  intros f PROD. apply caseP_GH in PROD.
  eapply caseP_preserves; eauto.
Qed.


(* asymptotically_stabilizes : smooth near infinity *)

Definition weakly_asymptotically_stabilizes {C1 C2 : CTT} (R : Rel2 (level C1) (level C2)) : Prop :=
  forall l, (exists m, l <l= level_each m) \/
    (forall n0, exists n0', n0 <= n0' /\ forall n (Rel : R n (level_each n0')), R n l).
  (* forall l, (exists m, @lord C2 l (level_each m)) \/ (forall n0, exists n'' (n' : nat), @lord C2 (level_each n0) n'' /\ @lord C2 n'' (level_each n') /\ forall m, R m n'' -> exists m', @lord C1 m m' /\ R m' l). *)
Definition asymptotically_stabilizes {C1 C2 : CTT} (R : Rel2 (level C1) (level C2)) : Prop :=
  forall l, (exists m, l <l= level_each m) \/
    (forall a n (LT : 0 < level_fun l a) (Rel : R n (level_each (level_fun l a))), R n l).
Definition strongly_asymptotically_stabilizes {C1 C2 : CTT} (R : Rel2 (level C1) (level C2)) : Prop := (* for test *)
  forall l, (forall a n (LT : 0 < level_fun l a) (Rel : R n (level_each (level_fun l a))), R n l).

Lemma asymptotically_stabilizes_then_weakly_asymptotically_stabilizes {C1 C2 : CTT} (R : Rel2 (level C1) (level C2))
  (AS : asymptotically_stabilizes R) : weakly_asymptotically_stabilizes R.
Proof.
  unfold asymptotically_stabilizes, weakly_asymptotically_stabilizes in *. i. specialize (AS l).
  des; eauto. destruct (classic (exists m : nat, l <l= level_each m)) as [EM|EM]; eauto.
  right. i.
  assert (exists a, S n0 <= level_fun l a). {
    apply NNPP. intro N. apply EM. exists n0. apply lord_each_level_fun. i.
    pose proof (not_ex_all_not _ _ N a) as N'. ss. nia. }
  des. exists (level_fun l a). split; try nia. i. eapply AS; eauto. nia.
Qed.

Lemma strongly_asymptotically_stabilizes_then_asymptotically_stabilizes {C1 C2 : CTT} (R : Rel2 (level C1) (level C2))
  (AS : strongly_asymptotically_stabilizes R) : asymptotically_stabilizes R.
Proof.
  unfold strongly_asymptotically_stabilizes, asymptotically_stabilizes in *. i. right. eauto.
Qed.

(* Rsat version seems impossible *)
Lemma weakly_asymptotically_stabilizes_R_preserved {C1 C2 : CTT} (R1 R2 : Rel2 (level C1) (level C2)) :
  forall (Impl1 : R1 =R> R2) (Impl2 : R2 =R> R1)
    (was : weakly_asymptotically_stabilizes R1),
  weakly_asymptotically_stabilizes R2.
Proof.
  unfold weakly_asymptotically_stabilizes. i.
  destruct (was l); [left|right]; auto.
  i. specialize (H n0). des; eexists; split; eauto.
Qed.
Lemma asymptotically_stabilizes_R_preserved {C1 C2 : CTT} (R1 R2 : Rel2 (level C1) (level C2)) :
  forall (Impl1 : R1 =R> R2) (Impl2 : R2 =R> R1)
    (was : asymptotically_stabilizes R1),
  asymptotically_stabilizes R2.
Proof.
  unfold asymptotically_stabilizes. i.
  destruct (was l); [left|right]; auto.
  i. eauto.
Qed.
Lemma strongly_asymptotically_stabilizes_R_preserved {C1 C2 : CTT} (R1 R2 : Rel2 (level C1) (level C2)) :
  forall (Impl1 : R1 =R> R2) (Impl2 : R2 =R> R1)
    (was : strongly_asymptotically_stabilizes R1),
  strongly_asymptotically_stabilizes R2.
Proof.
  unfold strongly_asymptotically_stabilizes. i. eauto.
Qed.


Lemma trivialP_asymptotically_stabilizes {C1 C2 : CTT} :
  asymptotically_stabilizes (@trivialP C1 C2).
Proof.
  ii. right. i. ss.
Qed.
Lemma trivialP_weakly_asymptotically_stabilizes {C1 C2 : CTT} :
  weakly_asymptotically_stabilizes (@trivialP C1 C2).
Proof.
  apply asymptotically_stabilizes_then_weakly_asymptotically_stabilizes. apply trivialP_asymptotically_stabilizes.
Qed.

Lemma uniformP_G'_strongly_asymptotically_stabilizes {C D} (f : nat -> option nat) (MON : op_monotone f) :
  strongly_asymptotically_stabilizes (@uniformP_G' C D f).
Proof.
  ii. unfold uniformP_G' in *. des. splits; ii; des_ifs; auto.
  - specialize (Rel l0). rewrite Heq in Rel. apply Rel.
    apply each_lord_mon. apply level_fun_lord_each. ss.
  - specialize (Rel l0). rewrite Heq in Rel. apply Rel.
    apply each_lord_mon. apply level_fun_lord_each. ss.
Qed.

Lemma uniformP_G_strongly_asymptotically_stabilizes {C D} (f : nat -> option nat) (MON : op_monotone f) :
  strongly_asymptotically_stabilizes (@uniformP_G C D f).
Proof.
  eapply strongly_asymptotically_stabilizes_R_preserved.
  - eapply uniformP_G'G_R. auto.
  - eapply uniformP_GG'_R. auto.
  - eapply uniformP_G'_strongly_asymptotically_stabilizes. auto.
Qed.
Lemma uniformP_G_asymptotically_stabilizes {C D} (f : nat -> option nat) (MON : op_monotone f) :
  asymptotically_stabilizes (@uniformP_G C D f).
Proof.
  eapply strongly_asymptotically_stabilizes_then_asymptotically_stabilizes.
  eapply uniformP_G_strongly_asymptotically_stabilizes. auto.
Qed.
Lemma uniformP_G_weakly_asymptotically_stabilizes {C D} (f : nat -> option nat) (MON : op_monotone f) :
  weakly_asymptotically_stabilizes (@uniformP_G C D f).
Proof.
  apply asymptotically_stabilizes_then_weakly_asymptotically_stabilizes.
  apply uniformP_G_asymptotically_stabilizes; auto.
Qed.

Lemma uniformP_strongly_asymptotically_stabilizes {C D} (f : nat -> option nat) :
  strongly_asymptotically_stabilizes (@uniformP C D f).
Proof.
  ii. unfold uniformP in *.
  split.
  - eapply positive_level_fun_effective; eauto.
  - des; [left|right]; subst.
    + eexists. splits; eauto. eapply (each_lord_mon_inv a) in Rel2. nia.
    + rewrite level_fun_each in Rel0, Rel1. eauto.
Qed.
Lemma uniformP_asymptotically_stabilizes {C D} (f : nat -> option nat) :
  asymptotically_stabilizes (@uniformP C D f).
Proof.
  eapply strongly_asymptotically_stabilizes_then_asymptotically_stabilizes.
  eapply uniformP_strongly_asymptotically_stabilizes.
Qed.
Lemma uniformP_weakly_asymptotically_stabilizes {C D} (f : nat -> option nat) :
  weakly_asymptotically_stabilizes (@uniformP C D f).
Proof.
  apply asymptotically_stabilizes_then_weakly_asymptotically_stabilizes. apply uniformP_asymptotically_stabilizes.
Qed.

Lemma caseP_strongly_asymptotically_stabilizes {C1 C2 D} (p1 : Rel2 (level C1) (level D)) (p2 : Rel2 (level C2) (level D))
  (AS1 : strongly_asymptotically_stabilizes p1) (AS2 : strongly_asymptotically_stabilizes p2) : strongly_asymptotically_stabilizes (caseP p1 p2).
Proof.
  unfold strongly_asymptotically_stabilizes in *. i.
  specialize (AS1 l). specialize (AS2 l). des; eauto.
  i. unfold caseP in *. des; subst; eexists; exists eq_refl; eauto.
Qed.

Lemma caseP_asymptotically_stabilizes {C1 C2 D} (p1 : Rel2 (level C1) (level D)) (p2 : Rel2 (level C2) (level D))
  (AS1 : asymptotically_stabilizes p1) (AS2 : asymptotically_stabilizes p2) : asymptotically_stabilizes (caseP p1 p2).
Proof.
  unfold asymptotically_stabilizes in *. i.
  specialize (AS1 l). specialize (AS2 l). des; eauto.
  right. i. unfold caseP in *. des; subst; eexists; exists eq_refl; eauto.
Qed.

Lemma caseP_G_strongly_asymptotically_stabilizes {C1 C2 D} (p1 : Rel2 (level C1) (level D)) (p2 : Rel2 (level C2) (level D))
  (AS1 : strongly_asymptotically_stabilizes p1) (AS2 : strongly_asymptotically_stabilizes p2) : strongly_asymptotically_stabilizes (caseP_G p1 p2).
Proof.
  unfold strongly_asymptotically_stabilizes in *. i.
  specialize (AS1 l). specialize (AS2 l). des; eauto.
  i. unfold caseP_G in *. i.
  specialize (Rel m' EQ). des. split; eauto.
Qed.

Lemma caseP_G_asymptotically_stabilizes {C1 C2 D} (p1 : Rel2 (level C1) (level D)) (p2 : Rel2 (level C2) (level D))
  (AS1 : asymptotically_stabilizes p1) (AS2 : asymptotically_stabilizes p2) : asymptotically_stabilizes (caseP_G p1 p2).
Proof.
  unfold asymptotically_stabilizes in *. i.
  specialize (AS1 l). specialize (AS2 l). des; eauto.
  right. i. unfold caseP_G in *. i.
  specialize (Rel m' EQ). des. split; eauto.
Qed.

(* About asymptotically_stabilizes for Finite dimension *)
Lemma findim_max {D} (FIN : Finite (level_A D)) (l : level D) :
  exists max, forall a, level_fun l a <= max.
Proof.
  unfold Finite in FIN. des.
  exists (List.list_max (List.map (level_fun l) l0)).
  i. apply list_max_sound. apply List.in_map_iff. eauto.
Qed.
Lemma findim_asymptotically_stabilizes {C D} (FIN : Finite (level_A D)) (p : Rel2 (level C) (level D)) :
  asymptotically_stabilizes p.
Proof.
  ii. left.
  pose proof (findim_max FIN l); des.
  exists max. apply lord_each_level_fun; ss.
Qed.

