Require Import coco RISPFunctor_spmu spmuCTT stream.
Require Import IndefiniteDescription.
Open Scope cocosym_scope.

Module Type ProcessorType.
  Parameter processor : Type -> Type -> Type.
  Parameter punfold : forall {A B : Type}, processor A B -> spmu A B (processor A B).
  Parameter pfold : forall {A B : Type}, spmu A B (processor A B) -> processor A B.
  Parameter punfoldpfold_simpl : forall (A B : Type) (x : spmu A B (processor A B)), punfold (pfold x) = x.
  Parameter pfoldpunfold_simpl : forall (A B : Type) (x : processor A B), pfold (punfold x) = x.
  Parameter processor_bisim_then_eq : forall {A B : Type}
    (Q : processor A B -> processor A B -> Prop)
    (Q_cond : forall (p1 p2 : processor A B) (Q_rel : Q p1 p2),
      match @cspmu_unfold A B (processor A B) (punfold p1), @cspmu_unfold A B (processor A B) (punfold p2) with
      | inl f1, inl f2 => forall a, Q (pfold (f1 a)) (pfold (f2 a))
      | inr bc1, inr bc2 => bc1 = bc2
      | _, _ => False
      end)
    (p1 p2 : processor A B)
    (Q_rel : Q p1 p2),
    p1 = p2.
  Tactic Notation "cosimpl_processor" :=
    repeat match goal with
    | |- context[@punfold ?A ?B (@pfold _ _ ?b)] =>
      rewrite (@punfoldpfold_simpl A B)
    | |- context[@pfold ?A ?B (@punfold _ _ ?b)] =>
      rewrite (@pfoldpunfold_simpl A B)
    end.
  Tactic Notation "cosimpl_processor" "in" ident(H) :=
    repeat match type of H with
    | context[@punfold ?A ?B (@pfold _ _ ?b)] =>
      rewrite (@punfoldpfold_simpl A B) in H
    | context[@pfold ?A ?B (@punfold _ _ ?b)] =>
      rewrite (@pfoldpunfold_simpl A B) in H
    end.
End ProcessorType.

Module ProcessorImpl.

Definition processorR (A B : Type) : cRawU := ρ (SpmuSTTU A B IdentSTTU).
Arguments processorR : simpl never.
Definition processor (A B : Type) := <[ processorR A B ]>.
Arguments processor : simpl never.

Definition punfold {A B : Type} : processorR A B --> SpmuCTT A B (processorR A B) :=
  (processorR A B).(cunfoldU).
Definition pfold {A B : Type} : SpmuCTT A B (processorR A B) --> processorR A B :=
  (processorR A B).(cfoldU).
Hint Unfold punfold : cococonsdes.
Hint Unfold pfold : cococonsdes.

Lemma punfoldpfold_simpl {A B : Type} (b : <[ SpmuCTT A B (processorR A B) ]>) : punfold (pfold b) = b.
Proof. coauto. Qed.
Lemma pfoldpunfold_simpl {A B : Type} (b : <[ processorR A B ]>) : pfold (punfold b) = b.
Proof. coauto. Qed.

Lemma productive_punfold {A B : Type} : productive (uniformP (consume 1)) (@punfold A B).
Proof. coauto. Qed.
Lemma productive_pfold {A B : Type} : productive (uniformP (produce 1)) (@pfold A B).
Proof. coauto. Qed.
Hint Extern 0 (productive _ punfold) => (aprd @productive_punfold) : cocoprd.
Hint Extern 0 (productive _ pfold) => (aprd @productive_pfold) : cocoprd.

Lemma processor_bisim_then_eq {A B : Type}
  (Q : <[ processorR A B ]> -> <[ processorR A B ]> -> Prop)
  (Q_cond : forall (p1 p2 : <[ processorR A B ]>) (Q_rel : Q p1 p2),
    match cspmu_unfold (punfold p1), cspmu_unfold (punfold p2) with
    | inl f1, inl f2 => forall a, Q (pfold (f1 a)) (pfold (f2 a))
    | inr bc1, inr bc2 => bc1 = bc2
    | _, _ => False
    end) :
  forall (p1 p2 : <[ processorR A B ]>) (Q_rel : Q p1 p2),
  p1 = p2.
Proof.
  i. rewrite <- (bsmU_eq_equiv p1 p2). depgen p2 p1. pcofix CIH.
  i. pfold. cobsm_help.
  match goal with | |- sprel _ ?x _ => remember x end.
  depgen p2 p1.
  induction c; i.
  - pose proof (Q_cond _ _ Q_rel). des_ifs.
    + pose proof (f_equal cspmu_fold Heq). pose proof (f_equal cspmu_fold Heq0). rewrite cspmu_fold_unfold in H1, H2. ss.
      rewrite <- Heqc in H1. depdes H1.
      rewrite H2. econs. i. pose proof (H0 a).
      pose proof (Q_cond _ _ H1). repeat rewrite cunfoldU_cfoldU in H3. des_ifs.
      * pose proof (f_equal cspmu_fold Heq1). pose proof (f_equal cspmu_fold Heq2). rewrite cspmu_fold_unfold in H4, H5. ss.
        specialize (H a (cfoldU (processorR A B) (c a))). hexploit H.
        { rewrite cunfoldU_cfoldU. ss. }
        { apply H1. }
        { rewrite cunfoldU_cfoldU. ss. }
      * pose proof (f_equal cspmu_fold Heq1). pose proof (f_equal cspmu_fold Heq2). rewrite cspmu_fold_unfold in H3, H4. ss.
        destruct c2. rewrite H3, H4. econs.
        left. eapply paco2_mon. instantiate (1 := bot2). 2 : ss. apply bsmU_eq_equiv. ss.
    + pose proof (f_equal cspmu_fold Heq). rewrite cspmu_fold_unfold in H0. ss.
      rewrite <- Heqc in H0. destruct c0; ss.
  - pose proof (Q_cond _ _ Q_rel). des_ifs.
    + pose proof (f_equal cspmu_fold Heq). rewrite cspmu_fold_unfold in H0. ss.
      rewrite <- Heqc in H0. inv H0.
    + pose proof (f_equal cspmu_fold Heq). pose proof (f_equal cspmu_fold Heq0). rewrite cspmu_fold_unfold in H, H0. ss.
      destruct c1. rewrite <- Heqc in H. depdes H. rewrite H0. econs.
      left. eapply paco2_mon. instantiate (1 := bot2). 2 : ss. apply bsmU_eq_equiv. ss.
Qed.

Tactic Notation "cosimpl_processor" :=
  repeat match goal with
  | |- context[@punfold ?A ?B (@pfold _ _ ?b)] =>
    rewrite (@punfoldpfold_simpl A B)
  | |- context[@pfold ?A ?B (@punfold _ _ ?b)] =>
    rewrite (@pfoldpunfold_simpl A B)
  end.
Tactic Notation "cosimpl_processor" "in" ident(H) :=
  repeat match type of H with
  | context[@punfold ?A ?B (@pfold _ _ ?b)] =>
    rewrite (@punfoldpfold_simpl A B) in H
  | context[@pfold ?A ?B (@punfold _ _ ?b)] =>
    rewrite (@pfoldpunfold_simpl A B) in H
  end.

Global Opaque punfold pfold.

End ProcessorImpl.

Module Processor : ProcessorType :=
  ProcessorImpl.

Module Type Processor2_5Type <: ProcessorType.
  Include ProcessorType.
  Include StreamType.

  Definition runF {A B : Type} :
    (processor A B -> stream A -> stream B) -> (processor A B -> stream A -> stream B) :=
    fun self sp s => match spmu_unfold (punfold sp) with
      | inl f => self (pfold (f (head s))) (tail s)
      | inr (b, sp') => cons (b, self sp' s)
      end.
  Parameter run : forall {A B}, processor A B -> stream A -> stream B.
  Parameter run_fix : forall {A B}, @runF A B run = run.

  Definition get {A B} (f : A -> processor A B) : processor A B :=
    pfold (@spmu_fold _ _ (processor A B) (inl (fun a => punfold (f a)))).

  Definition pcomposerF {A B C : Type}
      (self : (processor B C * processor A B) -> processor A C)
      (sp : processor B C * processor A B) : processor A C :=
    match (spmu_unfold (punfold (fst sp)), spmu_unfold (punfold (snd sp))) with
    | (inr (b,sp'), _) => pfold (@spmu_fold A C (processor A C) (inr (b, self (sp', snd sp))))
    | (inl f, inr (b,sp')) => self (pfold (f b), sp')
    | (inl _, inl f) => get (fun a => self (fst sp, pfold (f a)))
    end.
  Parameter pcomposer : forall {A B C}, (processor B C * processor A B) -> processor A C.
  Parameter pcomposer_fix : forall {A B C}, @pcomposerF A B C pcomposer = pcomposer.

End Processor2_5Type.

Module Processor2_5Impl.
Import ProcessorImpl StreamImpl.

Definition runF {A B} :
  (processor A B -> stream A -> stream B) -> (processor A B -> stream A -> stream B) :=
  fun self sp s => match cspmu_unfold (punfold sp) with
    | inl f => self (pfold (f (head s))) (tail s)
    | inr (b, sp') => cons (b, self sp' s)
    end.
Definition crunF {A B} :
  <[ processorR A B ]> [|->] (<[ streamR A ]> [->] streamR B) -->
    <[ processorR A B ]> [|->] (<[ streamR A ]> [->] streamR B) :=
  cmatch id (cspmu_unfold ⊚ punfold)
    (cnswap (fun (a : {_ : _ & A -> _}) =>
      ceswap (fun s => (ceproj (tail s)) ⊚
      cnproj (pfold (projT2 a (head s))))))
    (cnswap (fun a =>
      ceswap (fun s => cons ⊚ (
        cconst (fst (projT2 a)) ⊗
        ceproj s
      )) ⊚
      (cnproj (snd (projT2 a))))).
Lemma runF_eq {A B} : @runF A B = crunF.
Proof. coauto. Qed.

Definition runP {A B} : <[ processorR A B ]> [|->] (<[ streamR A ]> [->] streamR B) -P->
    <[ processorR A B ]> [|->] (<[ streamR A ]> [->] streamR B).
Proof. deal0 (@crunF A B). Defined.
Lemma runF_prod {A B} : productive runP (@crunF A B).
Proof. deal. Qed.
Hint Extern 0 (productive _ (crunF)) => (aprd @runF_prod) : cocoprd.
Program Definition run {A B} :=
  cfixpoint_srwf (@crunF A B) runP _.
Next Obligation.
  do 2 build_cttType.
  pose proof (cspmu_default_destructor (head x0) (punfold x)) as X.
  codefault.
Qed.

Lemma run_sacc {A B} :
  forall (n : nat), SAcc (@runP A B) (level_each n).
Proof.
  i. apply fSAcc_nats_SAcc. clear n. unfold runP. counfoldconv.
  apply fSAcc_nats_cmatch_rfirst.
  - eapply @fSAcc_nats_mention_cnswap.
    instantiate (1 := (fun x y => exists a, pfold (projT2 x a) = y)).
    + i. fold cttType in *. destruct a' as [x c]. des_ifs.
      rewrite <- (pfoldpunfold_simpl x).
      remember (punfold x) as px. clear dependent x.
      depgen c. induction px; i; econs; i; unfold mention_order in *; des; des_ifs.
      depdes Heq. cosimpl_processor in Heq1. auto.
    + solve_charm; try solve [pose proof (R1ab1 a0); solve_charm].
      * pose proof (R1ab1 (pfold (aaa a))). solve_charm. rewrite H in Heq0. rewrite EQm in Heq0. solve_charm.
      * pose proof (R1ab1 (pfold (aaa a))). solve_charm. rewrite H in Heq0. rewrite EQm in Heq0. solve_charm.
      * specialize (R1ab1 a0). unfold option_indomain in *. solve_charm.
        all: exfalso; apply n1; eauto.
  - apply fSAcc_nats_one_prod. solve_charm.
    all: specialize (R1ab4 a); specialize (UNIF (existT _ aa aaa)); specialize (EQ (existT _ (existT _ aa aaa) (existT _ tt tt))); solve_charm.
Qed.

Inductive Atree A X : Type :=
  | _atree_leaf : X -> Atree A X
  | _atree_node : (A -> Atree A X) -> Atree A X.
Arguments _atree_leaf {A X}.
Arguments _atree_node {A X}.

Inductive processor_bounded {A B} : (Atree A nat) -> (processor A B) -> Prop :=
  | _pb_0 b x : processor_bounded (_atree_leaf 0) (pfold (Put b x))
  | _pb_succ f tf (IH : forall a, processor_bounded (tf a) (pfold (f a))) :
    processor_bounded (_atree_node tf) (pfold (Get f)).

Lemma processor_always_bounded {A B} :
  forall (x : processor A B), exists atree, processor_bounded atree x.
Proof.
  enough (forall (x : spmu A B (processor A B)), exists atree,
      processor_bounded atree (pfold x)). {
    i. rewrite <-(pfoldpunfold_simpl x). eauto. }
  i. induction x.
  - pose proof (fun a => constructive_indefinite_description _ (H a)) as X.
    exists (_atree_node (fun a => proj1_sig (X a))). econs.
    exact (fun a => proj2_sig (X a)).
  - eexists. econs.
Qed.

Lemma run_sacc_alt {A B} :
  forall (n : nat), SAcc (@runP A B) (level_each n).
Proof.
  induction n. { eapply _sacc_base. solve_charm. }
  enough (forall (atree : Atree A nat), SAcc (@runP A B)
    (level_ifel (processor_bounded atree)
    (fun _ => level_each (S n)) (fun _ => level_each (n)))). {
    apply sacc_dimwise. i. destruct (processor_always_bounded a).
    eexists. clear IHn. split; eauto. solve_charm. exfalso. eauto.
  }
  i. induction atree.
  - apply _sacc_acc. i. eapply _sacc_cmp; [|apply IHn]. clear IHn.
    unfold runP in R_x. counfoldconv. solve_charm; fold level in *.
    + specialize (H4 a0). specialize (H5 aa aaa). des;
      match goal with |HH1 : f' ?x = _, HH2: f' ?y = _ |-_ =>
        replace x with y in HH1; ss; rewrite HH1 in HH2; inv HH2; des_ifs
      end; solve_charm.
      exfalso. depdes p. rewrite punfoldpfold_simpl in H5. depdes H5.
    + specialize (H6 a0). solve_charm.
      specialize (H7 aa aaa). solve_charm.
  - apply _sacc_acc. i.
    unfold runP in R_x. counfoldconv. solve_charm; fold level cttType in *;
    eapply _sacc_cmp; try eapply (H (head c)); clear IHn H; solve_charm.
    all: match goal with HH1: forall _, _\/_, HH2: forall _ _, _ |-_ =>
      specialize (HH1 a0); specialize (HH2 aa aaa); des
    end.
    all: match goal with |HH1 : ?f (existT ?x ?u1 ?u2) = _, HH2: ?f (existT ?y ?u1 ?u2) = _ |-_ =>
      replace (existT x u1 u2) with (existT y u1 u2) in HH1; [|ss];
      rewrite HH1 in HH2; inv HH2; des_ifs
    end; solve_charm.
    exfalso. depdes p. rewrite punfoldpfold_simpl in H6. depdes H6. eauto.
Qed.

Lemma run_fix {A B} : @runF A B run = run.
Proof.
  rewrite runF_eq. extensionality x.
  intros. eapply (@NonDgnFunCTT_dimeq <[processorR A B]> (fun _ => <[ streamR A ]> [->] streamR B)); intros.
  eapply srwf_fixpoint_sound_pre.
  - coprd.
  - eapply _sacc_cmp; swap 1 2.
    + eapply run_sacc.
    + solve_charm.
Qed.

Definition get {A B} : (A [->] processorR A B) --> processorR A B :=
  pfold ⊚ cspmu_fold ⊚ cinl ⊚ (cecurry (punfold ⊚ ceapp)).
Lemma get_prod {A B} : productive (uniformP (produce 0)) (@get A B).
Proof. coauto. Qed.
Hint Extern 0 (productive _ get) => (aprd @get_prod) : cocoprd.

Definition pcomposerF {A B C} (self : (processor B C * processor A B) -> processor A C)
    (sp : processor B C * processor A B) : processor A C :=
  match (cspmu_unfold (punfold (fst sp)), cspmu_unfold (punfold (snd sp))) with
  | (inr (b,sp'), _) => pfold (@cspmu_fold A C (processor A C) (inr (b, self (sp', snd sp))))
  | (inl f, inr (b,sp')) => self (pfold (f b), sp')
  | (inl _, inl f) => get (fun a => self (fst sp, pfold (f a)))
  end.
Definition cpcomposerF {A B C} :
  <[ processorR B C [*] processorR A B ]> [|->] processorR A C -->
    <[ processorR B C [*] processorR A B ]> [|->] processorR A C :=
  cmatch id (cspmu_unfold ⊚ punfold ⊚ cfst)
    (@cmatch <[ processorR B C [*] processorR A B ]>
      ({_ : <[ processorR B C [*] processorR A B ]> & B -> spmu B C (processor B C)})
      (fun _ => processorR A C)
      (fun _ => <[ A [->] SpmuCTT A B (processorR A B) ]>) (fun _ => <[ [[B]] [*] processorR A B ]>)
      (fun a => projT1 a)
      (fun a => (@cspmu_unfold A B _ ⊚ punfold ⊚ csnd) (projT1 a))
      (cnswap (fun a : {_: {_: _&_} & _} => get ⊚ cneconv ⊚ (
        cnswap (fun a' => cnproj (fst (projT1 (projT1 a)), pfold (projT2 a a')))
      )))
      (cnswap (fun a : {_: {_: _&_} & _} => cnproj (pfold (projT2 (projT1 a) (fst (projT2 a))), (snd (projT2 a)))))
    )
    (cnswap (fun a => pfold ⊚ cspmu_fold ⊚ cinr ⊚ (
      (cconst (fst (projT2 a))) ⊗
      (cnproj (snd (projT2 a), snd (projT1 a)))))).
Lemma pcomposerF_eq {A B C} : @pcomposerF A B C = cpcomposerF.
Proof.
  i. extensionality self. extensionality sp.
  unfold pcomposerF, cpcomposerF. destruct sp.
  autounfold with cocosynconv. unfold cfst, csnd, cpair in *; ss.
  des_ifs; ss.
Qed.

Definition pcomposerP {A B C} : <[ processorR B C [*] processorR A B ]> [|->] processorR A C -P->
    <[ processorR B C [*] processorR A B ]> [|->] processorR A C.
Proof. deal0 (@cpcomposerF A B C). Defined.
Lemma pcomposerF_prod {A B C} : productive pcomposerP (@cpcomposerF A B C).
Proof. deal. Qed.
Hint Extern 0 (productive _ (cpcomposerF)) => (aprd @pcomposerF_prod) : cocoprd.

Program Definition pcomposer {A B C} : <[ <[ processorR B C [*] processorR A B ]> [|->] processorR A C ]> :=
  cfixpoint_srwf (@cpcomposerF A B C) pcomposerP _.
Next Obligation.
  build_cttType. destruct_cttType.
  apply pfold. apply punfold in c. apply punfold in c0.
  build_cttType. i. destruct_cttType; ss. destruct c0.
  destruct_cttType; ss. destruct c. econs; ss.
  apply prime_mover'. i. ss.
  counfoldconv; simpl in *.
  eapply (@cspmu_default_builder _ _ [[unit]]).
  codefault.
Qed.

Lemma pcomposer_sacc {A B C} :
  forall (n : nat), SAcc (@pcomposerP A B C) (level_each n).
Proof.
  i. apply fSAcc_nats_SAcc. clear n.
  unfold pcomposerP.
  apply fSAcc_nats_cmatch_rfirst.
  - eapply fSAcc_nats_mention; [|apply propagating_cmatch].
    instantiate (2 := fun x y => fst (projT1 (projT1 x)) = fst y /\ exists a, snd y = pfold (projT2 x a)).
    instantiate (1 := fun x y => pfold (projT2 (projT1 x) (fst (projT2 x))) = fst y /\ snd y = snd (projT2 x)).
    + i. des_ifs. ss. depgen c. destruct a. fold @cttType in *. depgen c0.
      remember (punfold c) as c0. depgen c. induction c0.
      * i. remember (punfold c0) as c2. depgen c0. induction c2.
        --i. econs. i. unfold mention_order in H1. solve_charm.
          ++assert (c1 = f); subst. { counwinds. ss. rewrite <- Heqc0 in Heq. depdes Heq. ss. }
            assert (c2 = f0); subst. { counwinds. ss. rewrite <- Heqc2 in Heq0. depdes Heq0. ss. }
            assert (aaa = f); subst. { counwinds. ss. rewrite Heq2 in Heq1. depdes Heq1. ss. }
            destruct aa; ss; subst.
            eapply H0; ss. cosimpl_processor. reflexivity.
          ++exfalso. counwinds. ss. rewrite <- Heqc2 in Heq0. ss.
        --i. econs. i. unfold mention_order in H0.
          solve_charm.
          ++exfalso. counwinds. ss. rewrite <- Heqc2 in Heq0. ss.
          ++assert (c1 = f); subst. { counwinds. ss. rewrite <- Heqc0 in Heq. ss. depdes Heq. ss. }
            destruct aa; ss; subst.
            eapply H; auto. cosimpl_processor. reflexivity.
      * i. econs. i. unfold mention_order in H. des. ss.
        counwinds. ss. rewrite <- Heqc0 in Heq. ss.
    + ii. ss. destruct a. destruct a'. destruct x. ss. unfold productivity_cnswap in p_rel.
      des. depdes EQn. des_ifs; solve_charm; pose proof (p_rel5 a0); pose proof (p_rel1 a); des; solve_charm; try solve [rewrite H0; solve_charm].
      exfalso. apply n.
      right. splits; eauto. unfold option_indomain.
      counwinds. ss. rewrite Heq1. ss. cosimpl_processor. eauto.
    + ii. ss. destruct a. destruct a'. destruct x. ss. unfold_all.
      des. depdes EQn. des_ifs; solve_charm; pose proof (p_rel1 a); des; solve_charm.
      exfalso. apply n.
      destruct (cspmu_unfold (punfold (pfold (u (fst c1))))) eqn:Heqc2;
      unfold option_indomain; counwinds; ss; des_ifs; eauto.
  - apply fSAcc_nats_one_prod. solve_charm;
    specialize (H1 a);
    match type of Heqa0 with | _ = _ ?x =>
      specialize (UNIF x); specialize (EQ (existT _ x tt))
    end;
    solve_charm;
    match type of UNIF with | ?x <= ?y =>
      match goal with  Heq: (?l ?z) = _ |- _ =>
        replace y with (l z) in UNIF by ss; rewrite Heq in UNIF; nia
      end
    end.
Qed.

Lemma pcomposer_fix {A B C} : @pcomposerF A B C pcomposer = pcomposer.
Proof.
  rewrite pcomposerF_eq. extensionality x.
  eapply (@NonDgnFunCTT_dimeq _ (fun _ => processorR A C)); intros.
  eapply srwf_fixpoint_sound_pre.
  - coprd.
  - eapply _sacc_cmp; swap 1 2.
    + eapply pcomposer_sacc.
    + solve_charm.
Qed.

End Processor2_5Impl.

Module Processor2_5 : Processor2_5Type :=
  StreamImpl <+ ProcessorImpl <+ Processor2_5Impl.



Module Type Processor2_6Type <: Processor2_5Type.
  Include Processor2_5Type.
  Definition calc : Type := nat -> processor nat nat.
  Definition put (x : nat * processor nat nat) : processor nat nat :=
    pfold (spmu_fold (inr x)).
  Definition restartF : (calc -> calc) -> (calc -> calc) :=
    fun self f n => match n with
    | S n' => put (n, self f n')
    | 0 => f 0
    end.
  Parameter restart : calc -> calc.
  Parameter restart_fix : restartF restart = restart.

  Definition calcfF : calc -> calc :=
    fun self n => put (n, get (fun v => match v with
      | S _ => self (2*v+n)
      | 0 => restart self (v+n)
    end)).
  Parameter calcf : calc.
  Parameter calcf_fix : calcfF calcf = calcf.
  Definition calcgF : calc -> calc :=
    fun self n => put (2*n, get (fun v => match v with
      | S _ => restart self (2*n)
      | 0 => self (v+n)
    end)).
  Parameter calcg : calc.
  Parameter calcg_fix : calcgF calcg = calcg.
End Processor2_6Type.

Module Processor2_6Impl.
Import ProcessorImpl Processor2_5Impl.

Definition calcCTT : CTT := nat [|->] processorR nat nat.
Definition calcCTT' : CTT := nat [->] processorR nat nat.
Definition calc : Type := <[ calcCTT ]>.

Definition put : (nat [*] processorR nat nat) --> processorR nat nat :=
  pfold ⊚ cspmu_fold ⊚ cinr.
Hint Unfold put : cocounfold.

Definition restartF : calcCTT --> calcCTT' ==> calcCTT --> calcCTT' :=
  fun self f n => match n with
  | S n' => put (n, self f n')
  | 0 => f 0
  end.
Definition crestartF : calcCTT' --> calcCTT' ==> calcCTT' --> calcCTT' :=
  sfgecurry (
    sfnif (fun n => match n with |S _ => true |0 => false end)
      (sfcompose
        (sfindep (put ⊚ (ccommutator ⊚ ((cgeapp (fun n => n-1)) ⊠ cid) ⊚ cantiassociator)))
        (sfproduct sfself (sfindep (cid ⊗ cid))))
      (sfindep (ceapp))
  ).

Lemma restartF_eq : restartF = crestartF.
  extensionality self. extensionality f. extensionality n.
  unfold restartF, crestartF. counfoldconv. ss.
  des_ifs. replace (S n0 -1) with n0 by nia. ss.
Qed.

Program Definition restart : calcCTT' --> calcCTT' :=
  cfixpoint_so crestartF (uniformP (produce 0)) _.
Next Obligation. coauto. Qed.
Lemma restart_so_one_productive : so_one_productive (uniformP (produce 0)) crestartF.
Proof. coauto. 2:fo_crunch. all: unfold_all.
  all: solve_charm.
Qed.
Hint Resolve restart_so_one_productive : cocoprd.
Lemma restart_fix : restartF restart = restart.
Proof. rewrite restartF_eq. coauto. Qed.
Lemma restart_prod : productive (uniformP (produce 0)) restart.
Proof. coauto. Qed.
Global Opaque restart.
Hint Extern 0 (productive _ restart) => (aprd restart_prod) : cocoprd.

Definition calcfF : calcCTT --> calcCTT :=
  fun self n => put (n, get (fun v => match v with
    | S _ => self (2*v+n)
    | 0 => restart self (v+n)
  end)).
Definition ccalcfF : calcCTT --> calcCTT :=
  cnswap (fun n =>
    put ⊚ (cconst n ⊗ get) ⊚ cneconv ⊚
    @cmatch _ _ (fun _ => processorR nat nat) (fun _ => unit) (fun _ => unit)
      id
      (fun n => match n with |S _ => inl tt |0 => inr tt end)
      (cnswap (fun v => cnproj (2*(projT1 v)+ n)))
      ((cnswap (fun v => cnproj (projT1 v + n))) ⊚ cenconv ⊚ restart ⊚ cneconv)
  ).
Lemma calcfF_eq : calcfF = ccalcfF.
Proof.
  extensionality self. extensionality n.
  unfold calcfF, ccalcfF.
  autounfold with cocosynconv. unfold cfst, csnd, cpair. ss. f_equal.
  match goal with |- (_, get ?x) = (_, get ?y) => replace x with y; ss end.
  extensionality v. des_ifs.
Qed.

Definition calcfP : calcCTT -P-> calcCTT.
Proof. deal0 ccalcfF. Defined.
Lemma calcfF_prod : productive calcfP ccalcfF.
Proof. deal. Qed.
Hint Extern 0 (productive _ ccalcfF) => (aprd @calcfF_prod) : cocoprd.

Program Definition calcf : <[ calcCTT ]> :=
  cfixpoint_srwf ccalcfF calcfP _.
Next Obligation.
  unfold calcCTT. build_cttType.
  apply prime_mover'. i. ss.
  counfoldconv; simpl in *.
  eapply (@cspmu_default_builder _ _ [[unit]]).
  codefault.
Qed.

Lemma calcf_sacc : forall (n:nat), SAcc calcfP (level_each n).
Proof.
  induction n. {eapply _sacc_base. solve_charm. }
  eapply _sacc_acc. i. eapply _sacc_cmp; [|apply IHn]. clear IHn.
  unfold calcfP in R_x. solve_charm.
  - specialize (H8 aa); specialize (R_x1 aa); specialize (H6 a1); solve_charm.
  - specialize (H2 a3); specialize (H12 aa); specialize (R_x1 aa); specialize (H9 a1); solve_charm.
Qed.
Hint Extern 0 (SAcc calcfP _) => eapply calcf_sacc : cocoprd.

Lemma calcf_fix : calcfF calcf = calcf.
Proof.
  rewrite calcfF_eq. extensionality x.
  eapply (@NonDgnFunCTT_dimeq _ (fun _ => processorR nat nat)); intros.
  eapply srwf_fixpoint_sound_pre.
  - coprd.
  - eapply _sacc_cmp; swap 1 2.
    + eapply calcf_sacc.
    + solve_charm.
Qed.

Definition calcgF : calcCTT --> calcCTT :=
  fun self n => put (2*n, get (fun v => match v with
    | S _ => restart self (2*n)
    | 0 => self (v+n)
  end)).
Definition ccalcgF : calcCTT --> calcCTT :=
  cnswap (fun n =>
    put ⊚ (cconst (2*n:<[[nat]]>) ⊗ get) ⊚ cneconv ⊚
    @cmatch _ _ (fun _ => processorR nat nat) (fun _ => unit) (fun _ => unit)
      id
      (fun n => match n with |S _ => inl tt |0 => inr tt end)
      ((cnswap (fun v => cnproj (2 * n))) ⊚ cenconv ⊚ restart ⊚ cneconv)
      (cnswap (fun v => cnproj (projT1 v + n)))
  ).
Lemma calcgF_eq : calcgF = ccalcgF.
  extensionality self. extensionality n.
  unfold calcgF, ccalcgF.
  autounfold with cocosynconv. unfold cfst, csnd, cpair. ss. f_equal.
  match goal with |- (_, get ?x) = (_, get ?y) => replace x with y; ss end.
  extensionality v. des_ifs.
Qed.

Definition calcgP : calcCTT -P-> calcCTT.
Proof. deal0 ccalcgF. Defined.
Lemma calcgF_prod : productive calcgP ccalcgF.
Proof. deal. Qed.
Hint Extern 0 (productive _ ccalcgF) => (aprd @calcgF_prod) : cocoprd.

Program Definition calcg : <[ calcCTT ]> :=
  cfixpoint_srwf ccalcgF calcgP _.
Next Obligation.
  unfold calcCTT. build_cttType.
  apply prime_mover'. i. ss.
  counfoldconv; simpl in *.
  eapply (@cspmu_default_builder _ _ [[unit]]).
  codefault.
Qed.

Lemma calcg_sacc : forall (n:nat), SAcc calcgP (level_each n).
Proof.
  induction n. {eapply _sacc_base. solve_charm. }
  eapply _sacc_acc. i. eapply _sacc_cmp; [|apply IHn]. clear IHn.
  unfold calcgP in R_x. solve_charm.
  - specialize (H2 a3); specialize (H12 aa); specialize (R_x1 aa); specialize (H9 a1); solve_charm.
  - specialize (H8 aa); specialize (R_x1 aa); specialize (H6 a1); solve_charm.
Qed.
Hint Extern 0 (SAcc calcgP _) => eapply calcf_sacc : cocoprd.

Lemma calcg_fix : calcgF calcg = calcg.
Proof.
  rewrite calcgF_eq. extensionality x.
  eapply (@NonDgnFunCTT_dimeq _ (fun _ => processorR nat nat)); intros.
  eapply srwf_fixpoint_sound_pre.
  - coprd.
  - eapply _sacc_cmp; swap 1 2.
    + eapply calcg_sacc.
    + solve_charm.
Qed.

End Processor2_6Impl.

Module Processor2_6 : Processor2_6Type :=
  StreamImpl <+ ProcessorImpl <+ Processor2_5Impl <+ Processor2_6Impl.



Module Type ProcessorAllType := Processor2_6Type.

Module ProcessorAllImpl :=
  StreamImpl <+ ProcessorImpl <+ Processor2_5Impl <+ Processor2_6Impl.

Module ProcessorAll : ProcessorAllType :=
  ProcessorAllImpl.

Close Scope cocosym_scope.