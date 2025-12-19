Require Import coco RISPFunctor_spmu.

Definition spmu_ASPF A B : ASPFunctor unit :=
  build_ASPFunctor _ (Unspmu_SPF A B) dummy_hint.

Definition SpmuCTT A B (C : CTT) : CTT :=
  cttNode unit (build_CTTOp (spmu_ASPF A B)) (fun _ => C).
Arguments SpmuCTT : simpl never.
Notation "[spmu]" := (SpmuCTT) (at level 71) : coco_scope.
Hint Unfold Unspmu : cocosynconv.
Hint Unfold Spmu : cocosynconv.

Definition cspmu_default_builder {A B} {C : CTT}
  (x : A -> B * <[ C ]>) : <[ [spmu] A B C ]> :=
  Get (fun a => Put (fst (x a)) (snd (x a))).
Fixpoint cspmu_default_destructor {A B} {C : CTT}
  (a : A) (x : <[ [spmu] A B C ]>) :  B * <[ C ]> :=
  match x with
  | Get f => cspmu_default_destructor a (f a)
  | Put b c => (b, c)
  end.

(* fold/unfold for inductive spmu *)
Definition spmu_unfold {A B C : Type} :
    (spmu A B C) -> ((A -> spmu A B C) + (B * C)) :=
  fun x => match x with
  | Get f => inl f
  | Put b c => inr (b, c)
  end.
Definition spmu_fold {A B C : Type} :
    ((A -> spmu A B C) + (B * C)) -> (spmu A B C) :=
  fun x => match x with
  | inl f => Get f
  | inr (b, c) => Put b c
  end.
Lemma spmu_unfold_fold {A B C} :
  forall (x : (A -> spmu A B C) + (B * C)), spmu_unfold (spmu_fold x) = x.
Proof.
  i. unfold spmu_fold. des_ifs.
Qed.
Lemma spmu_fold_unfold {A B C} :
  forall (x : spmu A B C), spmu_fold (spmu_unfold x) = x.
Proof.
  i. unfold spmu_unfold. des_ifs.
Qed.

Definition cspmu_unfold {A B} {C : CTT} :
    ([spmu] A B C) --> ((A [->] [spmu] A B C) [+] ([[B]] [*] C)) :=
  @spmu_unfold A B <[C]>.
Definition cspmu_fold {A B} {C : CTT} :
    ((A [->] [spmu] A B C) [+] ([[B]] [*] C)) --> ([spmu] A B C) :=
  @spmu_fold A B <[C]>.
Hint Unfold cspmu_unfold : cocosynconv.
Hint Unfold cspmu_fold : cocosynconv.

Lemma cspmu_unfold_fold {A B C} :
  forall (x : <[(A [->] [spmu] A B C) [+] ([[B]] [*] C)]>), cspmu_unfold (cspmu_fold x) = x.
Proof.
  i. eapply spmu_unfold_fold.
Qed.
Lemma cspmu_fold_unfold {A B C} :
  forall (x : <[ [spmu] A B C ]>), cspmu_fold (cspmu_unfold x) = x.
Proof.
  i. eapply spmu_fold_unfold.
Qed.

Lemma eq_upto_Get {A B C} (l : level ([spmu] A B C)) (a : A) (c0 c : <[ A [->] [spmu] A B C ]>) :
  eq_upto l (Get c) (Get c0) -> eq_upto l (c a) (c0 a).
Proof.
  i. rewrite_eq_upto in H. ss. des_ifs. depdes H. specialize (R12 a).
  depdes R12; rewrite <-x,<-x0.
  - rewrite_eq_upto. ss. econs. eauto.
  - rewrite_eq_upto. ss. econs. eauto.
Qed.
Lemma eq_upto_GetPut {A B C} l' f b c :
  @eq_upto ([spmu] A B C) (Some l') (Get f) (Put b c) -> False.
Proof.
  i. rewrite_eq_upto in H. ss. depdes H.
Qed.
Lemma eq_upto_PutGet {A B C} l' f b c :
  @eq_upto ([spmu] A B C) (Some l') (Put b c) (Get f) -> False.
Proof.
  i. rewrite_eq_upto in H. ss. depdes H.
Qed.
Lemma eq_upto_Put {A B C} b c b0 c0 lt lf :
  @eq_upto ([spmu] A B C) (Some (fun _ => lf)) (Put b c) (Put b0 c0) ->
  @eq_upto ([[B]]) lt b b0 /\ eq_upto lf c c0.
Proof.
  i. rewrite_eq_upto in H. ss. depdes H. split; ss. reflexivity.
Qed.

Definition productivity_spmu_unfold {A B C} :
  ([spmu] A B C) -P-> ((A [->] [spmu] A B C) [+] ([[B]] [*] C)) :=
  fun m n => exists m' n' (EQm : m = Some m') (EQn : n = Some n'),
    (exists nt' (EQnt : n' true = Some nt') nf' (EQnf : n' false = Some nf'), @lord ([spmu] A B C) (nt' tt) (Some m') \/ @lord C (nf' false) (m' tt)) \/
    ((exists nt' (EQnt : n' true = Some nt'), @lord ([spmu] A B C) (nt' tt) (Some m')) /\
      (n' false = @level_bot ([[B]] [*] C))) \/
    ((exists nf' (EQnf : n' false = Some nf'), @lord C (nf' false) (m' tt)) /\
      (n' true = @level_bot (A [->] [spmu] A B C))) \/
    ((n' true = @level_bot (A [->] [spmu] A B C)) /\
      (n' false = @level_bot ([[B]] [*] C))).
Hint Unfold productivity_spmu_unfold : cocounfold_lib.

Lemma productive_spmu_unfold {A B C} :
  productive productivity_spmu_unfold (@cspmu_unfold A B C).
Proof.
  unfold cspmu_unfold, productivity_spmu_unfold. fold level. ii. destruct n; ss.
  rewrite_eq_upto. ss. destruct c1; destruct c2; fold @cttType in *.
  - destruct (l true) eqn:EQlt; ss. rewrite_eq_upto. ss.
    i. destruct (l0 tt) eqn:EQl0; ss. hexploit (EQ (Some l1)); try eapply eq_upto_Get.
    do 2 eexists. do 2 exists eq_refl. destruct (l false) eqn:EQlf.
    + left. exists l0, EQlt. eexists. exists eq_refl.
      rewrite EQl0. left. reflexivity.
    + right. left. split; ss. exists l0, EQlt. rewrite EQl0. reflexivity.
  - destruct (l true) eqn:EQlt; destruct (l false) eqn:EQlf; ss; fold level in *.
    + specialize (EQ (Some (fun _ => l1 false))). ss. hexploit EQ; try eapply eq_upto_GetPut.
      do 2 eexists. do 2 exists eq_refl. left.
      exists l0, EQlt, l1, EQlf. right. reflexivity.
    + destruct (l0 tt) eqn:EQl0.
      * specialize (EQ (Some l1)). hexploit EQ; try eapply eq_upto_GetPut.
        do 2 eexists. do 2 exists eq_refl.
        right. left. split; ss. exists l0, EQlt. rewrite EQl0. reflexivity.
      * specialize (EQ (Some (fun _ => level_bot))). hexploit EQ; try eapply eq_upto_GetPut.
        do 2 eexists. do 2 exists eq_refl.
        right. left. split; ss. exists l0, EQlt. rewrite EQl0. ss.
    + specialize (EQ (Some (fun _ => l0 false))). ss. hexploit EQ; try eapply eq_upto_GetPut.
      do 2 eexists. do 2 exists eq_refl. do 2 right. left. split; ss.
      exists l0, EQlf. reflexivity.
    + specialize (EQ (Some (fun _ => level_bot))). ss. hexploit EQ; try eapply eq_upto_GetPut.
      do 2 eexists. do 2 exists eq_refl. do 3 right. split; ss.
  - destruct (l true) eqn:EQlt; destruct (l false) eqn:EQlf; ss; fold level in *.
    + specialize (EQ (Some (fun _ => l1 false))). hexploit EQ; try eapply eq_upto_PutGet.
      do 2 eexists. do 2 exists eq_refl. left.
      exists l0, EQlt, l1, EQlf. right. reflexivity.
    + destruct (l0 tt) eqn:EQl0.
      * specialize (EQ (Some l1)). hexploit EQ; try eapply eq_upto_PutGet.
        do 2 eexists. do 2 exists eq_refl.
        right. left. split; ss. exists l0, EQlt. rewrite EQl0. reflexivity.
      * specialize (EQ (Some (fun _ => level_bot))). hexploit EQ; try eapply eq_upto_PutGet.
        do 2 eexists. do 2 exists eq_refl.
        right. left. split; ss. exists l0, EQlt. rewrite EQl0. ss.
    + specialize (EQ (Some (fun _ => l0 false))). ss. hexploit EQ; try eapply eq_upto_PutGet.
      do 2 eexists. do 2 exists eq_refl. do 2 right. left. split; ss.
      exists l0, EQlf. reflexivity.
    + specialize (EQ (Some (fun _ => level_bot))). ss. hexploit EQ; try eapply eq_upto_PutGet.
      do 2 eexists. do 2 exists eq_refl. do 3 right. split; ss.
  - destruct (l false) eqn:EQlf; ss. rewrite_eq_upto; ss.
    specialize (EQ (Some (fun _ => l0 false))). ss. hexploit EQ; try eapply eq_upto_Put.
    clear EQ. do 2 eexists. do 2 exists eq_refl.
    destruct (l true) eqn:EQlt.
    + left. exists l1, eq_refl, l0, EQlf. right. reflexivity.
    + do 2 right. left. split; ss. eexists. exists EQlf. reflexivity.
Qed.

Definition productivity_spmu_fold {A B C} :
  ((A [->] [spmu] A B C) [+] ([[B]] [*] C)) -P-> ([spmu] A B C) :=
  fun n m => exists m' n' (EQm : m = Some m') (EQn : n = Some n')
    nt' (EQnt : n' true = Some nt') nf' (EQnf : n' false = Some nf'),
    @lord ([spmu] A B C) (nt' tt) (Some m') /\
    @lord C (nf' false) (m' tt).
Hint Unfold productivity_spmu_fold : cocounfold_lib.

Lemma productive_spmu_fold {A B C} :
  productive productivity_spmu_fold (@cspmu_fold A B C).
Proof.
  unfold cspmu_fold, productivity_spmu_fold. fold level. ii. destruct n; ss.
  unshelve hexploit EQ.
  - apply Some. intro b. destruct b; simpl; apply Some.
    exact (fun _ => Some l). intro b'. destruct b'.
    exact (Some empty_fun_dep). exact (l tt).
  - do 2 eexists. do 2 exists eq_refl.
    eexists. exists eq_refl. eexists. exists eq_refl. split; reflexivity.
  - clear EQ. intro H. rewrite_eq_upto. ss. destruct c1; destruct c2; fold @cttType in *.
    + econs. i. do 2 (rewrite_eq_upto in H; ss).
      specialize (H a). rewrite_eq_upto in H; ss.
    + destruct c0. fold cttType in *. exfalso. rewrite_eq_upto in H. ss.
    + destruct c. fold cttType in *. exfalso. rewrite_eq_upto in H. ss.
    + destruct c, c0. fold cttType in *.
      rewrite_eq_upto in H. ss. rewrite_eq_upto in H. ss. des.
      rewrite_eq_upto in H. ss. subst. econs. auto.
Qed.


(* spmu STT *)
Program Definition SpmuSTT A B {T} (s : STT T) : STT T :=
  STTNode unit (buildSTTOp (spmu_ASPF A B) (fun x => [spmu] A B (x tt)) _) (fun _ => s).
Next Obligation.
  unfold SpmuCTT. f_equal. extensionality x. destruct x; reflexivity.
Qed.
Program Definition SpmuSTTU A B (s : STTU) : STTU :=
  STTUNode unit (buildSTTOp (spmu_ASPF A B) (fun x => [spmu] A B (x tt)) _) (fun _ => s).
Next Obligation.
  unfold SpmuCTT. f_equal. extensionality x. destruct x; reflexivity.
Qed.
(* Notation "'spmu'" := (SpmuSTT) (in custom cocosyn at level 30, right associativity) : cocosym_scope.
Notation "'spmu'" := (SpmuSTTU) (in custom cocosynU at level 30, right associativity) : cocosym_scope. *)


(* tactic extension *)
Tactic Notation "build_cttType" :=
  match goal with
  | |- cttType ([spmu] ?A ?B ?C) => apply (@cspmu_default_builder A B C)
  | _ => build_cttType
  end.
Tactic Notation "destruct_cttType" :=
  match goal with
  | x : cttType ([spmu] ?A ?B ?C) |- _ => apply (@cspmu_default_destructor A B C) in x
  | _ => destruct_cttType
  end.

Tactic Notation "fo_crunch_step" :=
  lazymatch goal with
  | |- productive _ (@cspmu_unfold ?A ?B ?C) =>
    eapply (@productive_spmu_unfold A B C)
  | |- productive _ (@cspmu_fold ?A ?B ?C) =>
    eapply (@productive_spmu_fold A B C)
  | |- _ => fo_crunch_step
  end.

Tactic Notation "unfold_func_instance" constr(h) :=
  lazymatch h with
  | @cspmu_fold => idtac
  | @cspmu_unfold => idtac
  | _ => unfold_func_instance h
  end.

(* [TACTIC] COPY-AND-PASTE *)
Tactic Notation "codefault_nodestruct" :=
  codefault_nodestruct_main (do 1 build_cttType) (do 1 destruct_cttType).
Tactic Notation "codefault_preprimemover" :=
  codefault_preprimemover_main (do 1 build_cttType) (do 1 destruct_cttType).
Tactic Notation "codefault" :=
  codefault_main (do 1 build_cttType) (do 1 destruct_cttType).
Tactic Notation "unfold_func" :=
  (unfold_func_main (fun x => do 1 (unfold_func_instance x))).
Tactic Notation "fo_crunch" := fo_crunch_main (do 1 fo_crunch_step).
Tactic Notation "foinit_pre" :=
  (foinit_pre (do 1 unfold_func)).
Tactic Notation "foinit" := foinit_main (do 1 unfold_func) (do 1 fo_crunch_step).
Tactic Notation "so_crunch_step" := so_crunch_step_main (do 1 fo_crunch_step).
Tactic Notation "so_crunch" := so_crunch_main (do 1 so_crunch_step).
Tactic Notation "sopi_crunch_step" := sopi_crunch_step_main (do 1 fo_crunch_step).
Tactic Notation "sopi_crunch" := sopi_crunch_main (do 1 sopi_crunch_step).
Tactic Notation "soinit" tactic(t) := soinit_main (do 1 unfold_func) (do 1 so_crunch_step) (do 1 t).
Tactic Notation "soinit" := soinit (do 1 dnia).
Tactic Notation "sopiinit" tactic (t) :=
  sopiinit_main (do 1 t) (do 1 sopi_crunch_step).
Tactic Notation "sopiinit" :=
  sopiinit (do 1 dnia).
Tactic Notation "foinit_charm" tactic(t) :=
  foinit_charm_main (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 t).
Tactic Notation "foinit_charm" :=
  foinit_charm (do 1 dnia).
Tactic Notation "soinit_charm" tactic(t) :=
  soinit_charm_main (do 1 unfold_func) (do 1 so_crunch_step) (do 1 t).
Tactic Notation "soinit_charm" :=
  soinit_charm (do 1 dnia).
Tactic Notation "sopiinit_charm" tactic(t) :=
  sopiinit_charm_main (do 1 sopi_crunch_step) (do 1 t).
Tactic Notation "sopiinit_charm" :=
  sopiinit_charm (do 1 dnia).
Tactic Notation "init_charm" tactic(t) int_or_var(n) :=
  init_charm_main (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) (do 1 t) n.
Tactic Notation "init_charm" tactic(t) :=
  init_charm_main (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) (do 1 t).
Tactic Notation "init_charm" int_or_var(n) :=
  init_charm_main (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) n.
Tactic Notation "init_charm" :=
  init_charm_main (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step).
Tactic Notation "coauto" tactic(t) int_or_var(n) :=
  coauto_main (do 1 build_cttType) (do 1 destruct_cttType) (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) (do 1 auto_rel) (do 1 t) n.
Tactic Notation "coauto" tactic(t) :=
  coauto_main (do 1 build_cttType) (do 1 destruct_cttType) (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) (do 1 auto_rel) (do 1 t).
Tactic Notation "coauto" int_or_var(n) :=
  coauto_main (do 1 build_cttType) (do 1 destruct_cttType) (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) (do 1 auto_rel) n.
Tactic Notation "coauto" :=
  coauto_main (do 1 build_cttType) (do 1 destruct_cttType) (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) (do 1 auto_rel).
Tactic Notation "deal" :=
  unfold_func; counfold; fo_crunch.
Tactic Notation "deal1" :=
  eapply productive_inclusion; [deal | reflexivity].
Tactic Notation "deal0" constr(l) := let H := fresh "__PROD" in
  eassert (productive _ l) as __PROD by deal; captureR __PROD.


(* tests for extended tactics *)
Goal forall A B C, productive productivity_spmu_unfold (@cspmu_unfold A B C).
i. Fail progress unfold_func.
Abort.
