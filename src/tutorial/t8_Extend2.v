(* Coco tutorial 8: Extending Coco with New CTTs *)

(** The type of every functions should be expressed with CTTs.
  As it is impractical to provide every possible CTT in advance,
  Coco offers a way to extend the list of CTTs. *)

(* ################################################################# *)
(* Semantic Polynomial Functor *)

(** Before adding a new CTT, we need to understand polynomial functors thoroughly.
  In Coco, a functor [F : (I -> Type) -> Type] is a [SPFunctor] (Semantic Polynomial Functor)
  if it is isomorphic to a container functor.
  This is not an endofunctor, so it does not have a fixed point.
  We say a functor [F1 : Type -> Type] is a [SPEU] (Semantic Polynomial Endofunctor of Unit case)
  if [fun (X : unit->Type) => F1 (X tt)] is a [SPFunctor].
  Similarly, a functor [F2 : (I -> Type) -> (I -> Type)] is a [SPE] (Semantic Polynomial Endofunctor)
  if [fun X => F2 X i] is a [SPFunctor] for all [i : I]. *)

(* ################################################################# *)
(* Example of Adding New CTT Spmu *)

(** Here we add [SpmuCTT A B : CTT -> CTT] just like [ListCTT : CTT -> CTT],
  based on [spmu A B : Type -> Type] defined in [LibSpmuSPF.v]. 
  For type [A] [B] [C], [spmu A B C] is a inductive type of trees with 2 cases: 
  node case from constructor [Get] with |A| children, and 
  leaf case from constructor [Put] with value [b:B] and [c:C]. *)

From Coq Require Import Program. (* only for [dependent destruction] tactic *)
Require Import coco LibSpmuSPF.
Open Scope cocosym_scope.

(** Step 1: Define [SpmuCTT] based on [Unspmu_SPF A B : SPFunctor (fun X => spmu A B (X tt))].
  You can define [SPFunctor]s as the combination of pre-exist functors, or you can directely define just as [LibSpmuSPF.v]. *)

(* Check Unspmu_SPF. *)
(* Print Unspmu. *)
(* Check Spmu_SPF. *)
(* Print Spmu. *)

(** ASPFunctor is a SPFunctor with a hint of a uniqueness of the shape *)
Definition spmu_ASPF A B : ASPFunctor unit :=
  build_ASPFunctor _ (Unspmu_SPF A B) dummy_hint.

Definition SpmuCTT A B (C : CTT) : CTT :=
  cttNode unit (build_CTTOp (spmu_ASPF A B)) (fun _ => C).
Arguments SpmuCTT : simpl never.
Notation "[spmu]" := (SpmuCTT) (at level 71) : coco_scope.
Hint Unfold Unspmu : cocosynconv.
Hint Unfold Spmu : cocosynconv.

(** If you want to use new CTT for defining coinductive types too, define STT(U) (coinductive operator tree). *)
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

(** Step 2: Default builder/destructor is needed for [codefault] tactic. *)
Definition cspmu_default_builder {A B} {C : CTT}
  (x : A -> B * <[ C ]>) : <[ [spmu] A B C ]> :=
  Get (fun a => Put (fst (x a)) (snd (x a))).
Fixpoint cspmu_default_destructor {A B} {C : CTT}
  (a : A) (x : <[ [spmu] A B C ]>) :  B * <[ C ]> :=
  match x with
  | Get f => cspmu_default_destructor a (f a)
  | Put b c => (b, c)
  end.

(** Step 3: Define usefull function combinators. 
  For example, [cspmu_fold] and [cspmu_unfold] are same function with [spmu_fold] and [spmu_unfold]. *)
(* Print spmu_fold. *)
(* Print spmu_unfold. *)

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
  intros. rewrite_eq_upto in H. simpl in *. destruct l; auto.
  dependent destruction H. specialize (R12 a).
  dependent destruction R12; rewrite <-x,<-x0.
  - rewrite_eq_upto. simpl. econstructor. eauto.
  - rewrite_eq_upto. simpl. econstructor. eauto.
Qed.
Lemma eq_upto_GetPut {A B C} l' f b c :
  @eq_upto ([spmu] A B C) (Some l') (Get f) (Put b c) -> False.
Proof.
  intros. rewrite_eq_upto in H. inversion H.
Qed.
Lemma eq_upto_PutGet {A B C} l' f b c :
  @eq_upto ([spmu] A B C) (Some l') (Put b c) (Get f) -> False.
Proof.
  intros. rewrite_eq_upto in H. inversion H.
Qed.
Lemma eq_upto_Put {A B C} b c b0 c0 lt lf :
  @eq_upto ([spmu] A B C) (Some (fun _ => lf)) (Put b c) (Put b0 c0) ->
  @eq_upto ([[B]]) lt b b0 /\ eq_upto lf c c0.
Proof.
  intros. rewrite_eq_upto in H. inversion H. split; eauto. reflexivity.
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
  unfold cspmu_unfold, productivity_spmu_unfold. fold level. 
  intros n c1 c2 EQ. destruct n; try econstructor.
  rewrite_eq_upto. simpl. destruct c1; destruct c2; fold @cttType in *.
  - destruct (l true) eqn:EQlt; try econstructor. rewrite_eq_upto. simpl in *.
    intros. destruct (l0 tt) eqn:EQl0; try econstructor. 
    eapply eq_upto_Get. eapply (EQ (Some l1)).
    do 2 eexists. do 2 exists eq_refl. destruct (l false) eqn:EQlf.
    + left. exists l0, EQlt. eexists. exists eq_refl.
      rewrite EQl0. left. reflexivity.
    + right. left. split; auto. exists l0, EQlt. rewrite EQl0. reflexivity.
  - destruct (l true) eqn:EQlt; destruct (l false) eqn:EQlf; simpl; fold level in *.
    + eapply eq_upto_GetPut. eapply (EQ (Some (fun _ => l1 false))).
      do 2 eexists. do 2 exists eq_refl. left.
      exists l0, EQlt, l1, EQlf. right. reflexivity.
    + destruct (l0 tt) eqn:EQl0.
      * eapply eq_upto_GetPut. eapply (EQ (Some l1)).
        do 2 eexists. do 2 exists eq_refl.
        right. left. split; auto. exists l0, EQlt. rewrite EQl0. reflexivity.
      * eapply eq_upto_GetPut. eapply (EQ (Some (fun _ => level_bot))).
        do 2 eexists. do 2 exists eq_refl.
        right. left. split; auto. exists l0, EQlt. rewrite EQl0. econstructor.
    + eapply eq_upto_GetPut. eapply (EQ (Some (fun _ => l0 false))).
      do 2 eexists. do 2 exists eq_refl. do 2 right. left. split; auto.
      exists l0, EQlf. reflexivity.
    + eapply eq_upto_GetPut. eapply (EQ (Some (fun _ => level_bot))).
      do 2 eexists. do 2 exists eq_refl. do 3 right. split; auto.
  - destruct (l true) eqn:EQlt; destruct (l false) eqn:EQlf; simpl in *; fold level in *.
    + eapply eq_upto_PutGet. eapply (EQ (Some (fun _ => l1 false))).
      do 2 eexists. do 2 exists eq_refl. left.
      exists l0, EQlt, l1, EQlf. right. reflexivity.
    + destruct (l0 tt) eqn:EQl0.
      * eapply eq_upto_PutGet. eapply (EQ (Some l1)).
        do 2 eexists. do 2 exists eq_refl.
        right. left. split; auto. exists l0, EQlt. rewrite EQl0. reflexivity.
      * eapply eq_upto_PutGet. eapply (EQ (Some (fun _ => level_bot))).
        do 2 eexists. do 2 exists eq_refl.
        right. left. split; auto. exists l0, EQlt. rewrite EQl0. econstructor.
    + eapply eq_upto_PutGet. eapply (EQ (Some (fun _ => l0 false))).
      do 2 eexists. do 2 exists eq_refl. do 2 right. left. split; auto.
      exists l0, EQlf. reflexivity.
    + eapply eq_upto_PutGet. eapply (EQ (Some (fun _ => level_bot))).
      do 2 eexists. do 2 exists eq_refl. do 3 right. split; auto.
  - destruct (l false) eqn:EQlf; simpl; try solve [econstructor]. rewrite_eq_upto; simpl.
    eapply eq_upto_Put. eapply (EQ (Some (fun _ => l0 false))).
    clear EQ. do 2 eexists. do 2 exists eq_refl.
    destruct (l true) eqn:EQlt.
    + left. exists l1, eq_refl, l0, EQlf. right. reflexivity.
    + do 2 right. left. split; auto. eexists. exists EQlf. reflexivity.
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
  unfold cspmu_fold, productivity_spmu_fold. fold level. 
  intros n c1 c2 EQ. destruct n; try econstructor.
  unshelve epose (EQ _ _) as EQ'.
  - apply Some. intro b. destruct b; simpl; apply Some.
    exact (fun _ => Some l). intro b'. destruct b'.
    exact (Some empty_fun_dep). exact (l tt).
  - do 2 eexists. do 2 exists eq_refl.
    eexists. exists eq_refl. eexists. exists eq_refl. split; reflexivity.
  - rewrite_eq_upto. simpl. destruct c1; destruct c2; fold @cttType in *.
    + econstructor. intros. do 2 (rewrite_eq_upto in EQ'; simpl in EQ').
      specialize (EQ' a). rewrite_eq_upto in EQ'. auto.
    + destruct c0. fold cttType in *. exfalso. rewrite_eq_upto in EQ'. auto.
    + destruct c. fold cttType in *. exfalso. rewrite_eq_upto in EQ'. auto.
    + destruct c, c0. fold cttType in *.
      do 2 (rewrite_eq_upto in EQ'; simpl in EQ'). destruct EQ' as [EQ1 EQ2].
      rewrite_eq_upto in EQ1. simpl in EQ1. subst. econstructor. auto.
Qed.

(** Step 4: Extend the tactics.
  Extend [build_cstrType], [destruct_cstrType],
  [fo_crunch_step], [so_crunch_step_main], [sopi_crunch_step_main],  [unfold_func_instance] and [auto_rel]. *)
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
(** You can also find these lines to copy-and-paste in [doc/tactic_copy.v]. *)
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

(** Examples using [SpmuCTT] are in [/src/example/d3_tertiary/processor.v] *)