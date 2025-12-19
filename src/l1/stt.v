Require Import l0all JMeqfacts ctt productivity function_combinator.
From Coq Require Import Arith Lia ClassicalFacts Basics.
Require Import sflib.
From Paco Require Import paco.
(* Axioms *)
From Coq Require Import FunctionalExtensionality Eqdep JMeq Classical.

Open Scope coco_scope.
Open Scope cocosym_scope.

(* Op for Operator *)
Record STTOp (B : Type) : Type := buildSTTOp
  {
    sttASPFunctor :> ASPFunctor B;
    (* equal to (cttNode B (build_CTTOp sttASPFunctor)) only propositionaly, not computationaly *)
    sttBuilder : (B -> CTT) -> CTT;
    sttEQ : forall (C : B -> CTT), sttBuilder C = cttNode B (build_CTTOp sttASPFunctor) C;
  }.
Arguments buildSTTOp {B}.
Arguments sttASPFunctor {B}.
Arguments sttBuilder {B}.
Arguments sttEQ {B}.

Inductive STT (A : Type) :=
  | STTLeaf (c : A)
  | STTNode
    (B : Type)
    (Op : STTOp B)
    (ch : B -> STT A).
Arguments STTLeaf {A}.
Arguments STTNode {A}.

Definition IdentSTT {A} (a : A) : STT A :=
  STTLeaf a.
Program Definition ConstSTT {A} (T : Type) : STT A :=
  STTNode Empty_set (buildSTTOp (build_ASPFunctor _ (@Const_SPF Empty_set T) dummy_hint) (fun x => [[ T ]]) _) (fun h => match h with end).
Next Obligation.
  unfold ConstCTT. f_equal. extensionality x. destruct x.
Qed.
Program Definition ExpnSTT {A} (E : Type) (s : STT A) : STT A :=
  STTNode unit (buildSTTOp (build_ASPFunctor _ (Unexpn_SPF E) singleton_expnunit_hint) (fun x => E [->] x tt) _) (fun _ => s).
Next Obligation.
  unfold ExpnCTT. f_equal. extensionality x. destruct x; reflexivity.
Qed.
Program Definition ListSTT {A} (s : STT A) : STT A :=
  STTNode unit (buildSTTOp (build_ASPFunctor _ Unlist_SPF dummy_hint) (fun x => [list] x tt) _) (fun _ => s).
Next Obligation.
  unfold ListCTT. f_equal. extensionality x. destruct x; reflexivity.
Qed.
Program Definition ProdSTT {A} (s1 s2 : STT A) :=
  STTNode bool (buildSTTOp (build_ASPFunctor _ Binprod_SPF singleton_unit_hint) (fun x => x true [*] x false) _) (fun b => if b then s1 else s2).
Next Obligation.
  unfold ProdCTT. f_equal. extensionality x. destruct x; reflexivity.
Qed.
Program Definition SumSTT {A} (s1 s2 : STT A) :=
  STTNode bool (buildSTTOp (build_ASPFunctor _ Bincoprod_SPF dummy_hint) (fun x => x true [+] x false) _) (fun b => if b then s1 else s2).
Next Obligation.
  unfold SumCTT. f_equal. extensionality x. destruct x; reflexivity.
Qed.

Fixpoint STT_to_F {A} (s : STT A) : (A -> Type) -> Type :=
  match s with
  | STTLeaf a => Ident a
  | STTNode B Op ch => iso.Comp (fun (b : B) => STT_to_F (ch b)) Op.(aF)
  end.

Fixpoint STT_to_SPF {A} (s : STT A) : SPFunctor (STT_to_F s) :=
  match s with
  | STTLeaf a => Ident_SPF a
  | STTNode B Op ch => @Comp_SPF _ _ _ _ Op.(aSPF) (fun b => STT_to_SPF (ch b))
  end.

Definition STT_to_SPE {A} (s : A -> STT A) : SPE :=
  build_SPE A (fun X a => STT_to_F (s a) X) (fun a => STT_to_SPF (s a)).

Fixpoint STT_to_CTT_help {A} (s : STT A)
  (F : (A -> Type) -> A -> Type)
  (SPF : forall a : A, SPFunctor (fun X => F X a)) : CTT :=
  match s with
  | STTLeaf a =>
      cttLeaf (existT _ (build_SPE A F SPF) a)
  | STTNode B Op ch =>
      Op.(sttBuilder) (fun b => STT_to_CTT_help (ch b) F SPF)
  end.

Definition STT_to_CTT {A} (s : A -> STT A) (a : A) : CTT :=
  STT_to_CTT_help (s a) (fun X a' => STT_to_F (s a') X) (fun a' => STT_to_SPF (s a')).

Definition STT_to_flatCTT {A} (s : A -> STT A) (a : A) : CTT :=
  SelfCTT (STT_to_SPE s) a.

Lemma flatCTT_eq_help {A} (s : A -> STT A) (a : A) (s' : STT A) :
  <[ STT_to_CTT_help s' (fun (X : A -> Type) (a' : A) => STT_to_F (s a') X) (fun a' : A => STT_to_SPF (s a')) ]> =
  <[ cttNode A (build_CTTOp (build_ASPFunctor (fun x : A -> Type => STT_to_F s' x) (STT_to_SPF s') dummy_hint)) (fun j : A => [/STT_to_SPE s | j /]) ]>.
Proof.
  induction s'; i; ss.
  rewrite sttEQ. unfold cttType, iso.Comp. simpl. f_equal. extensionality b.
  fold cttType. rewrite H. clear H. reflexivity.
Qed.
Lemma flatCTT_eq {A} (s : A -> STT A) (a : A) :
  <[ STT_to_CTT s a ]> = <[ STT_to_flatCTT s a ]>.
Proof.
  apply flatCTT_eq_help. auto.
Qed.
(* Note that it is NOT that STT_to_CTT s a = STT_to_flatCTT s a *)
Lemma flatCTT_eq_equiv {A} (s : A -> STT A) (a : A) :
  flatCTT_eq_help s a (s a) = flatCTT_eq s a.
Proof. apply UIP. Qed. (* In fact, can be proved without it *)

(* Until here No classic is used *)
(* CONVERSION *)
Definition lconv_eq (C1 C2 : CTT) (EQ : C2 = C1) : cFun C1 C2.
  subst. exact cid.
Defined.
Lemma lconv_eq_prod (C1 C2 : CTT) (EQ : C2 = C1) : productive (uniformP produce0) (lconv_eq C1 C2 EQ).
Proof.
  subst. unfold lconv_eq, eq_rect_r. simpl.
  apply cid_prod.
Qed.

(* flattening 2 cttNode into a single cttNode *)
Definition lconv_flat1 (A B : Type) (F_node : (B -> Type) -> Type) SPF_node (ch : B -> STT A) (k : A -> CTT) :
  cFun
    (cttNode A (build_CTTOp (build_ASPFunctor (fun x : A -> Type => iso.Comp (fun b : B => STT_to_F (ch b)) F_node x)
      (@Comp_SPF A B (fun b : B => @STT_to_F A (ch b)) F_node SPF_node (fun b : B => @STT_to_SPF A (ch b)))
      dummy_hint))
      k)
    (cttNode B (build_CTTOp (build_ASPFunctor F_node SPF_node dummy_hint))
      (fun b : B => cttNode A (build_CTTOp (build_ASPFunctor (fun x : A -> Type => STT_to_F (ch b) x)
        (STT_to_SPF (ch b))
        dummy_hint))
        k)
    ) :=
  id.
Lemma lconv_flat1_prod (A B : Type) (F_node : (B -> Type) -> Type) SPF_node (ch : B -> STT A) k :
  productive (uniformP produce0) (lconv_flat1 A B F_node SPF_node ch k).
Proof.
  eapply uniformP_G'H. eapply produce0_monotone.
  unfold lconv_flat1. ii. destruct n; try econs. ss. unfold id.
  unshelve epose proof (EQ (Some (fun _ => level_each 0)) _) as EQ1.
  { unfold uniformP_G'. splits; ss.
    - i. rewrite_lord. ss. i. apply each_lord_mon. nia.
    - i. specialize (H 0). clarify.
    - i. hexploit (H (S max) (S max)); ss. i. nia. }
  match type of c1 with <[ ?C ]> =>
    assert (EQ2 : forall b, @eq_upto C (l b) c1 c2)
  end.
  { i. apply EQ. unfold uniformP_G'. splits; ss; i.
    - rewrite_lord in H. ss. eapply H.
    - specialize (H 0). clarify.
    - pose proof (H (S max) (S max) eq_refl). nia. }
  clear EQ. rj2.
  match goal with
  | |- container_rel _ ?x ?y =>
    destruct x eqn:Heqc; destruct y eqn:Heqc0
  end.
  assert (x = x0).
  { rewrite_eq_upto in EQ1; ss.
    rj2 EQ1.
    match type of EQ1 with
    | container_rel _ ?x1 ?x1' =>
      match type of Heqc with
      | ?x2 = _ => replace x1 with x2 in EQ1 by reflexivity
      end;
      match type of Heqc0 with
      | ?x2 = _ => replace x1' with x2 in EQ1 by reflexivity
      end
    end.
    rewrite Heqc, Heqc0 in EQ1.
    inv EQ1. ss. }
  subst. econs. i. specialize (EQ2 i). destruct (l i); [|ss].
  rewrite_eq_upto in EQ2; ss. rj2 EQ2.
  match type of EQ2 with
  | container_rel _ ?x1 ?x1' =>
    match type of Heqc with
    | ?x2 = _ => replace x1 with x2 in EQ2 by reflexivity
    end;
    match type of Heqc0 with
    | ?x2 = _ => replace x1' with x2 in EQ2 by reflexivity
    end
  end.
  rewrite Heqc, Heqc0 in EQ2.
  inv EQ2. depdes H1 H2. ss.
Qed.
Definition lconv_flat2 (A B : Type) (F_node : (B -> Type) -> Type) SPF_node (ch : B -> STT A) (k : A -> CTT) :
  cFun
    (cttNode B (build_CTTOp (build_ASPFunctor F_node SPF_node dummy_hint))
      (fun b : B => cttNode A (build_CTTOp (build_ASPFunctor (fun x : A -> Type => STT_to_F (ch b) x)
        (STT_to_SPF (ch b))
        dummy_hint))
        k)
    )
    (cttNode A (build_CTTOp (build_ASPFunctor (fun x : A -> Type => iso.Comp (fun b : B => STT_to_F (ch b)) F_node x)
      (@Comp_SPF A B (fun b : B => @STT_to_F A (ch b)) F_node SPF_node (fun b : B => @STT_to_SPF A (ch b)))
      dummy_hint))
      k) :=
  id.
Lemma lconv_flat2_prod (A B : Type) (F_node : (B -> Type) -> Type) SPF_node (ch : B -> STT A) k :
  productive (uniformP produce0) (lconv_flat2 A B F_node SPF_node ch k).
Proof.
  eapply uniformP_G'H. eapply produce0_monotone.
  unfold lconv_flat2. ii. ss. destruct n; try econs. unfold id.
  eapply (EQ (Some (fun _ => Some l))).
  unfold uniformP_G'. splits; ss; i.
  - rewrite_lord. ss.
  - specialize (H 0); clarify.
  - specialize (H (S max) (S max) eq_refl). nia.
Qed.

(* changing hint of the outermost cttNode *)
Definition lconv_hint1 (B : Type) (F_node : (B -> Type) -> Type) SPF_node hint_node k :
  cFun
    (cttNode B (build_CTTOp (build_ASPFunctor F_node SPF_node dummy_hint)) k)
    (cttNode B (build_CTTOp (build_ASPFunctor F_node SPF_node hint_node)) k) :=
  id.
Lemma lconv_hint1_prod (B : Type) (F_node : (B -> Type) -> Type) SPF_node hint_node k :
  productive (uniformP produce0) (lconv_hint1 B F_node SPF_node hint_node k).
Proof.
  eapply uniformP_G'H. eapply produce0_monotone.
  ii. unfold lconv_hint1, id.
  apply EQ. unfold uniformP_G'. splits; ss; i.
  - unfold lord in H. unfold lord. ss. des_ifs.
  - specialize (H 0); clarify.
  - hexploit (H (S max) (S max)); ss. i; nia.
Qed.
Definition lconv_hint2 (B : Type) (F_node : (B -> Type) -> Type) SPF_node hint_node k :
  cFun
    (cttNode B (build_CTTOp (build_ASPFunctor F_node SPF_node hint_node)) k)
    (cttNode B (build_CTTOp (build_ASPFunctor F_node SPF_node dummy_hint)) k) :=
  id.
Lemma lconv_hint2_prod (B : Type) (F_node : (B -> Type) -> Type) SPF_node hint_node k :
  productive (uniformP produce0) (lconv_hint2 B F_node SPF_node hint_node k).
Proof.
  eapply uniformP_G'H. eapply produce0_monotone.
  ii. unfold lconv_hint2, id.
  apply EQ. unfold uniformP_G'. splits; ss; i.
  - unfold lord in H. unfold lord. ss. des_ifs.
  - specialize (H 0); clarify.
  - hexploit (H (S max) (S max)); ss. i; nia.
Qed.

(* composing lconv_eq, lconv_hint, lconv_flat to flatten STT_to_CTT_help *)
Fixpoint lconv1_pre {A} {s : A -> STT A} {a : A} (s0 : STT A) :
  cFun
    (cttNode A (build_CTTOp (build_ASPFunctor (fun x : A -> Type => STT_to_F s0 x) (STT_to_SPF s0) dummy_hint)) (fun j : A => [/STT_to_SPE s | j /]))
    (STT_to_CTT_help s0 (fun (X : A -> Type) (a' : A) => STT_to_F (s a') X) (fun a' : A => STT_to_SPF (s a'))) :=
  match s0 with
  | STTLeaf _ => cid
  | STTNode B Op ch =>
    (((lconv_eq _ _
          (Op.(sttEQ) (fun b : B => STT_to_CTT_help (ch b) (fun (X1 : A -> Type) (a' : A) => STT_to_F (s a') X1) (fun a' : A => STT_to_SPF (s a'))))
        ) ⊚
        (lconv_hint1 B Op.(aF) Op.(aSPF) Op.(aHint) _)
      ) ⊚
      ((fmap' (build_ASPFunctor Op.(aF) Op.(aSPF) dummy_hint) (fun b => @lconv1_pre A s a (ch b))) ⊚
        (lconv_flat1 A B Op.(aF) Op.(aSPF) ch _)
      )
    )
  end.

Lemma productive_lconv1_pre {A} {s : A -> STT A} {a : A} (s0 : STT A) :
  productive (uniformP produce0) (@lconv1_pre A s a s0).
Proof.
  induction s0; simpl.
  - ii. eapply (cid_prod n c1 c2). i. ss.
    apply (EQ (Some (fun _ => m))).
    unfold uniformP in *. ss.
    des; splits; ss; [left; eexists | right; do 2 eexists]; splits; subst; eauto.
  - apply productive_composition_produce0.
    + apply productive_composition_produce0.
      * apply lconv_flat1_prod.
      * apply productive_fmap'. auto.
    + apply productive_composition_produce0.
      * apply lconv_hint1_prod.
      * apply lconv_eq_prod.
Qed.

Fixpoint lconv2_pre {A} {s : A -> STT A} {a : A} (s0 : STT A) :
  cFun
    (STT_to_CTT_help s0 (fun (X : A -> Type) (a' : A) => STT_to_F (s a') X) (fun a' : A => STT_to_SPF (s a')))
    (cttNode A (build_CTTOp (build_ASPFunctor (fun x : A -> Type => STT_to_F s0 x) (STT_to_SPF s0) dummy_hint)) (fun j : A => [/STT_to_SPE s | j /])) :=
  match s0 with
  | STTLeaf _ => cid
  | STTNode B Op ch =>
    (((lconv_flat2 A B Op.(aF) Op.(aSPF) ch _) ⊚
        (fmap' (build_ASPFunctor Op.(aF) Op.(aSPF) dummy_hint) (fun b => @lconv2_pre A s a (ch b)))
      ) ⊚
      ((lconv_hint2 B Op.(aF) Op.(aSPF) Op.(aHint) _) ⊚
        (lconv_eq _ _
          (eq_sym (Op.(sttEQ) (fun b : B => STT_to_CTT_help (ch b) (fun (X1 : A -> Type) (a' : A) => STT_to_F (s a') X1) (fun a' : A => STT_to_SPF (s a')))))
        )
      )
    )
  end.
Lemma productive_lconv2_pre {A} {s : A -> STT A} {a : A} (s0 : STT A) :
  productive (uniformP produce0) (@lconv2_pre A s a s0).
Proof.
  induction s0; simpl.
  - ii. eapply (cid_prod n c1 c2). i. ss. destruct m as [m|]; ss.
    rewrite_eq_upto. ss. destruct (m c) eqn:EQ_mc; ss. eapply EQ. clear EQ.
    unfold uniformP in *. ss.
    des; splits; ss.
    + left. inv H1. subst. inv H0.
    + right. do 2 eexists. des_ifs. splits; eauto.
  - simpl. apply productive_composition_produce0.
    + apply productive_composition_produce0.
      * destruct Op, sttASPFunctor0. simpl in *. apply lconv_eq_prod.
      * apply lconv_hint2_prod.
    + apply productive_composition_produce0.
      * apply productive_fmap'. apply H.
      * apply lconv_flat2_prod.
Qed.

(* conv1_pre_equiv is proper for induction than conv1_equiv *)
Definition conv1_pre {A} {s : A -> STT A} {a : A} (s0 : STT A) :
  cFun
    (cttNode A (build_CTTOp (build_ASPFunctor (fun x : A -> Type => STT_to_F s0 x) (STT_to_SPF s0) dummy_hint)) (fun j : A => [/STT_to_SPE s | j /]))
    (STT_to_CTT_help s0 (fun (X : A -> Type) (a' : A) => STT_to_F (s a') X) (fun a' : A => STT_to_SPF (s a'))) :=
  fun x => eq_rect_r (fun T : Type => T) x (flatCTT_eq_help s a s0).
Definition conv2_pre {A} {s : A -> STT A} {a : A} (s0 : STT A) :
  cFun
    (STT_to_CTT_help s0 (fun (X : A -> Type) (a' : A) => STT_to_F (s a') X) (fun a' : A => STT_to_SPF (s a')))
    (cttNode A (build_CTTOp (build_ASPFunctor (fun x : A -> Type => STT_to_F s0 x) (STT_to_SPF s0) dummy_hint)) (fun j : A => [/STT_to_SPE s | j /])) :=
  fun x => eq_rect _ (fun T : Type => T) x _ (flatCTT_eq_help s a s0).

Lemma map_of_rect_id' B {A A'} (F_node : (B -> Type) -> Type) (SPF_node : SPFunctor F_node)
  (EQ : forall b : B, A b = A' b) (EQ' : F_node A = F_node A') :
  forall x : F_node A,
  map (fun (b : B) (x0 : A b) => eq_rect (A b) (fun y : Type => y) x0 (A' b) (EQ b)) x =
  eq_rect (F_node A) (fun y : Type => y) x (F_node A') EQ'.
Proof.
  i. assert (A = A') by (extensionality b; auto). subst.
  assert (H : EQ' = eq_refl) by apply UIP. subst. ss.
  match goal with
  | |- map ?f _ = _ =>
    enough (G : f = fun b => id)
  end. {
    rewrite G. apply MAP_ID. }
  extensionality b. extensionality x0.
  assert (H : EQ b = eq_refl) by apply UIP. rewrite H. ss.
Qed.
Lemma map_of_rect_id_r' B {A A'} (F_node : (B -> Type) -> Type) (SPF_node : SPFunctor F_node)
  (EQ : forall b : B, A b = A' b) (EQ' : F_node A = F_node A') :
  forall (x : F_node A'),
  SPF_node.(Fn).(Fnt).(map) (fun (b : B) x0 => eq_rect_r (fun T => T) x0 (EQ b)) x =
  eq_rect_r (fun T => T) x EQ'.
Proof.
  apply map_of_rect_id'.
Qed.

Lemma conv1_pre_equiv {A} {s : A -> STT A} {a : A} (s0 : STT A) :
  @lconv1_pre A s a s0 = @conv1_pre A s a s0.
Proof.
  induction s0; ss.
  -unfold conv1_pre, cid, id. extensionality x.
    match goal with |- _ = eq_rect_r _ _ ?EQ =>
      assert (H : EQ = eq_refl) by apply UIP; rewrite H; clear H
    end. ss.
  - unfold fcompose, fmap'. extensionality x.
    replace (fun b => lconv1_pre (ch b)) with
      (fun b => @conv1_pre _ s a (ch b)); swap 1 2.  {
      extensionality b. rewrite H. reflexivity. } clear H.
    unfold conv1_pre, lconv_eq, cid, lconv_hint1, lconv_flat1.
    unfold id at 2 3.
    unshelve erewrite map_of_rect_id_r'. {
      f_equal. extensionality b. apply flatCTT_eq_help. auto. }
    jm2eq.
    match goal with
    | |- context[eq_rect_r (fun T => T) x ?y] =>
      remember y as e; clear Heqe
    end.
    etransitivity. instantiate (1:= x). 2: rectjm.
    match goal with
    | |- JMeq (eq_rect_r _ _ _ ?z) _ =>
      remember z as p; assert (JMEQ : JMeq p x)
    end. {
      subst. rectjm. }
    clear Heqp.
    replace x with (id x) by reflexivity.
    unshelve eapply (jmeq_equal_f _ _ _ _ _ _ _ _ _ _ _ JMEQ); clear JMEQ p x.
    + rewrite e. reflexivity.
    + i. ss. rewrite sttEQ. (* ss. *)
      unfold cttType. fold @cttType. simpl. rewrite e. reflexivity.
    + clear e.
      remember (sttEQ _ _) as e. clear Heqe. rewrite e.
      unfold eq_rect_r. ss.
      match goal with |- @JMeq _ (@id ?T1) _ (@id ?T2) =>
        replace T2 with T1; ss
      end.
      unfold cttType. fold (@cttType). unfold iso.Comp. simpl. f_equal.
      extensionality b. apply flatCTT_eq_help. auto.
Qed.

Lemma conv2_pre_equiv {A} {s : A -> STT A} {a : A} (s0 : STT A) :
  @lconv2_pre A s a s0 = @conv2_pre A s a s0.
Proof.
  induction s0; ss.
  - unfold conv2_pre, cid, id. extensionality x.
    match goal with |- _ = eq_rect _ _ _ _ ?EQ =>
      assert (H : EQ = eq_refl) by apply UIP; rewrite H; clear H
    end. ss.
  - unfold fcompose, fmap'. extensionality x.
    replace (fun b => lconv2_pre (ch b)) with
      (fun b => @conv2_pre _ s a (ch b)); swap 1 2.  {
      extensionality b. rewrite H. reflexivity. } clear H.
    unfold conv2_pre, lconv_eq, cid, lconv_hint2, lconv_flat2.
    unfold id at 1 2.
    unshelve erewrite map_of_rect_id'. {
      f_equal. extensionality b. apply flatCTT_eq_help. apply a. }
    jm2eq.
    match goal with
    | |- context[eq_rect _ (fun T => T) x _ ?y] =>
      remember y as e; clear Heqe
    end.
    etransitivity. instantiate (1:= x). 2: rectjm.
    remember (eq_rect_r _ _ _) as y.
    etransitivity. instantiate (1:= y x). rectjm.
    unshelve eapply (jmeq_equal_f_simple _ _ _ y id).
    + i. ss. rewrite sttEQ. reflexivity.
    + subst. rectjm.
Qed.

(* Definition lconv1 {A} {s : A -> STT A} {a : A} : cFun (STT_to_flatCTT s a) (STT_to_CTT s a) :=
  @lconv1_pre A s a (s a). *)
(* Definition lconv2 {A} {s : A -> STT A} {a : A} : cFun (STT_to_CTT s a) (STT_to_flatCTT s a) :=
  @lconv2_pre A s a (s a). *)
(* final version of conv, wrapping lconv_pre with simple definition *)
Definition conv1 {A} {s : A -> STT A} {a : A} : cFun (STT_to_flatCTT s a) (STT_to_CTT s a) :=
  (* @conv1_pre A s a (s a). *)
  fun x => eq_rect_r (fun T : Type => T) x (flatCTT_eq s a).
Definition conv2 {A} {s : A -> STT A} {a : A} : cFun (STT_to_CTT s a) (STT_to_flatCTT s a) :=
  (* @conv2_pre A s a (s a). *)
  fun x => eq_rect _ (fun T : Type => T) x _ (flatCTT_eq s a).
Lemma conv1_equiv {A} {s : A -> STT A} {a : A} :
  @lconv1_pre A s a (s a) = @conv1 A s a.
Proof.
  rewrite conv1_pre_equiv.
  unfold conv1_pre, conv1.
  rewrite flatCTT_eq_equiv. ss.
Qed.
Lemma conv2_equiv {A} {s : A -> STT A} {a : A} :
  @lconv2_pre A s a (s a) = @conv2 A s a.
Proof.
  rewrite conv2_pre_equiv.
  unfold conv2_pre, conv2.
  rewrite flatCTT_eq_equiv. ss.
Qed.

Definition productivity_conv1 {A} {s : A -> STT A} {a : A} : Rel2 (level (STT_to_flatCTT s a)) (level (STT_to_CTT s a)) :=
  uniformP produce0.
Definition productivity_conv2 {A} {s : A -> STT A} {a : A} : Rel2 (level (STT_to_CTT s a)) (level (STT_to_flatCTT s a)) :=
  uniformP produce0.
(* Lemma productive_lconv1 {A} {s : A -> STT A} {a : A} :
  productive (uniformP produce0) (@lconv1 A s a).
Proof.
  apply productive_lconv1_pre.
Qed.
Lemma productive_lconv2 {A} {s : A -> STT A} {a : A} :
  productive (uniformP produce0) (@lconv2 A s a).
Proof.
  apply productive_lconv2_pre.
Qed. *)
Lemma productive_conv1 {A} {s : A -> STT A} {a : A} :
  productive productivity_conv1 (@conv1 A s a).
Proof.
  rewrite <- conv1_equiv. apply productive_lconv1_pre.
Qed.
Lemma productive_conv2 {A} {s : A -> STT A} {a : A} :
  productive productivity_conv2 (@conv2 A s a).
Proof.
  rewrite <- conv2_equiv. apply productive_lconv2_pre.
Qed.

Lemma lconv1_pre_lconv2_pre {A} (s : A -> STT A) (a : A) (s0 : STT A) :
  forall x, @lconv1_pre _ s a s0 (@lconv2_pre _ s a s0 x) = x.
Proof.
  induction s0; i; ss.
  unfold fcompose, lconv_eq, lconv_hint1, lconv_hint2, lconv_flat1, lconv_flat2.
  unfold id, fmap'. rewrite MAP_COMPOSE.
  match goal with |- context[map ?f] =>
    match type of f with
    | ?X => replace f with ((fun _ x => x) : X); swap 1 2
    end
  end. {
    extensionality i. extensionality x0. rewrite H; ss. }
  rewrite MAP_ID.
  unfold eq_rect_r.
  rewrite eq_sym_involutive.
  match goal with
  | |- context[sttEQ ?x ?y] => remember (sttEQ x y) as e
  end.
  clear Heqe.
  match type of e with
  | ?x = ?y => remember x as c; remember y as c0
  end.
  clear Heqc Heqc0.
  subst. ss.
Qed.
(* Lemma lconv1_lconv2 {A} (s : A -> STT A) (a : A) : forall (x : <[ STT_to_CTT s a ]>), lconv1 (lconv2 x) = x.
Proof.
  i. apply lconv1_pre_lconv2_pre.
Qed. *)
Lemma lconv2_pre_lconv1_pre {A} (s : A -> STT A) (a : A) (s0 : STT A) :
  forall x, @lconv2_pre _ s a s0 (@lconv1_pre _ s a s0 x) = x.
Proof.
  induction s0; i; ss.
  unfold fcompose, lconv_eq, lconv_hint1, lconv_hint2, lconv_flat1, lconv_flat2.
  unfold id, fmap'.
  unfold eq_rect_r at 2.
  match goal with |- context[eq_sym ?x] =>
    remember (eq_sym x); clear Heqe
  end.
  replace x with (@map B Op.(aF) Op.(aSPF).(Fn).(Fnt) _ _ (fun _ => id) x) at 2; swap 1 2. {
    rewrite MAP_ID. ss. }
  match goal with |- _ = map ?f _ =>
    replace f with ((fun i x0 => @lconv2_pre A s a (ch i) (@lconv1_pre A s a (ch i) x0)))
  end; swap 1 2. {
    f_equal. extensionality i. extensionality x0. rewrite H. ss. }
  rewrite <-(MAP_COMPOSE _ _ _ (fun i : B => @lconv1_pre A s a (ch i)) (fun i : B => lconv2_pre (ch i))).
  f_equal.
  rewrite <-e. ss.
Qed.

(* Lemma lconv2_lconv1 {A} (s : A -> STT A) (a : A) : forall (x : <[ STT_to_flatCTT s a ]>), lconv2 (lconv1 x) = x.
Proof.
  i. apply lconv2_pre_lconv1_pre.
Qed. *)
Lemma conv1_conv2 {A} (s : A -> STT A) (a : A) : forall (x : <[ STT_to_CTT s a ]>), conv1 (conv2 x) = x.
Proof.
  i. rewrite <- conv1_equiv, <- conv2_equiv. apply lconv1_pre_lconv2_pre.
Qed.
Lemma conv2_conv1 {A} (s : A -> STT A) (a : A) : forall (x : <[ STT_to_flatCTT s a ]>), conv2 (conv1 x) = x.
Proof.
  i. rewrite <- conv1_equiv, <- conv2_equiv. apply lconv2_pre_lconv1_pre.
Qed.

(* fold and unfold for stt *)
Definition stt_fold_E {A} {s : A -> STT A} {a : A} : { x : cFun (STT_to_CTT s a) [/ STT_to_SPE s | a /] | x = ctt_fold ⊚ conv2 }.
Proof. eexists. reflexivity. Qed.
Definition stt_fold {A} {s : A -> STT A} {a : A} : cFun (STT_to_CTT s a) [/ STT_to_SPE s | a /] :=
  proj1_sig stt_fold_E.
Lemma rewrite_stt_fold {A} {s : A -> STT A} {a : A} : @stt_fold A s a = ctt_fold ⊚ conv2.
Proof. unfold stt_fold. destruct stt_fold_E; ss. Qed.

Definition stt_unfold_E {A} {s : A -> STT A} {a : A} : { x : cFun [/ STT_to_SPE s | a /] (STT_to_CTT s a) | x = conv1 ⊚ ctt_unfold }.
Proof. eexists. reflexivity. Qed.
Definition stt_unfold {A} {s : A -> STT A} {a : A} : cFun [/ STT_to_SPE s | a /] (STT_to_CTT s a) :=
  proj1_sig stt_unfold_E.
Lemma rewrite_stt_unfold {A} {s : A -> STT A} {a : A} : @stt_unfold A s a = conv1 ⊚ ctt_unfold.
Proof. unfold stt_unfold. destruct stt_unfold_E; ss. Qed.

Lemma stt_fold_stt_unfold {A} (s : A -> STT A) {a : A} (x : <[/ STT_to_SPE s | a /]>) :
  stt_fold (stt_unfold x) = x.
Proof.
  rewrite rewrite_stt_fold, rewrite_stt_unfold. unfold fcompose. rewrite conv2_conv1. rewrite ctt_fold_ctt_unfold. reflexivity.
Qed.

Lemma stt_unfold_stt_fold {A} (s : A -> STT A) {a : A} (x : <[ STT_to_CTT s a ]>) :
  stt_unfold (stt_fold x) = x.
Proof.
  rewrite rewrite_stt_fold, rewrite_stt_unfold. unfold fcompose. rewrite ctt_unfold_ctt_fold. rewrite conv1_conv2. reflexivity.
Qed.

Theorem productive_stt_fold {A} {s : A -> STT A} (a : A) :
  productive (uniformP (produce 1)) (@stt_fold A s a).
Proof.
  eapply uniformP_G'H. eapply produce_monotone.
  eapply productive_inclusion.
  - rewrite rewrite_stt_fold. eapply productive_composition.
    + eapply productive_inclusion''. eapply uniformP_HG'. eapply produce0_monotone. eapply productive_conv2.
    + eapply productive_inclusion''. eapply uniformP_HG'. eapply produce_monotone. eapply productive_ctt_fold.
  - unfold "<.>", rel_composition, uniformP_G', produce, "=R>", productivity_conv2.
    i. des. splits; ss; i.
    + des_ifs. eapply R1ab4. apply (R1ab1 (S n) H).
    + specialize (H 1). ss.
    + exfalso. specialize (H (S max+1) (max+1-0) eq_refl). nia.
Qed.

Theorem productive_stt_unfold {A} {s : A -> STT A} (a : A) :
  productive (uniformP (consume 1)) (@stt_unfold A s a).
Proof.
  eapply uniformP_G'H. eapply consume_monotone.
  eapply productive_inclusion.
  - rewrite rewrite_stt_unfold. eapply productive_composition.
    + eapply uniformP_HG'. eapply consume_monotone. eapply productive_ctt_unfold.
    + eapply uniformP_HG'. eapply produce0_monotone. eapply productive_conv1.
  - unfold productivity_conv1, "<.>", rel_composition, uniformP_G', produce0, "=R>".
    i. des. split; ss. i. eauto.
Qed.


(* Unit case *)
Inductive STTU :=
  | STTULeaf
  | STTUNode
    (B : Type)
    (Op : STTOp B)
    (ch : B -> STTU).

Definition IdentSTTU : STTU :=
  STTULeaf.
Program Definition ConstSTTU (T : Type) : STTU :=
  STTUNode Empty_set (buildSTTOp (build_ASPFunctor _ (@Const_SPF Empty_set T) dummy_hint) (fun x => [[ T ]]) _) (fun h => match h with end).
Next Obligation.
  unfold ConstCTT. f_equal. extensionality x. destruct x.
Qed.
Program Definition ExpnSTTU (E : Type) (s : STTU) : STTU :=
  STTUNode unit (buildSTTOp (build_ASPFunctor _ (Unexpn_SPF E) singleton_expnunit_hint) (fun x => E [->] x tt) _) (fun _ => s).
Next Obligation.
  unfold ExpnCTT. f_equal. extensionality x. destruct x; reflexivity.
Qed.
Program Definition ListSTTU (s : STTU) : STTU :=
  STTUNode unit (buildSTTOp (build_ASPFunctor _ Unlist_SPF dummy_hint) (fun x => [list] x tt) _) (fun _ => s).
Next Obligation.
  unfold ListCTT. f_equal. extensionality x. destruct x; reflexivity.
Qed.
Program Definition ProdSTTU (s1 s2 : STTU) :=
  STTUNode bool (buildSTTOp (build_ASPFunctor _ Binprod_SPF singleton_unit_hint) (fun x => x true [*] x false) _) (fun b => if b then s1 else s2).
Next Obligation.
  unfold ProdCTT. f_equal. extensionality x. destruct x; reflexivity.
Qed.
Program Definition SumSTTU (s1 s2 : STTU) :=
  STTUNode bool (buildSTTOp (build_ASPFunctor _ Bincoprod_SPF dummy_hint) (fun x => x true [+] x false) _) (fun b => if b then s1 else s2).
Next Obligation.
  unfold SumCTT. f_equal. extensionality x. destruct x; reflexivity.
Qed.

Fixpoint STTU_to_F (s : STTU) : (unit -> Type) -> Type :=
  match s with
  | STTULeaf => Ident tt
  | STTUNode B Op ch => iso.Comp (fun (b : B) => STTU_to_F (ch b)) Op.(aF)
  end.

Fixpoint STTU_to_SPF (s : STTU) : SPFunctor (fun X => STTU_to_F s (fun _ => X tt)) :=
  match s with
  | STTULeaf => Ident_SPF tt
  | STTUNode B Op ch => @Comp_SPF _ _ _ _ Op.(aSPF) (fun b => STTU_to_SPF (ch b))
  end.

Definition STTU_to_SPEU (s : STTU) : SPEU :=
  build_SPEU (fun X => STTU_to_F s (fun _ => X)) (STTU_to_SPF s).

Fixpoint STTU_to_CTT_help (s : STTU)
  (F : (unit -> Type) -> unit -> Type)
  (SPF : forall i : unit, SPFunctor (fun x : unit -> Type => F x i)) : CTT :=
  match s with
  | STTULeaf => cttLeaf (existT _ (build_SPE _ F SPF) tt)
  | STTUNode B Op ch => Op.(sttBuilder) (fun b => STTU_to_CTT_help (ch b) F SPF)
  end.

Definition STTU_to_CTT (s : STTU) : CTT :=
  STTU_to_CTT_help s (fun X _ => STTU_to_F s (fun _ => X tt)) (fun _ => STTU_to_SPF s).

Definition STTU_to_flatCTT (s : STTU) : CTT := SelfCTTU (STTU_to_SPEU s).

Lemma flatCTTU_eq_help (s : STTU) (s' : STTU) :
  <[ STTU_to_CTT_help s' (fun (X : unit -> Type) (_ : unit) => STTU_to_F s (fun _ : unit => X tt)) (fun _ : unit => STTU_to_SPF s) ]> =
  <[ cttNode unit (build_CTTOp (build_ASPFunctor (fun X : unit -> Type => speUF (STTU_to_SPEU s') (X tt)) (speUSPF (STTU_to_SPEU s')) dummy_hint)) (fun j : unit => [/STTU_to_SPEU s | j /]) ]>.
Proof.
  induction s'; i; ss.
  rewrite sttEQ. unfold cttType. fold @cttType.
  unfold iso.Comp. simpl. f_equal. extensionality b.
  rewrite H; auto.
Qed.
Lemma flatCTTU_eq (s : STTU) :
  <[ STTU_to_CTT s ]> = <[ STTU_to_flatCTT s ]>.
Proof.
  apply flatCTTU_eq_help.
Qed.
Lemma flatCTTU_eq_equiv (s : STTU) :
  flatCTTU_eq_help s s = flatCTTU_eq s.
Proof. apply UIP. Qed. (* In fact, can be proved without it *)

Definition lconvU_flat1 (B : Type) (F_node : (B -> Type) -> Type) SPF_node (ch : B -> STTU) (k : unit -> CTT) :
  cFun
    (cttNode unit (build_CTTOp (build_ASPFunctor (fun x : unit -> Type => iso.Comp (fun b : B => STTU_to_F (ch b)) F_node (fun _ : unit => x tt))
      (@Comp_SPF unit B (fun (b : B) (X : unit -> Type) => STTU_to_F (ch b) (fun _ : unit => X tt)) F_node SPF_node (fun b : B => STTU_to_SPF (ch b)))
      dummy_hint))
      k)
    (cttNode B (build_CTTOp (build_ASPFunctor F_node SPF_node dummy_hint))
      (fun b : B =>
      cttNode unit (build_CTTOp (build_ASPFunctor (fun x : unit -> Type => STTU_to_F (ch b) (fun _ : unit => x tt)) (STTU_to_SPF (ch b)) dummy_hint))
      k)
    ) :=
  id.
Definition lconvU_flat2 (B : Type) (F_node : (B -> Type) -> Type) SPF_node (ch : B -> STTU) (k : unit -> CTT) :
  cFun
    (cttNode B (build_CTTOp (build_ASPFunctor F_node SPF_node dummy_hint))
      (fun b : B =>
      cttNode unit (build_CTTOp (build_ASPFunctor (fun x : unit -> Type => STTU_to_F (ch b) (fun _ : unit => x tt)) (STTU_to_SPF (ch b)) dummy_hint))
      k)
    )
    (cttNode unit (build_CTTOp (build_ASPFunctor (fun x : unit -> Type => iso.Comp (fun b : B => STTU_to_F (ch b)) F_node (fun _ : unit => x tt))
      (@Comp_SPF unit B (fun (b : B) (X : unit -> Type) => STTU_to_F (ch b) (fun _ : unit => X tt)) F_node SPF_node (fun b : B => STTU_to_SPF (ch b)))
      dummy_hint))
      k) :=
  id.
Lemma lconvU_flat1_prod (B : Type) (F_node : (B -> Type) -> Type) SPF_node (ch : B -> STTU) (k : unit -> CTT) :
  productive (uniformP produce0) (lconvU_flat1 B F_node SPF_node ch k).
Proof.
  eapply uniformP_G'H. eapply produce0_monotone.
  unfold lconvU_flat1. ii. destruct n; try econs. ss. unfold id.
  unshelve epose proof (EQ (Some (fun _ => level_each 0)) _) as EQ1.
  { unfold uniformP_G'. splits; ss.
    - i. rewrite_lord. ss. i. apply each_lord_mon. nia.
    - i. specialize (H 0). clarify.
    - i. hexploit (H (S max) (S max)); ss. i. nia. }
  match type of c1 with <[ ?C ]> =>
    assert (EQ2 : forall b, @eq_upto C (l b) c1 c2)
  end.
  { i. apply EQ. unfold uniformP_G'. splits; ss; i.
    - rewrite_lord in H. ss. eapply H.
    - specialize (H 0). clarify.
    - pose proof (H (S max) (S max) eq_refl). nia. }
  clear EQ. rj2.
  match goal with
  | |- container_rel _ ?x ?y =>
    destruct x eqn:Heqc; destruct y eqn:Heqc0
  end.
  assert (x = x0).
  { rewrite_eq_upto in EQ1; ss.
    rj2 EQ1.
    match type of EQ1 with
    | container_rel _ ?x1 ?x1' =>
      match type of Heqc with
      | ?x2 = _ => replace x1 with x2 in EQ1 by reflexivity
      end;
      match type of Heqc0 with
      | ?x2 = _ => replace x1' with x2 in EQ1 by reflexivity
      end
    end.
    rewrite Heqc, Heqc0 in EQ1.
    inv EQ1. ss. }
  subst. econs. i. specialize (EQ2 i). destruct (l i); [|ss].
  rewrite_eq_upto in EQ2; ss. rj2 EQ2.
  match type of EQ2 with
  | container_rel _ ?x1 ?x1' =>
    match type of Heqc with
    | ?x2 = _ => replace x1 with x2 in EQ2 by reflexivity
    end;
    match type of Heqc0 with
    | ?x2 = _ => replace x1' with x2 in EQ2 by reflexivity
    end
  end.
  rewrite Heqc, Heqc0 in EQ2.
  inv EQ2. depdes H1 H2. ss.
Qed.
Lemma lconvU_flat2_prod (B : Type) (F_node : (B -> Type) -> Type) SPF_node (ch : B -> STTU) (k : unit -> CTT) :
  productive (uniformP produce0) (lconvU_flat2 B F_node SPF_node ch k).
Proof.
  eapply uniformP_G'H. eapply produce0_monotone.
  unfold lconvU_flat2. ii. ss. destruct n; try econs. unfold id.
  eapply (EQ (Some (fun _ => Some l))).
  unfold uniformP_G'. splits; ss; i.
  - rewrite_lord. ss.
  - specialize (H 0); clarify.
  - specialize (H (S max) (S max) eq_refl). nia.
Qed.

Fixpoint lconv1U_pre {s : STTU} (s0 : STTU) :
  cFun
    (cttNode unit (build_CTTOp (build_ASPFunctor (fun x : unit -> Type => speUF (STTU_to_SPEU s0) (x tt)) (speUSPF (STTU_to_SPEU s0)) dummy_hint)) (fun j : unit => [/STTU_to_SPEU s | j /]))
    (STTU_to_CTT_help s0 (fun (X : unit -> Type) (_ : unit) => STTU_to_F s (fun _ : unit => X tt)) (fun _ : unit => STTU_to_SPF s)) :=
  match s0 with
  | STTULeaf => cid
  | STTUNode B Op ch =>
    ((lconv_eq _ _
        (Op.(sttEQ) (fun a : B => STTU_to_CTT_help (ch a) (fun (X : unit -> Type) (_ : unit) => STTU_to_F s (fun _ : unit => X tt)) (fun _ : unit => STTU_to_SPF s)))
      ) ⊚
      (lconv_hint1 B Op.(aF) Op.(aSPF) Op.(aHint) _)
    ) ⊚
    ((fmap' (build_ASPFunctor Op.(aF) Op.(aSPF) dummy_hint) (fun b => @lconv1U_pre s (ch b))) ⊚
      (lconvU_flat1 B Op.(aF) Op.(aSPF) ch _)
    )
  end.
Lemma productive_lconv1U_pre {s : STTU} (s0 : STTU) :
  productive (uniformP produce0) (@lconv1U_pre s s0).
Proof.
  induction s0; simpl.
  - ii. eapply (cid_prod n c1 c2). i. ss.
    apply (EQ (Some (fun _ => m))).
    unfold uniformP in *. ss.
    des; splits; ss; [left; eexists | right; do 2 eexists]; splits; subst; eauto.
  - apply productive_composition_produce0.
    + apply productive_composition_produce0.
      * apply lconvU_flat1_prod.
      * apply productive_fmap'. auto.
    + apply productive_composition_produce0.
      * apply lconv_hint1_prod.
      * apply lconv_eq_prod.
Qed.

Fixpoint lconv2U_pre {s : STTU} (s0 : STTU) :
  cFun
    (STTU_to_CTT_help s0 (fun (X : unit -> Type) (_ : unit) => STTU_to_F s (fun _ : unit => X tt)) (fun _ : unit => STTU_to_SPF s))
    (cttNode unit (build_CTTOp (build_ASPFunctor (fun x : unit -> Type => speUF (STTU_to_SPEU s0) (x tt)) (speUSPF (STTU_to_SPEU s0)) dummy_hint)) (fun j : unit => [/STTU_to_SPEU s | j /])) :=
  match s0 with
  | STTULeaf => cid
  | STTUNode B Op ch =>
    ((lconvU_flat2 B Op.(aF) Op.(aSPF) ch _) ⊚
      (fmap' (build_ASPFunctor Op.(aF) Op.(aSPF) dummy_hint) (fun b => @lconv2U_pre s (ch b)))
    ) ⊚
    ((lconv_hint2 B Op.(aF) Op.(aSPF) Op.(aHint) _) ⊚
      (lconv_eq _ _
        (eq_sym (Op.(sttEQ) (fun a : B => STTU_to_CTT_help (ch a) (fun (X : unit -> Type) (_ : unit) => STTU_to_F s (fun _ : unit => X tt)) (fun _ : unit => STTU_to_SPF s))))
      )
    )
  end.
Lemma productive_lconv2U_pre {s : STTU} (s0 : STTU) :
  productive (uniformP produce0) (@lconv2U_pre s s0).
Proof.
  induction s0; simpl.
  - ii. eapply (cid_prod n c1 c2). i. ss. destruct m as [m|]; ss.
    rewrite_eq_upto. ss. destruct (m tt) eqn:EQ_mc; ss. eapply EQ. clear EQ.
    unfold uniformP in *. ss.
    des; splits; ss.
    + left. inv H1. subst. inv H0.
    + right. do 2 eexists. des_ifs. splits; eauto.
  - simpl. apply productive_composition_produce0.
    + apply productive_composition_produce0.
      * destruct Op, sttASPFunctor0. simpl in *. apply lconv_eq_prod.
      * apply lconv_hint2_prod.
    + apply productive_composition_produce0.
      * apply productive_fmap'. apply H.
      * apply lconvU_flat2_prod.
Qed.

Definition conv1U_pre {s : STTU} (s0 : STTU) :
  cFun
    (cttNode unit (build_CTTOp (build_ASPFunctor (fun x : unit -> Type => speUF (STTU_to_SPEU s0) (x tt)) (speUSPF (STTU_to_SPEU s0)) dummy_hint)) (fun j : unit => [/STTU_to_SPEU s | j /]))
    (STTU_to_CTT_help s0 (fun (X : unit -> Type) (_ : unit) => STTU_to_F s (fun _ : unit => X tt)) (fun _ : unit => STTU_to_SPF s)) :=
  fun x => eq_rect_r (fun T : Type => T) x (flatCTTU_eq_help s s0).
Definition conv2U_pre {s : STTU} (s0 : STTU) :
  cFun
    (STTU_to_CTT_help s0 (fun (X : unit -> Type) (_ : unit) => STTU_to_F s (fun _ : unit => X tt)) (fun _ : unit => STTU_to_SPF s))
    (cttNode unit (build_CTTOp (build_ASPFunctor (fun x : unit -> Type => speUF (STTU_to_SPEU s0) (x tt)) (speUSPF (STTU_to_SPEU s0)) dummy_hint)) (fun j : unit => [/STTU_to_SPEU s | j /])) :=
  fun x => eq_rect _ (fun T : Type => T) x _ (flatCTTU_eq_help s s0).

Lemma conv1U_pre_equiv {s : STTU} (s0 : STTU) :
  @lconv1U_pre s s0 = @conv1U_pre s s0.
Proof.
  induction s0; ss.
  -unfold conv1U_pre, cid, id. extensionality x.
    match goal with |- _ = eq_rect_r _ _ ?EQ =>
      assert (H : EQ = eq_refl) by apply UIP; rewrite H; clear H
    end. ss.
  - unfold fcompose, fmap'. extensionality x.
    replace (fun b => lconv1U_pre (ch b)) with
      (fun b => @conv1U_pre s (ch b)); swap 1 2.  {
      extensionality b. rewrite H. reflexivity. } clear H.
    unfold conv1U_pre, lconv_eq, cid, lconv_hint1, lconvU_flat1.
    unfold id at 2 3.
    unshelve erewrite map_of_rect_id_r'. {
      f_equal. extensionality b. apply flatCTTU_eq_help. }
    jm2eq.
    match goal with
    | |- context[eq_rect_r (fun T => T) x ?y] =>
      remember y as e; clear Heqe
    end.
    etransitivity. instantiate (1:= x). 2: rectjm.
    match goal with
    | |- JMeq (eq_rect_r _ _ _ ?z) _ =>
      remember z as p; assert (JMEQ : JMeq p x)
    end. {
      subst. rectjm. }
    clear Heqp.
    replace x with (id x) by reflexivity.
    unshelve eapply (jmeq_equal_f _ _ _ _ _ _ _ _ _ _ _ JMEQ); clear JMEQ p x.
    + rewrite e. reflexivity.
    + i. ss. rewrite sttEQ. (* ss. *)
      unfold cttType. fold @cttType. simpl. rewrite e. reflexivity.
    + clear e.
      remember (sttEQ _ _) as e. clear Heqe. rewrite e.
      unfold eq_rect_r. ss.
      match goal with |- @JMeq _ (@id ?T1) _ (@id ?T2) =>
        replace T2 with T1; ss
      end.
      unfold cttType. fold (@cttType). unfold iso.Comp. simpl. f_equal.
      extensionality b. apply flatCTTU_eq_help.
Qed.
Lemma conv2U_pre_equiv {s : STTU} (s0 : STTU) :
  @lconv2U_pre s s0 = @conv2U_pre s s0.
Proof.
  induction s0; ss.
  - unfold conv2U_pre, cid, id. extensionality x.
    match goal with |- _ = eq_rect _ _ _ _ ?EQ =>
      assert (H : EQ = eq_refl) by apply UIP; rewrite H; clear H
    end. ss.
  - unfold fcompose, fmap'. extensionality x.
    replace (fun b => lconv2U_pre (ch b)) with
      (fun b => @conv2U_pre s (ch b)); swap 1 2.  {
      extensionality b. rewrite H. reflexivity. } clear H.
    unfold conv2U_pre, lconv_eq, cid, lconv_hint2, lconvU_flat2.
    unfold id at 1 2.
    unshelve erewrite map_of_rect_id'. {
      f_equal. extensionality b. apply flatCTTU_eq_help. }
    jm2eq.
    match goal with
    | |- context[eq_rect _ (fun T => T) x _ ?y] =>
      remember y as e; clear Heqe
    end.
    etransitivity. instantiate (1:= x). 2: rectjm.
    remember (eq_rect_r _ _ _) as y.
    etransitivity. instantiate (1:= y x). rectjm.
    unshelve eapply (jmeq_equal_f_simple _ _ _ y id).
    + i. ss. rewrite sttEQ. reflexivity.
    + subst. rectjm.
Qed.

(* Definition lconv1U {s : STTU} : cFun (STTU_to_flatCTT s) (STTU_to_CTT s) :=
  @lconv1U_pre s s. *)
Definition conv1U {s : STTU} : cFun (STTU_to_flatCTT s) (STTU_to_CTT s) :=
  fun x => eq_rect_r (fun T : Type => T) x (flatCTTU_eq s).
(* Definition lconv2U {s : STTU} : cFun (STTU_to_CTT s) (STTU_to_flatCTT s) :=
  @lconv2U_pre s s. *)
Definition conv2U {s : STTU} : cFun (STTU_to_CTT s) (STTU_to_flatCTT s) :=
  fun x => eq_rect <[ STTU_to_CTT s ]> (fun T : Type => T) x <[ STTU_to_flatCTT s ]> (flatCTTU_eq s).
Lemma conv1U_equiv {s : STTU} :
  @lconv1U_pre s s = @conv1U s.
Proof.
  rewrite conv1U_pre_equiv.
  unfold conv1U_pre, conv1U.
  rewrite flatCTTU_eq_equiv. ss.
Qed.
Lemma conv2U_equiv {s : STTU} :
  @lconv2U_pre s s = @conv2U s.
Proof.
  rewrite conv2U_pre_equiv.
  unfold conv2U_pre, conv2U.
  rewrite flatCTTU_eq_equiv. ss.
Qed.

Definition productivity_conv1U {s : STTU} : Rel2 (level (STTU_to_flatCTT s)) (level (STTU_to_CTT s)) :=
  uniformP produce0.
Definition productivity_conv2U {s : STTU} : Rel2 (level (STTU_to_CTT s)) (level (STTU_to_flatCTT s)) :=
  uniformP produce0.
(* Lemma productive_lconv1U (s : STTU) :
  productive (uniformP produce0) (@lconv1U s).
Proof.
  apply productive_lconv1U_pre.
Qed.
Lemma productive_lconv2U (s : STTU) :
  productive (uniformP produce0) (@lconv2U s).
Proof.
  apply productive_lconv2U_pre.
Qed. *)
Lemma productive_conv1U (s : STTU) :
  productive productivity_conv1U (@conv1U s).
Proof.
  rewrite <- conv1U_equiv. apply productive_lconv1U_pre.
Qed.
Lemma productive_conv2U (s : STTU) :
  productive productivity_conv2U (@conv2U s).
Proof.
  rewrite <- conv2U_equiv. apply productive_lconv2U_pre.
Qed.

Lemma lconv1U_pre_lconv2U_pre (s : STTU) (s0 : STTU) :
  forall x, @lconv1U_pre s s0 (@lconv2U_pre s s0 x) = x.
Proof.
  induction s0; i; ss.
  unfold fcompose, lconv_eq, lconv_hint1, lconv_hint2, lconvU_flat1, lconvU_flat2.
  unfold id, fmap'. rewrite MAP_COMPOSE.
  match goal with |- context[map ?f] =>
    match type of f with
    | ?X => replace f with ((fun _ x => x) : X); swap 1 2
    end
  end. {
    extensionality i. extensionality x0. rewrite H; ss. }
  rewrite MAP_ID.
  unfold eq_rect_r.
  rewrite eq_sym_involutive.
  match goal with
  | |- context[sttEQ ?x ?y] => remember (sttEQ x y) as e
  end.
  clear Heqe.
  match type of e with
  | ?x = ?y => remember x as c; remember y as c0
  end.
  clear Heqc Heqc0.
  subst. ss.
Qed.
(* Lemma lconv1U_lconv2U (s : STTU) : forall (x : <[ STTU_to_CTT s ]>), lconv1U (lconv2U x) = x.
Proof.
  i. apply lconv1U_pre_lconv2U_pre.
Qed. *)
Lemma lconv2U_pre_lconv1U_pre (s : STTU) (s0 : STTU) :
  forall x, @lconv2U_pre s s0 (@lconv1U_pre s s0 x) = x.
Proof.
  induction s0; i; ss.
  unfold fcompose, lconv_eq, lconv_hint1, lconv_hint2, lconvU_flat1, lconvU_flat2.
  unfold id, fmap'.
  unfold eq_rect_r at 2.
  match goal with |- context[eq_sym ?x] =>
    remember (eq_sym x); clear Heqe
  end.
  replace x with (@map B Op.(aF) Op.(aSPF).(Fn).(Fnt) _ _ (fun _ => id) x) at 2; swap 1 2. {
    rewrite MAP_ID. ss. }
  match goal with |- _ = map ?f _ =>
    replace f with ((fun i x0 => @lconv2U_pre s (ch i) (@lconv1U_pre s (ch i) x0)))
  end; swap 1 2. {
    f_equal. extensionality i. extensionality x0. rewrite H. ss. }
  rewrite <-(MAP_COMPOSE _ _ _ (fun i : B => @lconv1U_pre s (ch i)) (fun i : B => lconv2U_pre (ch i))).
  f_equal.
  rewrite <-e. ss.
Qed.
(* Lemma lconv2U_lconv1U (s : STTU) : forall (x : <[ STTU_to_flatCTT s ]>), lconv2U (lconv1U x) = x.
Proof.
  i. apply lconv2U_pre_lconv1U_pre.
Qed. *)
Lemma conv1U_conv2U (s : STTU) : forall (x : <[ STTU_to_CTT s ]>), conv1U (conv2U x) = x.
Proof.
  i. rewrite <- conv1U_equiv, <- conv2U_equiv. apply lconv1U_pre_lconv2U_pre.
Qed.
Lemma conv2U_conv1U (s : STTU) : forall (x : <[ STTU_to_flatCTT s ]>), conv2U (conv1U x) = x.
Proof.
  i. rewrite <- conv1U_equiv, <- conv2U_equiv. apply lconv2U_pre_lconv1U_pre.
Qed.

Definition stt_foldU_E {s : STTU} : { x : cFun (STTU_to_CTT s) [/ STTU_to_SPEU s /] | x = ctt_foldU ⊚ conv2U }.
Proof. eexists. reflexivity. Qed.
Definition stt_foldU {s : STTU} : cFun (STTU_to_CTT s) [/ STTU_to_SPEU s /] :=
  proj1_sig stt_foldU_E.
Lemma rewrite_stt_foldU {s : STTU} : @stt_foldU s = ctt_foldU ⊚ conv2U.
Proof. unfold stt_foldU. destruct stt_foldU_E; ss. Qed.

Definition stt_unfoldU_E {s : STTU} : { x : cFun [/ STTU_to_SPEU s /] (STTU_to_CTT s) | x = conv1U ⊚ ctt_unfoldU }.
Proof. eexists. reflexivity. Qed.
Definition stt_unfoldU {s : STTU} : cFun [/ STTU_to_SPEU s /] (STTU_to_CTT s) :=
  proj1_sig stt_unfoldU_E.
Lemma rewrite_stt_unfoldU {s : STTU} : @stt_unfoldU s = conv1U ⊚ ctt_unfoldU.
Proof. unfold stt_unfoldU. destruct stt_unfoldU_E; ss. Qed.

Definition stt_foldU_stt_unfoldU {s : STTU} (x : <[/ STTU_to_SPEU s /]>) :
  stt_foldU (stt_unfoldU x) = x.
Proof.
  rewrite rewrite_stt_foldU, rewrite_stt_unfoldU. unfold fcompose, ctt_foldU, ctt_unfoldU. rewrite conv2U_conv1U. apply ctt_fold_ctt_unfold.
Qed.

Definition stt_unfoldU_stt_foldU {s : STTU} (x : <[ STTU_to_CTT s ]>) :
  stt_unfoldU (stt_foldU x) = x.
Proof.
  rewrite rewrite_stt_foldU, rewrite_stt_unfoldU. unfold fcompose, ctt_foldU, ctt_unfoldU. rewrite ctt_unfold_ctt_fold. apply conv1U_conv2U.
Qed.

Theorem productive_stt_foldU {s : STTU} :
  productive (uniformP (produce 1)) (@stt_foldU s).
Proof.
  eapply uniformP_G'H. eapply produce_monotone.
  eapply productive_inclusion.
  - rewrite rewrite_stt_foldU. eapply productive_composition.
    + eapply productive_inclusion''. eapply uniformP_HG'. eapply produce0_monotone. eapply productive_conv2U.
    + eapply productive_inclusion''. eapply uniformP_HG'. eapply produce_monotone. eapply productive_ctt_foldU.
  - unfold productivity_conv2U. unfold "<.>", rel_composition, uniformP_G', produce, "=R>", produce0.
    i. des. splits; ss; i.
    + des_ifs. apply R1ab4. apply (R1ab1 (S n) H).
    + specialize (H 1). ss.
    + exfalso. specialize (H (S max+1) (max+1-0) eq_refl). nia.
Qed.

Theorem productive_stt_unfoldU {s : STTU} :
  productive (uniformP (consume 1)) (@stt_unfoldU s).
Proof.
  eapply uniformP_G'H. eapply consume_monotone.
  eapply productive_inclusion.
  - rewrite rewrite_stt_unfoldU. eapply productive_composition.
    + eapply uniformP_HG'. eapply consume_monotone. eapply productive_ctt_unfoldU.
    + eapply uniformP_HG'. eapply produce0_monotone. eapply productive_conv1U.
  - unfold productivity_conv1U. unfold "<.>", rel_composition, uniformP_G', produce, "=R>", produce0.
    i. des. split; ss. i. eauto.
Qed.

Close Scope cocosym_scope.

Coercion ConstSTT : Sortclass >-> Funclass.
Coercion ConstSTTU : Sortclass >-> STTU.

(** STT Language Notation *)

(* cf. Software Foundations Volume 1 (UPenn) *)

Declare Custom Entry cocosyn.
Declare Custom Entry cocosyn_aux.
Declare Custom Entry cocosynU.
Declare Custom Entry cocosyn_auxU.

(* U+27EC ⟬, U+27ED ⟭ *)
Notation "⟬ι e ⟭" := e (e custom cocosyn_aux) : cocosym_scope.
Notation "e" := e (in custom cocosyn_aux at level 0, e custom cocosyn) : cocosym_scope.
Notation "[ x ]" := x (in custom cocosyn, x at level 99) : cocosym_scope.
Notation "x" := x (in custom cocosyn at level 0, x constr at level 0) : cocosym_scope.
Notation "x * y" := (ProdSTT x y) (in custom cocosyn at level 40, left associativity) : cocosym_scope.
Notation "x + y" := (SumSTT x y) (in custom cocosyn at level 50, left associativity) : cocosym_scope.
Notation "E -> y" := (ExpnSTT E y) (in custom cocosyn at level 45, left associativity) : cocosym_scope.
Notation "'list' x" := (ListSTT x) (in custom cocosyn at level 30, right associativity) : cocosym_scope.
Notation "| x |" := (ConstSTT x) (in custom cocosyn at level 30, right associativity) : cocosym_scope.
Notation "(-) < c >" := (IdentSTT c) (in custom cocosyn at level 0, no associativity) : cocosym_scope.

(* Unit case *)
Notation "⟬ e ⟭" := e (e custom cocosyn_auxU) : cocosym_scope.
Notation "e" := e (in custom cocosyn_auxU at level 0, e custom cocosynU) : cocosym_scope.
Notation "[ x ]" := x (in custom cocosynU, x at level 99) : cocosym_scope.
Notation "x" := x (in custom cocosynU at level 0, x constr at level 0) : cocosym_scope.
Notation "x * y" := (ProdSTTU x y) (in custom cocosynU at level 40, left associativity) : cocosym_scope.
Notation "x + y" := (SumSTTU x y) (in custom cocosynU at level 50, left associativity) : cocosym_scope.
Notation "E -> y" := (ExpnSTTU E y) (in custom cocosynU at level 45, left associativity) : cocosym_scope.
Notation "'list' x" := (ListSTTU x) (in custom cocosynU at level 30, right associativity) : cocosym_scope.
Notation "| x |" := (ConstSTTU x) (in custom cocosynU at level 30, right associativity) : cocosym_scope.
Notation "(-)" := (IdentSTTU) (in custom cocosynU at level 0, no associativity) : cocosym_scope.


Variant bsm_case {A} {s : A -> STT A}
  (self: forall a, <[/ STT_to_SPE s | a /]> -> <[/ STT_to_SPE s | a /]> -> Prop) :
  forall a, <[ STT_to_CTT s a ]> -> <[ STT_to_CTT s a ]> -> Prop :=
| bsm_node a nd1 nd2
    (IH_bsm: (STT_to_SPF (s a)).(Fn).(rel) self (@conv2 A s a nd1) (conv2 nd2)) :
  bsm_case self a nd1 nd2.
Variant bsm_gen {A} {s : A -> STT A}
  self : forall a, <[/ STT_to_SPE s | a /]> -> <[/ STT_to_SPE s | a /]> -> Prop :=
| _bsm_gen a c1 c2
    (bsm_GEN: bsm_case self a (stt_unfold c1) (stt_unfold c2)) :
  bsm_gen self a c1 c2.

Definition bsm {A} {s : A -> STT A} := paco3 (@bsm_gen A s) bot3.

Lemma bsm_gen_eq_pre {A} {s : A -> STT A} Q a c1 c2:
  bsm_gen Q a c1 c2 <->
  (STT_to_SPF (s a)).(Fn).(rel) Q
  (conv2 (stt_unfold c1))
  (conv2 (stt_unfold c2)).
Proof.
  split; i.
  - depdes H. depdes bsm_GEN. exact IH_bsm.
  - econs. econs. exact H.
Qed.

Lemma bsm_mon {A} {s : A -> STT A} : monotone3 (@bsm_gen A s).
Proof.
  unfold monotone3. i. induction IN.
  econs. depdes bsm_GEN.
  econs. ss.
  eapply (@rel_monotone _ (fun X a => STT_to_F (s a) X) (fun a => STT_to_SPF (s a))); cycle 1.
  - apply IH_bsm.
  - i. apply LE. ss.
Qed.
#[export] Hint Resolve bsm_mon: paco.

Lemma bsm_eq_help {A} {s : A -> STT A} :
  forall r a (c c0 : <[ [/ STT_to_SPE s | a /] ]>),
  bsm_gen r a c c0 <->
  (@bisim_gen (STT_to_SPE s)) r a c c0.
Proof.
  split; i.
  - depdes H. depdes bsm_GEN. do 2 econs.
    rewrite rewrite_stt_unfold in IH_bsm. unfold fcompose in IH_bsm. do 2 rewrite conv2_conv1 in IH_bsm. rewrite_ctt_unfold. ss.
  - depdes H. depdes bisim_GEN. do 2 econs.
    rewrite rewrite_stt_unfold. unfold fcompose. do 2 rewrite conv2_conv1. rewrite_ctt_unfold in IH_bisim. ss.
Qed.

Theorem bsm_eq {A} {s : A -> STT A} a c1 c2
  (bsm : (@bsm A s) a c1 c2) :
  c1 = c2.
Proof.
  eapply bisim_eq. ss.
  (* possible as both bsm and bisim are paco3 *)
  eapply paco3_mon_bot; eauto.
  i. apply bsm_eq_help. auto.
Qed.
Ltac bsm_eq := eapply bsm_eq.

Theorem bsm_eq_inv {A} {s : A -> STT A} a c1 c2
  (eq : c1 = c2) :
  (@bsm A s) a c1 c2.
Proof.
  i. subst. depgen c2. depgen a.
  pcofix CIH. i. pfold. econs. econs.
  eapply REL_REFLXIVE. i. right. ss.
Qed.

Theorem bsm_eq_equiv {A} {s : A -> STT A} a c1 c2 :
  (@bsm A s a c1 c2) <-> c1 = c2.
Proof.
  i. split; i.
  - eapply bsm_eq. ss.
  - eapply bsm_eq_inv. ss.
Qed.

Variant bsm_caseU {s : STTU}
  (self: <[/ STTU_to_SPEU s /]> -> <[/ STTU_to_SPEU s /]> -> Prop) :
  <[ STTU_to_CTT s ]> -> <[ STTU_to_CTT s ]> -> Prop :=
| bsm_nodeU nd1 nd2
    (IH_bsm: (STTU_to_SPF s).(Fn).(rel) (fun _ => self) (@conv2U s nd1) (conv2U nd2)) :
  bsm_caseU self nd1 nd2.
Variant bsm_genU {s : STTU}
  self : <[/ STTU_to_SPEU s /]> -> <[/ STTU_to_SPEU s /]> -> Prop :=
| _bsm_genU c1 c2
    (bsm_GEN: bsm_caseU self (stt_unfoldU c1) (stt_unfoldU c2)) :
  bsm_genU self c1 c2.

Definition bsmU {s : STTU} := paco2 (@bsm_genU s) bot2.

Lemma bsm_genU_eq {s : STTU} Q c1 c2:
  bsm_genU Q c1 c2 <->
  (STTU_to_SPF s).(Fn).(rel) (fun _ => Q)
  (conv2U (stt_unfoldU c1))
  (conv2U (stt_unfoldU c2)).
Proof.
  split; i.
  - depdes H. depdes bsm_GEN. exact IH_bsm.
  - econs. econs. exact H.
Qed.

Lemma bsmU_mon {s : STTU} : monotone2 (@bsm_genU s).
Proof.
  ii. induction IN.
  econs. depdes bsm_GEN.
  econs. ss.
  eapply (@rel_monotone _ (fun X _ => STTU_to_F s (fun _ => X tt)) (fun _ => STTU_to_SPF s) _ _ tt); cycle 1.
  - apply IH_bsm.
  - i. apply LE. ss.
Qed.
#[export] Hint Resolve bsm_mon: paco.

Definition sttU_map (xs : STTU) (x : STTU) :=
  (@map _ _ (SPFunctor_Container (@degree _ _ (STTU_to_SPF x))).(Fn).(Fnt) (coin (STTU_to_SPEU xs)) (fun _ => <[ [/ STTU_to_SPEU xs /] ]>)).

Definition idskewU (xs : STTU) : forall (i : unit), <[ STTU_to_SPEU xs | i ]> -> <[ [/ STTU_to_SPEU xs /] ]> :=
  (fun i : unit => match i as u
    return (<[ STTU_to_SPEU xs | u ]> -> <[ [/ STTU_to_SPEU xs /] ]>) with
    | tt => @id (<[ STTU_to_SPEU xs | tt ]>)
  end).

Lemma sttU_map_idskewU {xs : STTU} {x : STTU} :
  forall c,
  (sttU_map xs x) (idskewU xs)
    ((@NT _ _ _ _ _ (STTU_to_SPF x).(ISO).(Tr) (coin (STTU_to_SPEU xs))) c) =
  (@NT _ _ _ _ _ (STTU_to_SPF x).(ISO).(Tr) (fun _ => <[ [/ STTU_to_SPEU xs /] ]>)) c.
Proof.
  i. unfold sttU_map.
  match goal with | |- map _ ?x = ?y =>
    destruct x eqn:Heqc0; destruct y eqn:Heqc1
  end.
  ss. unfold sigTimply. ss.
  remember (@NT _ _ _ _ _ (STTU_to_SPF x).(ISO).(Tr)) as nt. clear Heqnt. ss.
  unfold cttType in *. ss.
  assert (EQ : coin (STTU_to_SPEU xs) = fun _ : unit => <[ STTU_to_SPEU xs | tt ]>).
  { extensionality u. destruct u. ss. }
  match type of Heqc0 with | ?x ?c = _ =>
    match type of Heqc1 with | ?y ?c = _ =>
      assert (JMEQ : JMeq (x c) (y c)); [assert (JMEQ' : JMeq x y) |]
    end
  end.
  - rewrite EQ. ss.
  - unshelve eapply (jmeq_equal_f_simple _ _ _ _ _ _ JMEQ').
    i. ss. rewrite EQ. reflexivity.
  - rewrite Heqc0, Heqc1 in JMEQ. clear Heqc0 Heqc1.
    assert (x0 = x1). {
      jm2eq. unshelve eapply (jmeq_projT1 _ _ eq_refl _ _ _ _ _ JMEQ).
      rewrite EQ. reflexivity. }
    subst. f_equal.
    extensionality i. destruct i. extensionality p. ss. unfold id.
    eapply equal_f. jm2eq.
    unshelve eapply (jmeq_equal_f_simple _ _ _ c0 c1).
    + i. destruct a. reflexivity.
    + unshelve eapply (jmeq_projT2 _ _ eq_refl _ _ _ _ _ JMEQ).
      rewrite EQ. ss.
Qed.

Lemma bsmU_then_bisim {s : STTU} x y (BSM : bsmU x y) : @bisim (STTU_to_SPEU s) tt x y.
Proof.
  depgen y x. pcofix CIH. i. pfold. econs.
  punfold BSM; [|eapply bsmU_mon]. depdes BSM. depdes bsm_GEN. econs.
  rewrite rewrite_stt_unfoldU in IH_bsm.
  unfold fcompose, ctt_unfoldU in IH_bsm.
  do 2 rewrite conv2U_conv1U in IH_bsm.
  rewrite <- rewrite_ctt_unfold in IH_bsm.
  rj2 IH_bsm. rj2.
  inv IH_bsm.
  match goal with
  | |- container_rel _ ?x ?y =>
    destruct x eqn:Heqc; destruct y eqn:Heqc0
  end.
  rewrite <- (@sttU_map_idskewU s s) in H, H0.
  rewrite Heqc in H. rewrite Heqc0 in H0.
  unfold sttU_map in *. ss. unfold sigTimply in H, H0. ss. depdes H H0.
  econs. i. destruct i.
  specialize (H1 tt p). ss.
  destruct H1; [|ss].
  right. auto.
Qed.

Theorem bsmU_eq {s : STTU} c1 c2
  (bsm : (@bsmU s) c1 c2) :
  c1 = c2.
Proof.
  apply bisim_eq. ss. eapply bsmU_then_bisim. auto.
Qed.
Ltac bsmU_eq := eapply bsmU_eq.

Theorem bsmU_eq_inv {s : STTU} c1 c2
  (eq : c1 = c2) :
  (@bsmU s) c1 c2.
Proof.
  subst. depgen c2. pcofix CIH. i. pfold. econs. econs.
  eapply REL_REFLXIVE. i. right. ss.
Qed.

Theorem bsmU_eq_equiv {s : STTU} c1 c2 :
  (@bsmU s c1 c2) <-> c1 = c2.
Proof.
  i. split; i.
  - eapply bsmU_eq. ss.
  - eapply bsmU_eq_inv. ss.
Qed.

Global Opaque stt_unfold stt_fold stt_unfoldU stt_foldU.
Global Opaque STT_to_SPF STTU_to_SPF.

Open Scope cocosym_scope.

Record cRawU : Type :=
  build_cRawU {
    cRawU_STTU : STTU;
    cRawU_CTT :> CTT := [/ STTU_to_SPEU cRawU_STTU /];
    cRawU_Type : Type := <[ cRawU_CTT ]>;
    cfoldU := @stt_foldU cRawU_STTU;
    cunfoldU := @stt_unfoldU cRawU_STTU;
    clevelU := level cRawU_CTT;
  }.
Record cRaw (A : Type) : Type :=
  build_cRaw {
    cRaw_STT : A -> STT A;
    cRaw_CTT :> A -> CTT := fun a => [/ STT_to_SPE cRaw_STT | a /];
    cRaw_Type : A -> Type := fun a => <[ cRaw_CTT a ]>;
    cfold := @stt_fold A cRaw_STT;
    cunfold := @stt_unfold A cRaw_STT;
    clevel := fun a => level (cRaw_CTT a);
  }.
Arguments build_cRaw {A}.
Arguments cRaw_STT {A}.
Arguments cRaw_CTT {A}.
Arguments cfold {A}.
Arguments cunfold {A}.
Notation "'ρ'" := (build_cRawU) (at level 0).
Notation "'ρι'" := (build_cRaw) (at level 0).

Lemma cfold_stt_fold {A} {R : cRaw A} : R.(cfold) = @stt_fold A R.(cRaw_STT).
Proof. ss. Qed.
Lemma cunfold_stt_unfold {A} {R : cRaw A} : R.(cunfold) = @stt_unfold A R.(cRaw_STT).
Proof. ss. Qed.
Lemma rewrite_cfold {A} {R : cRaw A} {a : A} : R.(cfold) a = ctt_fold ⊚ conv2.
Proof. unfold cfold. apply rewrite_stt_fold. Qed.
Lemma rewrite_cunfold {A} {R : cRaw A} {a : A} : R.(cunfold) a = conv1 ⊚ ctt_unfold.
Proof. unfold cunfold. apply rewrite_stt_unfold. Qed.
Lemma cfold_cunfold {A} {R : cRaw A} {a : A} x :
  R.(cfold) a (R.(cunfold) a x) = x.
Proof. unfold cfold, cunfold. apply stt_fold_stt_unfold. Qed.
Lemma cunfold_cfold {A} {R : cRaw A} {a : A} x :
  R.(cunfold) a (R.(cfold) a x) = x.
Proof. unfold cfold, cunfold. apply stt_unfold_stt_fold. Qed.
Theorem productive_cfold {A} {R : cRaw A} {a : A} :
  productive (uniformP (produce 1)) (R.(cfold) a).
Proof. unfold cfold. apply productive_stt_fold. Qed.
Theorem productive_cunfold {A} {R : cRaw A} {a : A} :
  productive (uniformP (consume 1)) (R.(cunfold) a).
Proof. unfold cunfold. apply productive_stt_unfold. Qed.

Lemma cfoldU_stt_foldU {R : cRawU} : R.(cfoldU) = @stt_foldU R.(cRawU_STTU).
Proof. ss. Qed.
Lemma cunfoldU_stt_unfoldU {R : cRawU} : R.(cunfoldU) = @stt_unfoldU R.(cRawU_STTU).
Proof. ss. Qed.
Lemma rewrite_cfoldU {R : cRawU} : R.(cfoldU) = ctt_foldU ⊚ conv2U.
Proof. unfold cfoldU. apply rewrite_stt_foldU. Qed.
Lemma rewrite_cunfoldU {R : cRawU} : R.(cunfoldU) = conv1U ⊚ ctt_unfoldU.
Proof. unfold cunfoldU. apply rewrite_stt_unfoldU. Qed.
Definition cfoldU_cunfoldU {R : cRawU} x :
  R.(cfoldU) (R.(cunfoldU) x) = x.
Proof. unfold cfoldU, cunfoldU. apply stt_foldU_stt_unfoldU. Qed.
Definition cunfoldU_cfoldU {R : cRawU} x :
  R.(cunfoldU) (R.(cfoldU) x) = x.
Proof. unfold cfoldU, cunfoldU. apply stt_unfoldU_stt_foldU. Qed.
Theorem productive_cfoldU {R : cRawU} :
  productive (uniformP (produce 1)) R.(cfoldU).
Proof. unfold cfoldU. apply productive_stt_foldU. Qed.
Theorem productive_cunfoldU {R : cRawU} :
  productive (uniformP (consume 1)) R.(cunfoldU).
Proof. unfold cunfoldU. apply productive_stt_unfoldU. Qed.

Lemma bsm_gen_eq {A} {R : cRaw A} Q a c1 c2:
  bsm_gen Q a c1 c2 <->
  (STT_to_SPF (R.(cRaw_STT) a)).(Fn).(rel) Q
  (conv2 (R.(cunfold) a c1))
  (conv2 (R.(cunfold) a c2)).
Proof. unfold cunfold. apply bsm_gen_eq_pre. Qed.
Lemma rbsm_genU_eq {R : cRawU} Q c1 c2:
  bsm_genU Q c1 c2 <->
  (STTU_to_SPF R.(cRawU_STTU)).(Fn).(rel) (fun _ => Q)
  (conv2U (R.(cunfoldU) c1))
  (conv2U (R.(cunfoldU) c2)).
Proof. unfold cunfoldU. apply bsm_genU_eq. Qed.

Global Opaque cfold cunfold cfoldU cunfoldU.

Close Scope cocosym_scope.