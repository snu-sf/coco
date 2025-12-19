Require Import l0all.
From Coq Require Import RelationClasses Arith Bool Lia ChoiceFacts ClassicalFacts.
Require Import sflib.
(* Axioms *)
From Coq Require Import FunctionalExtensionality Eqdep.
Require Import decidable_equality_classical.

(* About Record ASPFunctor *)

(* ASPFunctor for augmented SPF *)
Record ASPFunctor (A : Type) : Type := build_ASPFunctor
  {
    (* aDec : forall a1 a2 : A, decidable_eq a1 a2; *)
    aF : (A -> Type) -> Type;
    aSPF : SPFunctor aF;
    aHint : singleton_clue (aSPF.(shape));
    (* aLvl :> FLvl A; *)
  }.
Arguments build_ASPFunctor {A}.
Arguments aF {A}.
Arguments aSPF {A}.
Arguments aHint {A}.
(* Arguments aLvl {A}. *)

(* Op for Operator *)
Record CTTOp (A : Type) : Type := build_CTTOp
  {
    cttASPFunctor :> ASPFunctor A;
  }.
Arguments build_CTTOp {A}.
Arguments cttASPFunctor {A}.

(* CTT for Coinductive-leafed Type Tree *)
Inductive CTT : Type :=
  | cttLeaf (spe : { C : SPE & C.(speI) })
  | cttNode
    (A : Type)
    (Op : CTTOp A)
    (Ch : A -> CTT).

Fixpoint cttType (C : CTT) : Type :=
  match C with
  | cttLeaf spe => <[ projT1 spe | projT2 spe ]>
  | cttNode A Op Ch => Op.(aF) (fun (a : A) => cttType (Ch a))
  end.
Arguments cttType : simpl never.
Notation "<[ C ]>" := (cttType C) (at level 0) : coco_scope.

Definition IdentCTT (spe : SPE) (i : spe.(speI)) : CTT :=
  cttLeaf (existT _ spe i).
Notation "[/ C | i /]" := ((IdentCTT) C i) (at level 0) : coco_scope.
Notation "<[/ C | i /]>" := (<[ [/ C | i /] ]>) (at level 0) : coco_scope.

Definition UnitSPE {F : Type -> Type} (SPF : SPFunctor (fun X => F (X tt))) : SPEU :=
  build_SPEU _ SPF.

Definition IdentCTTU (spe : SPEU) : CTT :=
  cttLeaf (existT _ (spe : SPE) tt).
Notation "[/ C /]" := ((IdentCTTU) C) (at level 0) : coco_scope.
Notation "<[/ C /]>" := (<[ [/ C /] ]>) (at level 0) : coco_scope.

Definition SelfCTT (spe : SPE) (i : spe.(speI)) : CTT :=
  cttNode spe.(speI) (build_CTTOp (build_ASPFunctor _ (spe.(speSPF) i) dummy_hint)) (fun j => IdentCTT spe j).
(* Notation "$ C" := (SelfCTT C) (at level 70) : coco_scope. *)

Definition SelfCTTU (spe : SPEU) : CTT :=
  cttNode unit (build_CTTOp (build_ASPFunctor _ spe.(speUSPF) dummy_hint)) (fun j => IdentCTT spe j).
(* Notation "$u C" := (SelfCTTU C) (at level 70) : coco_scope. *)

Definition ConstCTT (A : Type) : CTT :=
  cttNode Empty_set (build_CTTOp (build_ASPFunctor _ (@Const_SPF Empty_set A) dummy_hint)) (fun x => match x with end).
Notation "[[ A ]]" := ((ConstCTT) A) (at level 0) : coco_scope.
Notation "<[[ A ]]>" := (<[ [[ A ]] ]>) (at level 0) : coco_scope.
Coercion ConstCTT : Sortclass >-> CTT.

Definition ExpnCTT (A : Type) (C : CTT) : CTT :=
  cttNode unit (build_CTTOp (build_ASPFunctor _ (Unexpn_SPF A) singleton_expnunit_hint)) (fun _ => C).
Notation "E [->] C" := ((ExpnCTT) E C) (at level 74, left associativity) : coco_scope.

Definition ListCTT (C : CTT) : CTT :=
  cttNode unit (build_CTTOp (build_ASPFunctor _ Unlist_SPF dummy_hint)) (fun _ => C).
Notation "[list] C" := (ListCTT C) (at level 71, left associativity) : coco_scope.

Definition ProdCTT (C1 C2 : CTT) : CTT :=
  cttNode bool (build_CTTOp (build_ASPFunctor _ Binprod_SPF singleton_unit_hint)) (fun b => if b then C1 else C2).
Notation "C1 [*] C2" := ((ProdCTT) C1 C2) (at level 72, left associativity) : coco_scope.

Definition SumCTT (C1 C2 : CTT) : CTT :=
  cttNode bool (build_CTTOp (build_ASPFunctor _ Bincoprod_SPF dummy_hint)) (fun b => if b then C1 else C2).
Notation "C1 [+] C2" := ((SumCTT) C1 C2) (at level 73, left associativity) : coco_scope.

Definition NonDgnFunCTT (A : Type) (C : A -> CTT) : CTT :=
  cttNode A (build_CTTOp (build_ASPFunctor _ (DepFun_SPF A) singleton_expnunit_hint)) C.
Notation "E [|->>] C" := ((NonDgnFunCTT) E C) (at level 74, left associativity) : coco_scope.
(* syntactic sugar of NonDgnFunCTT *)
Notation "E [|->] C" := (NonDgnFunCTT E (fun _ => C)) (at level 74, left associativity) : coco_scope.

Definition NonDgnPairCTT (A : Type) (C : A -> CTT) : CTT :=
  cttNode A (build_CTTOp (build_ASPFunctor _ (DepPair_SPF A) dummy_hint)) C.
Notation "E [|**] C" := ((NonDgnPairCTT) E C) (at level 72, left associativity) : coco_scope.
(* syntactic sugar of NonDgnPairCTT *)
Notation "E [|*] C" := (NonDgnPairCTT E (fun _ => C)) (at level 72, left associativity) : coco_scope.

(* cFun series *)

Definition cFun (C D : CTT) : Type :=
  <[ C ]> -> <[ D ]>.
Notation "C --> D" := (cFun C D) (at level 98, no associativity) : coco_scope.
Definition c2Fun (C1 D1 C2 D2 : CTT) : Type :=
  cFun C1 D1 -> cFun C2 D2.
Notation "C1 --> D1 ==> C2 --> D2" := (c2Fun C1 D1 C2 D2) (at level 98, D1 at next level, C2 at next level) : coco_scope.
Definition cFunI {I : Type} (C1 C2 : I -> CTT) : Type :=
  forall j, cFun (C1 j) (C2 j).
Notation "C -ι-> D" := (cFunI C D) (at level 98, no associativity) : coco_scope.
Definition c2FunI {I1 I2 : Type} (C1 C2 : I1 -> CTT) (C3 C4 : I2 -> CTT) : Type :=
  (cFunI C1 C2) -> (cFunI C3 C4).
Notation "C1 -ι-> D1 ==> C2 -ι-> D2" := (c2FunI C1 D1 C2 D2) (at level 98, D1 at next level, C2 at next level) : coco_scope.

(* level (and auxiliary hlevel) *)

Fixpoint level (C : CTT) : Type :=
  match C with
  | cttLeaf _ => nat
  | cttNode A _ Ch => option (forall (a : A), level (Ch a))
  end.
Fixpoint hlevel (C : CTT) : Type :=
  match C with
  | cttLeaf _ => hnat
  | cttNode A _ Ch => option (forall (a : A), hlevel (Ch a))
  end.

Fixpoint level_to_hlevel (C : CTT) : level C -> hlevel C :=
  match C with
  | cttLeaf _ => nat_to_hnat
  | cttNode A _ Ch => option_map (fun X a => level_to_hlevel (Ch a) (X a))
  end.
Arguments level_to_hlevel {C}.

Definition level_bot {C} : level C :=
  match C with
  | cttLeaf _ => 0
  | _ => None
  end.
Definition hlevel_bot {C} : hlevel C :=
  match C with
  | cttLeaf _ => 0
  | _ => None
  end.

Lemma hlevel_bot_level_bot {C} : hlevel_bot = @level_to_hlevel C level_bot.
Proof.
  induction C; ss.
Qed.

Fixpoint level_each {C : CTT} (k : nat) : level C :=
  match C with
  | cttLeaf spe => k
  | cttNode A _ _ => Some (fun a => level_each k)
  end.
Fixpoint hlevel_each {C : CTT} (k : hnat) : hlevel C :=
  match C with
  | cttLeaf spe => k
  | cttNode A _ _ => Some (fun a => hlevel_each k)
  end.

Lemma level_each_hlevel_each {C} : forall m : nat,
  hlevel_each m = @level_to_hlevel C (level_each m).
Proof.
  induction C; ss.
  i. f_equal. extensionality a. auto.
Qed.

Definition hlevel_top {C} : hlevel C :=
  hlevel_each infinity.

Definition cRel C1 C2 : Type :=
  Rel2 (level C1) (level C2).
Notation "C1 -P-> C2" := (cRel C1 C2) (at level 96, left associativity) : coco_scope.
Definition cProd {C1 C2} (F : cFun C1 C2) : Type :=
  C1 -P-> C2.

(* order in level (lord/hlord, pord/hpord) *)

Fixpoint lord {C : CTT} : Rel2 (level C) (level C) :=
  match C with
  | cttLeaf spe => fun m n => m <= n
  | cttNode A Op Ch => (match Op.(aHint) with
    (* shape is not neccessarily singleton *)
    | right _ => fun m n => (match m,n with
      | Some m', Some n' => forall a, lord (m' a) (n' a)
      | Some _, None => False
      | _, _ => True
      end)
    (* shape is singleton *)
    | left _ => fun m n => (match m,n with
      | Some m', Some n' => forall a, lord (m' a) (n' a)
      | Some m', None => forall a, lord (m' a) level_bot
      | _, _ => True
      end)
    end )
  end.
Notation "X <l= Y" := (lord X Y) (at level 70, no associativity) : coco_scope.

Lemma rewrite_lord_1 {C : CTT}
  (l1 l2 : level C) :
  (match C return (Rel2 (level C) (level C)) with
  | cttLeaf spe => fun m n => m <= n
  | cttNode A Op Ch => (match Op.(aHint) with
    (* shape is not neccessarily singleton *)
    | right _ => fun m n => (match m,n with
      | Some m', Some n' => forall a, lord (m' a) (n' a)
      | Some _, None => False
      | _, _ => True
      end)
    (* shape is singleton *)
    | left _ => fun m n => (match m,n with
      | Some m', Some n' => forall a, lord (m' a) (n' a)
      | Some m', None => forall a, lord (m' a) level_bot
      | _, _ => True
      end)
    end )
  end) l1 l2 ->
  lord l1 l2.
Proof. depgen C. induction C; ss. Qed.
Lemma rewrite_lord_2 {C : CTT}
  (l1 l2 : level C) :
  lord l1 l2 ->
  (match C return (Rel2 (level C) (level C)) with
  | cttLeaf spe => fun m n => m <= n
  | cttNode A Op Ch => (match Op.(aHint) with
    (* shape is not neccessarily singleton *)
    | right _ => fun m n => (match m,n with
      | Some m', Some n' => forall a, lord (m' a) (n' a)
      | Some _, None => False
      | _, _ => True
      end)
    (* shape is singleton *)
    | left _ => fun m n => (match m,n with
      | Some m', Some n' => forall a, lord (m' a) (n' a)
      | Some m', None => forall a, lord (m' a) level_bot
      | _, _ => True
      end)
    end )
  end) l1 l2.
Proof. depgen C. induction C; ss. Qed.
Tactic Notation "rewrite_lord" := apply rewrite_lord_1.
Tactic Notation "rewrite_lord" "in" ident(H) := apply rewrite_lord_2 in H.

Fixpoint hlord {C : CTT} : Rel2 (hlevel C) (hlevel C) :=
  match C with
  | cttLeaf spe => fun m n => (m <= n)%hnat
  | cttNode A Op Ch => (match Op.(aHint) with
    (* shape is not neccessarily singleton *)
    | right _ => fun m n => (match m,n with
      | Some m', Some n' => forall a, hlord (m' a) (n' a)
      | Some _, None => False
      | _, _ => True
      end)
    (* shape is singleton *)
    | left _ => fun m n => (match m,n with
      | Some m', Some n' => forall a, hlord (m' a) (n' a)
      | Some m', None => forall a, hlord (m' a) hlevel_bot
      | _, _ => True
      end)
    end )
  end.
Notation "X <hl= Y" := (hlord X Y) (at level 70, no associativity) : coco_scope.
Lemma rewrite_hlord_1 {C : CTT}
  (l1 l2 : hlevel C) :
  (match C return (Rel2 (hlevel C) (hlevel C)) with
  | cttLeaf spe => fun m n => (m <= n)%hnat
  | cttNode A Op Ch => (match Op.(aHint) with
    (* shape is not neccessarily singleton *)
    | right _ => fun m n => (match m,n with
      | Some m', Some n' => forall a, hlord (m' a) (n' a)
      | Some _, None => False
      | _, _ => True
      end)
    (* shape is singleton *)
    | left _ => fun m n => (match m,n with
      | Some m', Some n' => forall a, hlord (m' a) (n' a)
      | Some m', None => forall a, hlord (m' a) hlevel_bot
      | _, _ => True
      end)
    end )
  end) l1 l2 ->
  hlord l1 l2.
Proof. depgen C. induction C; ss. Qed.
Lemma rewrite_hlord_2 {C : CTT}
  (l1 l2 : hlevel C) :
  hlord l1 l2 ->
  (match C return (Rel2 (hlevel C) (hlevel C)) with
  | cttLeaf spe => fun m n => (m <= n)%hnat
  | cttNode A Op Ch => (match Op.(aHint) with
    (* shape is not neccessarily singleton *)
    | right _ => fun m n => (match m,n with
      | Some m', Some n' => forall a, hlord (m' a) (n' a)
      | Some _, None => False
      | _, _ => True
      end)
    (* shape is singleton *)
    | left _ => fun m n => (match m,n with
      | Some m', Some n' => forall a, hlord (m' a) (n' a)
      | Some m', None => forall a, hlord (m' a) hlevel_bot
      | _, _ => True
      end)
    end )
  end) l1 l2.
Proof. depgen C. induction C; ss. Qed.
Tactic Notation "rewrite_hlord" := apply rewrite_hlord_1.
Tactic Notation "rewrite_hlord" "in" ident(H) := apply rewrite_hlord_2 in H.

Lemma lord_hlord {C : CTT} : forall (l1 l2 : level C),
  l1 <l= l2 <->
  level_to_hlevel l1 <hl= level_to_hlevel l2.
Proof.
  induction C; ss.
  split; i; unfold option_map in *; des_ifs; i; try solve [apply H; auto].
  - rewrite hlevel_bot_level_bot; apply H; auto.
  - specialize (H0 a). rewrite hlevel_bot_level_bot in H0. apply H; auto.
Qed.

Fixpoint pord {C : CTT} : Rel2 (level C) (level C) :=
  match C with
  | cttLeaf spe => fun m n => m <= n
  | cttNode A _ _ =>
    fun m n => (match m,n with
      | Some m', Some n' => forall a, pord (m' a) (n' a)
      | Some _, None => False
      | _, _ => True
    end)
  end.
Notation "X <p= Y" := (pord X Y) (at level 70, no associativity) : coco_scope.
Fixpoint hpord {C : CTT} : Rel2 (hlevel C) (hlevel C) :=
  match C with
  | cttLeaf spe => fun m n => (m <= n)%hnat
  | cttNode A _ _ =>
    fun m n => (match m,n with
      | Some m', Some n' => forall a, hpord (m' a) (n' a)
      | Some _, None => False
      | _, _ => True
    end)
  end.
Notation "X <hp= Y" := (hpord X Y) (at level 70, no associativity) : coco_scope.

Lemma pord_hpord {C : CTT} : forall (l1 l2 : level C),
  l1 <p= l2 <->
  level_to_hlevel l1 <hp= level_to_hlevel l2.
Proof.
  induction C; ss.
  split; i; unfold option_map in *; des_ifs; i.
  - eapply H. eauto.
  - eapply H. eauto.
Qed.

Lemma pord_lord {C : CTT} : forall (l1 l2 : level C),
  l1 <p= l2 -> l1 <l= l2.
Proof.
  induction C; ss.
  i. des_ifs; i; auto.
Qed.
Lemma hpord_hlord {C : CTT} : forall (l1 l2 : hlevel C),
  l1 <hp= l2 -> l1 <hl= l2.
Proof.
  induction C; ss.
  i. des_ifs; i; auto.
Qed.

Lemma pord_antisym {C : CTT} : forall (l1 l2 : level C)
  (LE1 : l1 <p= l2) (LE2 : l2 <p= l1), l1 = l2.
Proof.
  induction C; ss; i.
  - nia.
  - des_ifs; auto. f_equal. extensionality a. auto.
Qed.
Lemma hpord_antisym {C : CTT} : forall (l1 l2 : hlevel C)
  (LE1 : l1 <hp= l2) (LE2 : l2 <hp= l1), l1 = l2.
Proof.
  induction C; ss; i.
  - destruct l1, l2; ss. f_equal. nia.
  - des_ifs; auto. f_equal. extensionality a. auto.
Qed.

Lemma lord_monotone {A Op} {C : A -> CTT} :
  forall m n (LORD : forall a, m a <l= n a), @lord (cttNode A Op C) (Some m) (Some n).
Proof.
  i. unfold lord. des_ifs.
Qed.

Lemma level_bot_min {C} : forall l, @level_bot C <l= l.
Proof.
  induction C; i.
  - ss. nia.
  - ss. des_ifs.
Qed.
Lemma hlevel_bot_min {C} : forall l, @hlevel_bot C <hl= l.
Proof.
  induction C; i.
  - ss. des_ifs. nia.
  - ss. des_ifs.
Qed.
Lemma level_bot_pmin {C} : forall l, @level_bot C <p= l.
Proof.
  induction C; i.
  - ss. nia.
  - ss.
Qed.
Lemma hlevel_bot_pmin {C} : forall l, @hlevel_bot C <hp= l.
Proof.
  induction C; i.
  - ss. des_ifs. nia.
  - ss.
Qed.
Lemma hlevel_top_max {C} : forall l, l <hl= @hlevel_top C.
Proof.
  induction C; i.
  - ss.
  - ss. des_ifs.
Qed.
Lemma hlevel_top_pmax {C} : forall l, l <hp= @hlevel_top C.
Proof.
  induction C; i.
  - ss.
  - ss. des_ifs.
Qed.

Lemma hpord_hlevel_each_then_hlevel_top {C} l (HP : forall n : nat, @hlevel_each C n <hp= l) :
  l = hlevel_top.
Proof.
  depgen l. induction C; i; unfold hlevel_top; ss; des_ifs.
  - exfalso. specialize (HP (S n)). nia.
  - f_equal. extensionality a.
    unfold hlevel_top in H. eapply H. i. ss.
  - exfalso. specialize (HP 0). ss.
Qed.

#[export] Program Instance lord_Reflexive {C : CTT} :
  Reflexive (@lord C).
Next Obligation.
  depgen x. induction C; i; ss. des_ifs.
Qed.
#[export] Program Instance lord_Transitive {C : CTT} :
  Transitive (@lord C).
Next Obligation.
  depgen z y x. induction C; i; ss; des_ifs.
  - etransitivity; eauto.
  - i. eauto.
  - i. eapply H.
    + eapply H0.
    + eapply level_bot_min.
  - i. eapply H; eauto.
  - i. eapply H; eauto.
Qed.
#[export] Program Instance lord_PreOrder {C : CTT} :
  PreOrder (@lord C).
#[export] Program Instance lord_Pointed {C : CTT} :
  Pointed (@lord C) := {
    bot := level_bot;
  }.
Next Obligation.
  apply level_bot_min.
Qed.

#[export] Program Instance hlord_Reflexive {C : CTT} :
  Reflexive (@hlord C).
Next Obligation.
  depgen x. induction C; i; ss; try reflexivity. des_ifs.
Qed.
#[export] Program Instance hlord_Transitive {C : CTT} :
  Transitive (@hlord C).
Next Obligation.
  depgen z y x. induction C; i; ss; des_ifs.
  - etransitivity; eauto.
  - i. eauto.
  - i. eapply H.
    + eapply H0.
    + eapply hlevel_bot_min.
  - i. eapply H; eauto.
  - i. eapply H; eauto.
Qed.
#[export] Program Instance hlord_PreOrder {C : CTT} :
  PreOrder (@hlord C).
#[export] Program Instance hlord_Pointed {C : CTT} :
  Pointed (@hlord C) := {
    bot := hlevel_bot;
  }.
Next Obligation.
  apply hlevel_bot_min.
Qed.

#[export] Program Instance pord_Reflexive {C : CTT} :
  Reflexive (@pord C).
Next Obligation.
  depgen x. induction C; i; ss; try reflexivity. des_ifs.
Qed.
#[export] Program Instance pord_Transitive {C : CTT} :
  Transitive (@pord C).
Next Obligation.
  depgen z y x. induction C; i; ss; des_ifs.
  - etransitivity; eauto.
  - i. eauto.
Qed.
#[export] Program Instance pord_PreOrder {C : CTT} :
  PreOrder (@pord C).
#[export] Program Instance pord_Pointed {C : CTT} :
  Pointed (@pord C) := {
    bot := level_bot;
  }.
Next Obligation.
  apply level_bot_pmin.
Qed.
#[export] Program Instance pord_Poset {C : CTT} :
  Poset (@pord C).
Next Obligation.
  apply pord_antisym; auto.
Qed.

#[export] Program Instance hpord_Reflexive {C : CTT} :
  Reflexive (@hpord C).
Next Obligation.
  depgen x. induction C; i; ss; try reflexivity. des_ifs.
Qed.
#[export] Program Instance hpord_Transitive {C : CTT} :
  Transitive (@hpord C).
Next Obligation.
  depgen z y x. induction C; i; ss; des_ifs.
  - etransitivity; eauto.
  - i. eauto.
Qed.
#[export] Program Instance hpord_PreOrder {C : CTT} :
  PreOrder (@hpord C).
#[export] Program Instance hpord_Pointed {C : CTT} :
  Pointed (@hpord C) := {
    bot := hlevel_bot;
  }.
Next Obligation.
  apply hlevel_bot_pmin.
Qed.
#[export] Program Instance hpord_Poset {C : CTT} :
  Poset (@hpord C).
Next Obligation.
  apply hpord_antisym; auto.
Qed.

Lemma pord_minimization {C : CTT} (DFRR : DependentFunctionalRelReification) (EXMID : excluded_middle) : forall (l : level C),
  exists l', l <l= l' /\ forall l'', l <l= l'' -> l' <p= l''.
Proof.
  induction C; ss; i.
  - exists l. split; try reflexivity. auto.
  - assert (
      forall (a : A) (l : level (Ch a)),
      exists ! l' : level (Ch a), l <l= l' /\ (forall l'' : level (Ch a), l <l= l'' -> l' <p= l'')
    ) as H'.
    { i. specialize (H a l0). des. exists l'. split; auto. i. des. apply pord_antisym; auto. }
    pose proof (DFRR { a : A & level (Ch a) } (fun aPr => level (Ch (projT1 aPr)))) as H1.
    unfold DependentFunctionalRelReification_on in H1.
    specialize (H1 (fun aPr lvl =>
      projT2 aPr <l= lvl /\ (forall l'', projT2 aPr <l= l'' -> lvl <p= l''))
    ).
    simpl in H1.
    hexploit H1.
    { i. destruct x. apply H'. }
    i. clear H1. des.
    clear H H'.
    des_ifs.
    + destruct (EXMID (forall a : A, l0 a <l= level_bot)) as [EM|EM].
      * exists None. auto.
      * exists (Some (fun a => f (existT _ a (l0 a)))).
        split.
        --i. specialize (H0 (existT _ a (l0 a))). ss. des. auto.
        --i. des_ifs.
          i. specialize (H a). specialize (H0 (existT _ a (l0 a))). ss. des. eauto.
    + exists None. auto.
    + exists (Some (fun a => f (existT _ a (l0 a)))).
      split.
      * i. specialize (H0 (existT _ a (l0 a))). ss. des. auto.
      * i. des_ifs.
        i. specialize (H a). specialize (H0 (existT _ a (l0 a))). ss. des. eauto.
    + exists None. auto.
Qed.
Lemma hpord_minimization {C : CTT} (DFRR : DependentFunctionalRelReification) (EXMID : excluded_middle) : forall (l : hlevel C),
  exists l', l <hl= l' /\ forall l'', l <hl= l'' -> l' <hp= l''.
Proof.
  induction C; ss; i.
  - exists l. split; try reflexivity. auto.
  - assert (
      forall (a : A) (l : hlevel (Ch a)),
      exists ! l' : hlevel (Ch a), l <hl= l' /\ (forall l'' : hlevel (Ch a), l <hl= l'' -> l' <hp= l'')
    ) as H'.
    { i. specialize (H a l0). des. exists l'. split; auto. i. des. apply hpord_antisym; auto. }
    pose proof (DFRR { a : A & hlevel (Ch a) } (fun aPr => hlevel (Ch (projT1 aPr)))) as H1.
    unfold DependentFunctionalRelReification_on in H1.
    specialize (H1 (fun aPr hlvl =>
      projT2 aPr <hl= hlvl /\ (forall l'', projT2 aPr <hl= l'' -> hlvl <hp= l''))
    ).
    simpl in H1.
    hexploit H1.
    { i. destruct x. apply H'. }
    i. clear H1. des.
    clear H H'.
    des_ifs.
    + destruct (EXMID (forall a : A, h a <hl= hlevel_bot)) as [EM|EM].
      * exists None. auto.
      * exists (Some (fun a => f (existT _ a (h a)))).
        split.
        --i. specialize (H0 (existT _ a (h a))). ss. des. auto.
        --i. des_ifs.
          i. specialize (H a). specialize (H0 (existT _ a (h a))). ss. des. eauto.
    + exists None. auto.
    + exists (Some (fun a => f (existT _ a (h a)))).
      split.
      * i. specialize (H0 (existT _ a (h a))). ss. des. auto.
      * i. des_ifs.
        i. specialize (H a). specialize (H0 (existT _ a (h a))). ss. des. eauto.
    + exists None. auto.
Qed.

Lemma pord_maximization {C : CTT} (DFRR : DependentFunctionalRelReification) (EXMID : excluded_middle) : forall (l : level C),
  exists l', l' <l= l /\ forall l'', l'' <l= l -> l'' <p= l'.
Proof.
  induction C; ss; i.
  - exists l. split; try reflexivity. auto.
  - assert (
      forall (a : A) (l : level (Ch a)),
      exists ! l' : level (Ch a), l' <l= l /\ (forall l'' : level (Ch a), l'' <l= l -> l'' <p= l')
    ) as H'.
    { i. specialize (H a l0). des. exists l'. split; auto. i. des. apply pord_antisym; auto. }
    pose proof (DFRR { a : A & level (Ch a) } (fun aPr => level (Ch (projT1 aPr)))) as H1.
    unfold DependentFunctionalRelReification_on in H1.
    specialize (H1 (fun aPr lvl =>
      lvl <l= projT2 aPr /\ (forall l'', l'' <l= projT2 aPr -> l'' <p= lvl))
    ).
    simpl in H1.
    hexploit H1.
    { i. destruct x. apply H'. }
    i. clear H1. des.
    clear H H'.
    des_ifs.
    + exists (Some (fun a => f (existT _ a (l0 a)))).
      split.
      * i. specialize (H0 (existT _ a (l0 a))). ss. des. auto.
      * i. des_ifs.
        i. specialize (H a). specialize (H0 (existT _ a (l0 a))). ss. des. eauto.
    + exists (Some (fun a => f (existT (fun x => level (Ch x)) a level_bot))).
      split.
      * i. specialize (H0 (existT (fun x => level (Ch x)) a level_bot)). ss. des. auto.
      * i. des_ifs.
        i. specialize (H a). specialize (H0 (existT (fun x => level (Ch x)) a level_bot)). ss. des. eauto.
    + exists (Some (fun a => f (existT _ a (l0 a)))).
      split.
      * i. specialize (H0 (existT _ a (l0 a))). ss. des. auto.
      * i. des_ifs.
        i. specialize (H a). specialize (H0 (existT _ a (l0 a))). ss. des. eauto.
    + exists None. auto.
Qed.
Lemma hpord_maximization {C : CTT} (DFRR : DependentFunctionalRelReification) (EXMID : excluded_middle) : forall (l : hlevel C),
  exists l', l' <hl= l /\ forall l'', l'' <hl= l -> l'' <hp= l'.
Proof.
  induction C; ss; i.
  - exists l. split; try reflexivity. auto.
  - assert (
      forall (a : A) (l : hlevel (Ch a)),
      exists ! l' : hlevel (Ch a), l' <hl= l /\ (forall l'' : hlevel (Ch a), l'' <hl= l -> l'' <hp= l')
    ) as H'.
    { i. specialize (H a l0). des. exists l'. split; auto. i. des. apply hpord_antisym; auto. }
    pose proof (DFRR { a : A & hlevel (Ch a) } (fun aPr => hlevel (Ch (projT1 aPr)))) as H1.
    unfold DependentFunctionalRelReification_on in H1.
    specialize (H1 (fun aPr hlvl =>
      hlvl <hl= projT2 aPr /\ (forall l'', l'' <hl= projT2 aPr -> l'' <hp= hlvl))
    ).
    simpl in H1.
    hexploit H1.
    { i. destruct x. apply H'. }
    i. clear H1. des.
    clear H H'.
    des_ifs.
    + exists (Some (fun a => f (existT _ a (h a)))).
      split.
      * i. specialize (H0 (existT _ a (h a))). ss. des. auto.
      * i. des_ifs.
        i. specialize (H a). specialize (H0 (existT _ a (h a))). ss. des. eauto.
    + exists (Some (fun a => f (existT (fun x => hlevel (Ch x)) a hlevel_bot))).
      split.
      * i. specialize (H0 (existT (fun x => hlevel (Ch x)) a hlevel_bot)). ss. des. auto.
      * i. des_ifs.
        i. specialize (H a). specialize (H0 (existT (fun x => hlevel (Ch x)) a hlevel_bot)). ss. des. eauto.
    + exists (Some (fun a => f (existT _ a (h a)))).
      split.
      * i. specialize (H0 (existT _ a (h a))). ss. des. auto.
      * i. des_ifs.
        i. specialize (H a). specialize (H0 (existT _ a (h a))). ss. des. eauto.
    + exists None. auto.
Qed.

Lemma each_lord_mon {C : CTT} n1 n2 (LE : n1 <= n2) :
  @level_each C n1 <l= level_each n2.
Proof.
  induction C; ss. des_ifs.
Qed.

Lemma hord_infinity {C} (l : hlevel C) :
  (forall n:nat, level_to_hlevel (level_each n) <hl= l) ->
  forall m, m <hl= l.
Proof.
  depgen l. induction C; i; ss; des_ifs; i.
  - specialize (H (S n)). nia.
  - hexploit (H a (h0 a)); i; eauto.
  - hexploit (H a hlevel_bot); i; eauto.
  - hexploit (H a (h0 a)); i; eauto.
  - exact (H0 0).
Qed.

Fixpoint is_effective {C : CTT} : level C -> Prop :=
  match C with
  | cttLeaf spe => fun m => 0 < m
  | cttNode A Op Ch => (match Op.(aHint) with
    (* shape is not neccessarily singleton *)
    | right _ => fun m => (exists m', m = Some m')
    (* shape is singleton *)
    | left _ => fun m => (exists m' a, m = Some m' /\ is_effective (m' a))
    end )
  end.
(* v For convenience *)
Lemma rewrite_is_effective_1 {C : CTT}
  (l : level C) :
  (match C return level C -> Prop with
  | cttLeaf spe => fun m => 0 < m
  | cttNode A Op Ch => (match Op.(aHint) with
    | right _ => fun m => (exists m', m = Some m')
    | left _ => fun m => (exists m' a, m = Some m' /\ is_effective (m' a))
    end )
  end) l ->
  is_effective l.
Proof. depgen C. induction C; ss. Qed.
Lemma rewrite_is_effective_2 {C : CTT}
  (l : level C) :
  is_effective l ->
  (match C return level C -> Prop with
  | cttLeaf spe => fun m => 0 < m
  | cttNode A Op Ch => (match Op.(aHint) with
    | right _ => fun m => (exists m', m = Some m')
    | left _ => fun m => (exists m' a, m = Some m' /\ is_effective (m' a))
    end )
  end) l.
Proof. depgen C. induction C; ss. Qed.
Tactic Notation "rewrite_is_effective" := apply rewrite_is_effective_1.
Tactic Notation "rewrite_is_effective" "in" ident(H) := apply rewrite_is_effective_2 in H.
Lemma is_effective_not_lord_bot {C : CTT} :
  forall (l : level C) (EFF : is_effective l), ~ l <l= level_bot.
Proof.
  induction C; ii; ss; try nia.
  des_ifs; des; ss.
  inv EFF. specialize (H0 a). apply H in H0; auto.
Qed.
Lemma not_lord_bot_is_effective {C : CTT} (EXMID : excluded_middle) :
  forall (l : level C) (LORD : ~ l <l= level_bot), is_effective l.
Proof.
  induction C; ii; ss; try nia.
  des_ifs; des; exists l0; ss.
  destruct (EXMID (exists a : A, is_effective (l0 a))).
  - des. eauto.
  - exfalso. apply LORD. i. destruct (EXMID (l0 a <l= level_bot)); auto.
    exfalso. eauto.
Qed.

(* equivalences eq_upto (and auxiliary heq_upto) *)

Fixpoint eq_upto {C : CTT} : (level C) -> <[ C ]> -> <[ C ]> -> Prop :=
  match C with
  | cttLeaf spe => fun l c1 c2 => eq_upto_coin l c1 c2
  | cttNode A Op _ =>
    fun l => ( match l with
    | None => fun _ _ => True
    | Some l' => Op.(aSPF).(Fn).(rel) (fun (a:A) => eq_upto (l' a))
    end
    )
  end.
(* v For convenience *)
Lemma rewrite_eq_upto_1 {C : CTT}
  (l : level C) (c1 c2 : <[ C ]>) :
  (match C return (level C) -> <[ C ]> -> <[ C ]> -> Prop with
  | cttLeaf spe => fun l c1 c2 => eq_upto_coin l c1 c2
  | cttNode A Op _ =>
    fun l => ( match l with
    | None => fun _ _ => True
    | Some l' => Op.(aSPF).(Fn).(rel) (fun (a:A) => eq_upto (l' a))
    end
    )
  end) l c1 c2 ->
  eq_upto l c1 c2.
Proof. depgen C. induction C; ss. Qed.
Lemma rewrite_eq_upto_2 {C : CTT}
  (l : level C) (c1 c2 : <[ C ]>) :
  eq_upto l c1 c2 ->
  (match C return (level C) -> <[ C ]> -> <[ C ]> -> Prop with
  | cttLeaf spe => fun l c1 c2 => eq_upto_coin l c1 c2
  | cttNode A Op _ =>
    fun l => ( match l with
    | None => fun _ _ => True
    | Some l' => Op.(aSPF).(Fn).(rel) (fun (a:A) => eq_upto (l' a))
    end
    )
  end) l c1 c2.
Proof. depgen C. induction C; ss. Qed.
Tactic Notation "rewrite_eq_upto" := apply rewrite_eq_upto_1.
Tactic Notation "rewrite_eq_upto" "in" ident(H) := apply rewrite_eq_upto_2 in H.
Fixpoint heq_upto {C : CTT} : (hlevel C) -> <[ C ]> -> <[ C ]> -> Prop :=
  match C with
  | cttLeaf spe => fun l c1 c2 => eq_upto_coin_hnat l c1 c2
  | cttNode A Op _ =>
    fun l => ( match l with
    | None => fun _ _ => True
    | Some l' => Op.(aSPF).(Fn).(rel) (fun (a:A) => heq_upto (l' a))
    end
    )
  end.

#[export] Program Instance eq_upto_Equivalence {C : CTT} (l : level C) :
  Equivalence (eq_upto l).
Next Obligation.
  depgen l. induction C; ii; ss.
  - reflexivity.
  - des_ifs. eapply REL_REFLXIVE. i. eapply H.
Qed.
Next Obligation.
  depgen l. induction C; ii; ss.
  - symmetry. ss.
  - des_ifs. eapply REL_SYMMETRIC; i; eauto. specialize (H i (l0 i)). eauto.
Qed.
Next Obligation.
  depgen l. induction C; ii; ss.
  - etransitivity; eauto.
  - des_ifs. eapply REL_TRANSITIVE; i; eauto. specialize (H i (l0 i)). eauto.
Qed.

#[export] Program Instance heq_upto_Equivalence {C : CTT} (l : hlevel C) :
  Equivalence (heq_upto l).
Next Obligation.
  depgen l. induction C; ii; ss.
  - reflexivity.
  - des_ifs. eapply REL_REFLXIVE. i. eapply H.
Qed.
Next Obligation.
  depgen l. induction C; ii; ss.
  - symmetry. ss.
  - des_ifs. eapply REL_SYMMETRIC; i; eauto. specialize (H i (h i)). eauto.
Qed.
Next Obligation.
  depgen l. induction C; ii; ss.
  - etransitivity; eauto.
  - des_ifs. eapply REL_TRANSITIVE; i; eauto. specialize (H i (h i)). eauto.
Qed.

Lemma eq_upto_level_bot {C} (c1 c2 : <[ C ]>) : eq_upto level_bot c1 c2.
Proof.
  depgen c2 c1. induction C; i; ss.
Qed.
Lemma heq_upto_hlevel_bot {C} (c1 c2 : <[ C ]>) : heq_upto hlevel_bot c1 c2.
Proof.
  depgen c2 c1. induction C; i; ss.
Qed.

Lemma eq_upto_mon {C: CTT} (l1 l2 : level C) (LE : l1 <l= l2) c1 c2
    (EQ : eq_upto l2 c1 c2) :
  eq_upto l1 c1 c2.
Proof.
  depgen c2 c1 l2 l1. induction C; i; ss.
  - eapply eq_upto_coin_monotone_n; cycle 1; eauto.
  - des_ifs.
    + apply REL_EQUIV. apply REL_EQUIV in EQ.
      ss. depdes EQ. rewrite <-x, <-x0. econs. i. eauto.
    + apply REL_EQUIV. apply REL_EQUIV in EQ.
      ss. depdes EQ. rewrite <-x, <-x0. econs. i. eauto.
    + depdes s. unfold single_elem in *.
      apply REL_EQUIV. ss.
      destruct (NT Tr c1), (NT Tr c2). fold (@cttType) in *.
      assert (x = x0). {
        rewrite <-SINGLE. symmetry. eapply SINGLE. } subst.
      econs. i. eapply H; eauto. eapply eq_upto_level_bot.
Qed.
Lemma heq_upto_mon {C: CTT} (l1 l2 : hlevel C) (LE : l1 <hl= l2) c1 c2
    (EQ : heq_upto l2 c1 c2) :
  heq_upto l1 c1 c2.
Proof.
  depgen c2 c1 l2 l1. induction C; i; ss.
  - eapply eq_upto_coin_hnat_monotone_n; cycle 1; eauto.
  - des_ifs.
    + apply REL_EQUIV. apply REL_EQUIV in EQ.
      ss. depdes EQ. rewrite <-x, <-x0. econs. i. eauto.
    + apply REL_EQUIV. apply REL_EQUIV in EQ.
      ss. depdes EQ. rewrite <-x, <-x0. econs. i. eauto.
    + depdes s. unfold single_elem in *.
      apply REL_EQUIV. ss.
      destruct (NT Tr c1), (NT Tr c2). fold (@cttType) in *.
      assert (x = x0). {
        rewrite <-SINGLE. symmetry. eapply SINGLE. } subst.
      econs. i. eapply H; eauto. eapply heq_upto_hlevel_bot.
Qed.

Lemma eq_upto_heq_upto {C} (l : level C) c1 c2 :
  eq_upto l c1 c2 <-> heq_upto (level_to_hlevel l) c1 c2.
Proof.
  depgen C. induction C; i; ss.
  split; des_ifs; i.
  - inv Heq. eapply rel_monotone_nv; eauto. i. apply (H i (l0 i) x y). auto.
  - inv Heq. eapply rel_monotone_nv; eauto. i. apply (H i (l0 i) x y). auto.
Qed.

Lemma full_eq_upto {C} c1 c2
    (FULL : forall (l : level C), eq_upto l c1 c2) :
  c1 = c2.
Proof.
  depgen c2 c1. induction C; i; ss.
  - eapply fulleq_eq_nat; eauto.
  - unfold cttType in c1, c2. fold @cttType in *.
    apply (@eq_ar _ _ _ Op.(aSPF)). unfold Aeq.
    unshelve eapply rel_monotone_nv; fold @cttType.
    + exact (fun _ x y => forall l, eq_upto l x y).
    + i. eauto.
    + ss. unshelve eapply rel_union_nv; simpl.
      * exact (forall a:A, level (Ch a)).
      * exact (fun l i => eq_upto (l i)).
      * econs. i. exact level_bot.
      * i. ss.
        epose proof (
          H0 (fun a => match all_eq_dec a j with
          | left e => eq_rect_r (fun a0 : A => level (Ch a0)) l e
          | right _ => level_bot end)
        ) as H1.
        ss. des_ifs. replace e with (eq_refl j) in H1 by eapply UIP. ss.
      * i. ss. specialize (FULL (Some n)). ss.
Qed.
Lemma full_eq_upto_unif {C} (c1 c2 : <[ C ]>)
    (FULL : forall (n : nat), eq_upto (level_each n) c1 c2) :
  c1 = c2.
Proof.
  depgen c2 c1. induction C; i; ss.
  - eapply fulleq_eq_nat; eauto.
  - unfold cttType in c1, c2. fold @cttType in *.
    apply (@eq_ar _ _ _ Op.(aSPF)). unfold Aeq.
    unshelve eapply rel_monotone_nv; fold @cttType.
    + exact (fun _ x y => forall n, eq_upto (level_each n) x y).
    + i. eauto.
    + ss. unshelve eapply rel_union_nv; simpl.
      * exact nat.
      * exact (fun n i => eq_upto (level_each n)).
      * econs. exact 0.
      * ss.
      * ss.
Qed.

(* DependentFunctionalRelReification : AC_dep! *)
Lemma level_join_prop {C} (DFRR : DependentFunctionalRelReification) (EXMID : excluded_middle) (Pr : hlevel C -> Prop) :
  exists level_join : hlevel C,
  (forall n (Pr_n : Pr n), n <hp= level_join) /\
  (forall n (PORD : forall n' (Pr_n' : Pr n'), n' <hp= n), level_join <hp= n) /\
  (forall (c c' : <[ C ]>), (forall n' (Pr_n' : Pr n'), heq_upto n' c c') <-> (heq_upto level_join c c')).
Proof.
  depgen C. induction C; i; ss.
  - destruct (hlub_ex EXMID Pr) as [lb [H H0] ].
    exists lb. splits; auto. split; i.
    + destruct lb.
      * destruct n; [ss|].
        enough (Pr (S n)); auto.
        apply (nats_NNPP EXMID). ii.
        hexploit (H0 n).
        --i. specialize (H _ P_m). destruct m; ss.
          enough (n0 <> S n). { nia. } ii. subst. ss.
        --i. ss. nia.
      * apply fulleq_eq_nat. i. destruct n; [ss|]. clear H.
        enough (exists n', Pr n' /\ (S n <= n')%hnat). {
          des. apply (eq_upto_coin_hnat_monotone_n _ _ H2). auto. }
        apply (nats_NNPP EXMID). ii.
        specialize (H0 n). hexploit H0.
        { i. apply (nats_NNPP EXMID). ii. apply H. exists m. split; auto. destruct m; ss. nia. }
        i. ss.
    + specialize (H _ Pr_n'). eapply eq_upto_coin_hnat_monotone_n; eauto.
  - destruct (EXMID (exists x, Pr (Some x))).
    2 : { exists None. splits; auto; i.
      { des_ifs. apply H0. eauto. }
      { split; ss. i. des_ifs. exfalso. apply H0. eauto. }
    }
    enough (exists f : (forall a : A, hlevel (Ch a)),
      (forall n : option (forall a : A, hlevel (Ch a)), Pr n -> match n with
        | Some m' => forall a : A, m' a <hp= f a
        | None => True
        end) /\
      (forall n : option (forall a : A, hlevel (Ch a)),
        (forall n' : option (forall a : A, hlevel (Ch a)),
        Pr n' -> match n' with
        | Some m' => match n with
        | Some n'0 => forall a : A, m' a <hp= n'0 a
        | None => False
        end
        | None => True
        end) -> match n with
        | Some n' => forall a : A, f a <hp= n' a
        | None => False
        end) /\
      (forall c c' : <[ cttNode A Op Ch ]>,
        (forall n' : option (forall a : A, hlevel (Ch a)),
        Pr n' -> match n' with
        | Some l' => Op.(aSPF).(Fn).(rel) (fun a : A => heq_upto (l' a))
        | None => fun _ _ : <[ cttNode A Op Ch ]> => True
        end c c') <->
        Op.(aSPF).(Fn).(rel) (fun a : A => heq_upto (f a)) c c')
    ). {
      des. exists (Some f). auto. }
    pose proof (DFRR { a : A & hlevel (Ch a) -> Prop } (fun aPr => hlevel (Ch (projT1 aPr)))) as H1.
    unfold DependentFunctionalRelReification_on in H1.
    specialize (H1 (fun aPr hlvl =>
      (forall n : hlevel (Ch (projT1 aPr)), (projT2 aPr) n -> n <hp= hlvl) /\
      (forall n : hlevel (Ch (projT1 aPr)), (forall n' : hlevel (Ch (projT1 aPr)), (projT2 aPr) n' -> n' <hp= n) -> hlvl <hp= n) /\
      (forall c c' : <[ Ch (projT1 aPr) ]>, (forall n' : hlevel (Ch (projT1 aPr)), (projT2 aPr) n' -> heq_upto n' c c') <-> heq_upto hlvl c c'))
    ).
    ss. destruct H1 as [f H1].
    + i. destruct x as [a Pr']. specialize (H a Pr'). ss.
      destruct H as [hlvl [HL0 [HL1 HL2] ] ]. exists hlvl.
      unfold unique. splits; auto.
      i. des. apply hpord_antisym; auto.
    + des.
      exists (fun a => f (existT _ a (fun hlvl => exists f', Pr (Some f') /\ f' a = hlvl))).
      repeat split; i.
      * des_ifs. i.
        specialize (H1 (existT _ a (fun hlvl => exists f', Pr (Some f') /\ f' a = hlvl))). ss. des. specialize (H1 (h a)). eauto.
      * des_ifs.
        --i. destruct (H1 (existT _ a (fun hlvl => exists f', Pr (Some f') /\ f' a = hlvl))) as [H3' H3].
          ss. specialize (H3' (h a)). apply H3.
          i. des. subst. specialize (H2 (Some f')). eauto.
        --specialize (H2 (Some x) H0). ss.
      * pose proof (H2 (Some x) H0) as H3. ss. rj2 H3. rj2.
        depdes H3. rewrite <- x1, <- x. econs. i.
        specialize (H1 (existT _ i (fun hlvl => exists f', Pr (Some f') /\ f' i = hlvl))). ss. des.
        specialize (H5 (f1 i p) (f2 i p)). apply -> H5. clear H5.
        i. des. subst. specialize (H2 _ H5). ss. rj2 H2. rewrite <- x1, <- x in H2. depdes H2. ss.
      * des_ifs. rj2 H2. rj2.
        depdes H2. rewrite <- x1, <- x. econs. i. specialize (H2 i p).
        specialize (H1 (existT _ i (fun hlvl => exists f', Pr (Some f') /\ f' i = hlvl))). ss. des.
        specialize (H5 (f1 i p) (f2 i p)). apply <- H5; eauto.
Qed.

Lemma level_join_unique {C} (DFRR : DependentFunctionalRelReification) (EXMID : excluded_middle) (Pr : hlevel C -> Prop) :
  exists ! level_join : hlevel C,
  (forall n (Pr_n : Pr n), n <hp= level_join) /\
  (forall n (PORD : forall n' (Pr_n' : Pr n'), n' <hp= n), level_join <hp= n).
Proof.
  destruct (level_join_prop DFRR EXMID Pr) as [level_join [H1 [H2 H3] ] ].
  exists level_join. unfold unique.
  splits; auto. intros l [H4 H5].
  apply hpord_antisym; auto.
Qed.

Arguments lord : simpl never.
Arguments eq_upto : simpl never.
Arguments is_effective : simpl never.

(* level_A and level_fun *)

Fixpoint level_A (C : CTT) : Type :=
  match C with
  | cttLeaf _ => unit
  | cttNode B _ Ch => sigT (fun a => level_A (Ch a))
  end.

Fixpoint level_fun {C} : (level C) -> (level_A C) -> nat :=
  match C with
  | cttLeaf _ => fun l _ => l
  | cttNode B _ Ch => fun l => (match l with
    | Some l' => fun aa => @level_fun (Ch (projT1 aa)) (l' (projT1 aa)) (projT2 aa)
    | None => fun _ => 0
    end)
  end.
(* v For engineering. If not used, delete in final version *)
(* Fixpoint level_fun_ac {C} : (level C) -> (level_A C) -> bool :=
  match C with
  | cttLeaf _ => fun _ _ => true
  | cttNode B _ Ch => fun l => (match l with
    | Some l' => fun aa => @level_fun_ac (Ch (projT1 aa)) (l' (projT1 aa)) (projT2 aa)
    | None => fun _ => false
    end)
  end. *)

Lemma level_fun_each {C} n (a : level_A C) :
  level_fun (level_each n) a = n.
Proof.
  depgen a n. induction C; ss.
Qed.

Lemma level_fun_lord_each {C} (l : level C) n (LE : l <l= level_each n) a :
  level_fun l a <= n.
Proof.
  depgen a l. induction C; i; ss. des_ifs; [|nia]. destruct a. ss.
  unfold lord in LE. des_ifs.
  - specialize (LE x). fold @lord in LE.
    apply (H x (l0 x) LE l).
  - specialize (LE x). fold @lord in LE.
    apply (H x (l0 x) LE l).
Qed.

Lemma lord_each_level_fun {C} (l : level C) n
  (LE : forall a, level_fun l a <= n) :
  l <l= level_each n.
Proof.
  depgen l. induction C; i; ss.
  - eapply LE. exact tt.
  - destruct l; unfold lord; des_ifs; fold @lord; i.
    + eapply H. i. specialize (LE (existT _ a a0)). ss.
    + eapply H. i. specialize (LE (existT _ a a0)). ss.
Qed.

Lemma each_lord_mon_inv {C : CTT} (a : level_A C) n1 n2
  (LE : @level_each C n1 <l= level_each n2) :
  n1 <= n2.
Proof.
  eapply level_fun_lord_each in LE. rewrite level_fun_each in LE. auto.
  Unshelve. auto.
Qed.

Program Fixpoint fun_to_level {C} : (level_A C -> nat) -> level C :=
  match C with
  | cttLeaf _ => fun n => n tt
  | cttNode B _ Ch => fun n => Some (fun a => fun_to_level (fun aa => n (existT _ a aa)))
  end.

Lemma level_each_fun_to_level {C} (l : nat) :
  @level_each C l = fun_to_level (fun _ => l).
Proof.
  induction C; i; ss. f_equal. extensionality a. eauto.
Qed.

Lemma fun_to_level_level_fun {C} (n : level C) :
  n <l= fun_to_level (level_fun n).
Proof.
  depgen n. induction C; i.
  - reflexivity.
  - ss. unfold lord; des_ifs; fold @lord; i; ss.
Qed.

Lemma fun_to_level_mon {C} (l1 l2 : level_A C -> nat)
    (LE : forall a, l1 a <= l2 a) :
  fun_to_level l1 <l= fun_to_level l2.
Proof.
  depgen l2 l1.
  induction C; i; ss; unfold lord; des_ifs; fold @lord level_A; i; ss; eauto.
Qed.

Lemma positive_level_fun_effective {C} (l : level C) (a : level_A C) :
  forall (POS : 0 < level_fun l a), is_effective l.
Proof.
  depgen C. induction C; i; ss; des_ifs.
  - destruct a; ss. unfold is_effective. des_ifs.
    + exists l0. exists x. split; ss.
      eapply H; eauto.
    + exists l0. ss.
  - nia.
Qed.

Definition level_wflt {C} (n m : level C) : Prop :=
  forall a, (level_fun n a) < (level_fun m a).

Lemma level_wflt_wf {C} (INH : inhabited (level_A C)) :
  well_founded (@level_wflt C).
Proof.
  enough (forall m n (EX: exists a : level_A C, level_fun n a <= m), Acc level_wflt n) as G. {
    intro n. depdes INH. eapply G. exists X. reflexivity. }
  apply (strong_ind (fun m => forall n (EX: exists a, level_fun n a <= m), Acc level_wflt n)).
  i. des. econs. i. destruct m.
  - exfalso. specialize (H0 a). nia.
  - eapply (H m).
    + nia.
    + exists a. specialize (H0 a). nia.
Qed.

(* builder and destructor *)

Definition cprod_default_builder {C1 C2 : CTT} :
  (<[ C1 ]> * <[ C2 ]>) -> <[ C1 [*] C2 ]> :=
  id.
Definition cprod_default_destructor {C1 C2 : CTT} :
  <[ C1 [*] C2 ]> -> (<[ C1 ]> * <[ C2 ]>) :=
  id.
Definition csum_default_builder {C1 C2 : CTT} :
  (<[ C1 ]> + <[ C2 ]>) -> <[ C1 [+] C2 ]> :=
  id.
Definition csum_default_destructor {C1 C2 : CTT} : (* in fact identical to ccopair *)
  <[ C1 [+] C2 ]> -> (<[ C1 ]> + <[ C2 ]>) :=
  id.
Definition cexpn_default_builder {E : Type} {C : CTT} :
  (E -> <[ C ]>) -> <[ E [->] C ]> :=
  id.
Definition cexpn_default_destructor {E : Type} {C : CTT} :
  <[ E [->] C ]> -> (E -> <[ C ]>) :=
  id.
Definition cnondepexpn_default_builder {E : Type} {C : CTT} :
  (E -> <[ C ]>) -> <[ E [|->] C ]> :=
  id.
Definition cnondepexpn_default_destructor {E : Type} {C : CTT} :
  <[ E [|->] C ]> -> (E -> <[ C ]>) :=
  id.
Definition cdepexpn_default_builder {E : Type} {C : E -> CTT} :
  (forall a:E, <[ C a ]>) -> <[ E [|->>] C ]> :=
  id.
Definition cdepexpn_default_destructor {E : Type} {C : E -> CTT} :
  <[ E [|->>] C ]> -> (forall a:E, <[ C a ]>) :=
  id.

(* fold and unfold for ctt *)

Definition ctt_fold_E : { x : forall spe i, cFun (SelfCTT spe i) (IdentCTT spe i) | x = @coin_fold }.
Proof. eexists. reflexivity. Qed.
Definition ctt_fold {spe i} : cFun (SelfCTT spe i) (IdentCTT spe i) :=
  proj1_sig ctt_fold_E spe i.
Definition ctt_unfold_E : { x : forall spe i, cFun (IdentCTT spe i) (SelfCTT spe i) | x = @coin_unfold }.
Proof. eexists. reflexivity. Qed.
Definition ctt_unfold {spe i} : cFun (IdentCTT spe i) (SelfCTT spe i) :=
  proj1_sig ctt_unfold_E spe i.
Lemma rewrite_ctt_fold : @coin_fold = @ctt_fold.
Proof. unfold ctt_fold. destruct ctt_fold_E; ss. Qed.
Lemma rewrite_ctt_unfold : @coin_unfold = @ctt_unfold.
Proof. unfold ctt_unfold. destruct ctt_unfold_E; ss. Qed.
Tactic Notation "rewrite_ctt_unfold" := rewrite rewrite_ctt_unfold.
Tactic Notation "rewrite_ctt_unfold" "in" ident(H) := rewrite rewrite_ctt_unfold in H.

Global Opaque ctt_fold.
Global Opaque ctt_unfold.

Lemma rewrite_eq_upto_coin_1 {spe}
  (l : level (cttLeaf spe)) (c1 c2 : <[ cttLeaf spe ]>) :
  (match l with
  | 0 => True
  | S l' => (speSPF (projT1 spe) (projT2 spe)).(Fn).(rel) (fun j => @eq_upto_coin _ j l') (ctt_unfold c1) (ctt_unfold c2)
  end) ->
  eq_upto l c1 c2.
Proof. destruct l; ss. rewrite <- rewrite_ctt_unfold. ss. Qed.
Lemma rewrite_eq_upto_coin_2 {spe}
  (l : level (cttLeaf spe)) (c1 c2 : <[ cttLeaf spe ]>) :
  eq_upto l c1 c2 ->
  (match l with
  | 0 => True
  | S l' => (speSPF (projT1 spe) (projT2 spe)).(Fn).(rel) (fun j => @eq_upto_coin _ j l') (ctt_unfold c1) (ctt_unfold c2)
  end).
Proof. destruct l; ss. rewrite <- rewrite_ctt_unfold. ss. Qed.
Tactic Notation "rewrite_eq_upto_coin" := apply rewrite_eq_upto_coin_1.
Tactic Notation "rewrite_eq_upto_coin" "in" ident(H) := apply rewrite_eq_upto_coin_2 in H.
Ltac resolve_eq_upto_coin :=
  rewrite_eq_upto_coin; ss;
  (match goal with
  | |- match ?n with | _ => _ end =>
    destruct n; [ss|]
  end);
  rewrite <- rewrite_ctt_unfold.

Theorem ctt_fold_ctt_unfold {spe i} :
  forall x, @ctt_fold spe i (ctt_unfold x) = x.
Proof.
  i. rewrite <- rewrite_ctt_fold, <- rewrite_ctt_unfold. rewrite coin_fold_unfold. ss.
Qed.
Theorem ctt_unfold_ctt_fold {spe i} :
  forall x, @ctt_unfold spe i (ctt_fold x) = x.
Proof.
  i. rewrite <- rewrite_ctt_fold, <- rewrite_ctt_unfold. rewrite coin_unfold_fold. ss.
Qed.

Definition ctt_foldU {speu} : cFun (SelfCTTU speu) (IdentCTTU speu) := @ctt_fold speu tt.
Definition ctt_unfoldU {speu} : cFun (IdentCTTU speu) (SelfCTTU speu) := @ctt_unfold speu tt.

Theorem ctt_foldU_ctt_unfoldU {speu} :
  forall x, @ctt_foldU speu (ctt_unfoldU x) = x.
Proof.
  apply ctt_fold_ctt_unfold.
Qed.
Theorem ctt_unfoldU_ctt_foldU {speu} :
  forall x, @ctt_unfoldU speu (ctt_foldU x) = x.
Proof.
  i. unfold ctt_unfoldU, ctt_foldU. rewrite ctt_unfold_ctt_fold. ss.
Qed.
