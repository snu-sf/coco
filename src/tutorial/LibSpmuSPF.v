Require Import spbase icombinator applyn.
From Coq Require Import Program.Tactics Lia.
From Paco Require Import paco.
Require Import sflib.
(* Axioms *)
Require Import FunctionalExtensionality.

Inductive spmu A B C :=
  | Get (f : A -> spmu A B C)
  | Put (b : B) (c : C)
.
Arguments Get {A B C}.
Arguments Put {A B C}.

Inductive spshape A B :=
  | spGet (f : A -> spshape A B)
  | spPut (b : B)
.
Arguments spGet {A B}.
Arguments spPut {A B}.

Fixpoint spdeg A B (s : spshape A B) : Type :=
  match s with
  | spGet f => { a : A & spdeg A B (f a) }
  | spPut b => unit
  end.

Fixpoint spmap {A B} {T1 T2 : Type} (g : T1 -> T2) (s : spmu A B T1) : spmu A B T2 :=
  match s with
  | Get f => Get (fun a => @spmap A B _ _ g (f a))
  | Put b c => Put b (g c)
  end.
Inductive sprel {A B} {T1 T2 : Type} (R : T1 -> T2 -> Prop) : spmu A B T1 -> spmu A B T2 -> Prop :=
  | sprel_get (f1 : A -> spmu A B T1) (f2 : A -> spmu A B T2) (R12 : forall a, sprel R (f1 a) (f2 a)) : sprel R (Get f1) (Get f2)
  | sprel_put b c1 c2 (R12 : R c1 c2) : sprel R (Put b c1) (Put b c2)
  .

Fixpoint spshaper {A B} {T : Type} (c : spmu A B T) : spshape A B :=
  match c with
  | Get f => spGet (fun a => spshaper (f a))
  | Put b c => spPut b
  end.
Program Fixpoint spdegreer {A B} {T : Type} (c : spmu A B T) : { s : spshape A B & spdeg A B s -> T } :=
  match c with
  | Get f => (existT _ (spGet (fun a => projT1 (spdegreer (f a)))) (fun dg => match dg with | existT _ a dg' => (projT2 (spdegreer (f a))) dg' end))
  | Put b c => (existT _ (spPut b) (fun _ => c))
  end.

Program Fixpoint spinvshaper {A B} {T : Type} (s : spshape A B) (g : spdeg A B s -> T) : spmu A B T :=
  match s with
  | spGet f => Get (fun a => spinvshaper (f a) (fun x : spdeg A B (f a) => g (_)))
  | spPut b => Put b (g _)
  end.
Next Obligation.
  exact (existT (fun t => spdeg A B (f t)) a x).
Defined.
Next Obligation.
  exact tt.
Defined.

Inductive spmucorr {A B} {T : Type} :
    spmu A B T -> forall (s : spshape A B), (spdeg A B s -> T) -> Prop :=
  | _spmucorr_get (f : A -> spmu A B T) (f' : A -> spshape A B) (df : { a : A & spdeg A B (f' a) } -> T)
    (SELF : forall a, spmucorr (f a) (f' a) (fun x : spdeg A B (f' a) => df (existT _ a x))) :
      spmucorr (Get f) (spGet f') df
  | _spmucorr_put (b : B) (c : T) :
      spmucorr (Put b c) (spPut b) (fun _ => c).

Section UNSPMU.

  Variables A B : Type.
  Definition Unspmu (X : unit -> Type) := spmu A B (X tt).

  Definition Unspmu_Functor : SFunctor Unspmu
    := Build_SFunctor (Build_Functor _ (fun _ _ f => spmap (f tt))) (fun _ _ R => sprel (@R tt)).

  Global Program Instance Unspmu_RSPF : RSPFunctor Unspmu
    := @Build_RSPFunctor _ _ Unspmu_Functor (spshape A B) (fun n _ => spdeg A B n)
        (Build_RNatIso (Build_RNatTr _ _
          (fun X fx gx => match gx with existT _ n f => spmucorr fx n (f tt) end) _ _)
            _ _ _ _).
  Next Obligation.
  destruct gx. ss. depgen fx. induction x.
  - ii. inv fgx. depdes H1. simpl. econs. intro. simpl in *.
    specialize (H a (fun u n => x0 u (existT _ a n))). simpl in *. apply H. auto.
  - intros. simpl. inv fgx. depdes H2. simpl. rewrite <- x. econs.
  Qed.
  Next Obligation.
  destruct gx, gy. depgen fgy. depgen fgx. depgen y. depgen x1. depgen x0. depgen x. depgen fy.
  induction fx.
  - ii. split; i.
    + depdes fgx. simpl in *. depdes H0. depdes fgy.
      assert (f' = f'0).
      { extensionality a.
        specialize (H a (f2 a) (f' a) (fun u n => x0 u (existT _ a n)) (f'0 a) (fun u n => y u (existT _ a n))).
        specialize (R12 a).
        simpl in *. hexploit H; auto. intro. destruct H0. specialize (H0 R12). depdes H0. auto. }
      subst. econs. i. destruct i. simpl in *. destruct p. simpl in *.
      specialize (H x (f2 x) (f'0 x) (fun u n => x0 u (existT _ x n)) (f'0 x) (fun u n => y u (existT _ x n))).
      specialize (R12 x).
      simpl in *. hexploit H; auto. intro. destruct H0. specialize (H0 R12). depdes H0. auto.
    + depdes H0. depdes fgx. depdes fgy. econs. i.
      specialize (H a (f0 a) (f' a) (fun u n => x0 u (existT _ a n)) _ (fun u n => y u (existT _ a n))).
      hexploit H; auto. i. apply H1. econs. auto.
  - ii. split; i.
    + depdes fgx. depdes H. depdes fgy. econs. i. destruct i. rewrite <- x1, <- x. auto.
    + depdes H. depdes fgx. depdes fgy. econs. specialize (H tt).
      rewrite <- x1, <- x in H. apply H. apply tt.
  Qed.
  Next Obligation.
  destruct gy. depgen zRy. depgen xRy. depgen fz. depgen fx. induction x.
  - ii. depdes xRy. depdes zRy. f_equal. extensionality a.
    specialize (H a (fun u n => x0 u (existT _ a n)) (f0 a) (f1 a)). auto.
  - ii. depdes xRy. depdes zRy. f_equal. rewrite <- x in x1. simpl in x1.
    apply (equal_f x1 tt).
  Qed.
  Next Obligation.
  destruct gy, gz. depgen xRz. depgen xRy. depgen x2. depgen x1. depgen x0. depgen x.
  induction fx.
  - ii. depdes xRy xRz.
    assert (f' = f'0).
    { extensionality a. specialize (H a (f' a) (fun u n => x0 u (existT _ a n)) (f'0 a) (fun u n => x2 u (existT _ a n))).
      hexploit H; auto. i. depdes H0. auto. }
    subst.
    f_equal. extensionality u. extensionality dg. simpl in dg. destruct u, dg.
    specialize (H x (f'0 x) (fun u n => x0 u (existT _ x n)) (f'0 x) (fun u n => x2 u (existT _ x n))).
    hexploit H; auto.
    i. depdes H0.
    pose proof (equal_f_dep x tt). simpl in H0.
    pose proof (equal_f_dep H0 s). auto.
  - ii. depdes xRy xRz. f_equal. extensionality u. destruct u.
    rewrite <- x1, <- x. auto.
  Qed.
  Next Obligation.
  unshelve eexists.
  { pose (spdegreer fx). unshelve eexists. { exact (projT1 s). } intro u. destruct u. exact (projT2 s). }
  induction fx.
  - simpl in *. econs. i. specialize (H a). ss.
  - simpl in *. econs.
  Qed.
  Next Obligation.
  destruct gy.
  exists (spinvshaper x (x0 tt)).
  induction x.
  - simpl. econs. i. specialize (H a (fun u n => x0 u (existT _ a n))). simpl in *. auto.
  - simpl in *. assert (x0 tt = fun _ => x0 tt tt). { extensionality u. destruct u. ss. } rewrite H. econs.
  Qed.

  Global Program Instance Unspmu_SPF : SPFunctor Unspmu
    := RSPF_TO_SPF Unspmu_RSPF.

End UNSPMU.

Section SPMU.

  Variables A B : Type.

  Variable C : Type.
  Variable F : (C -> Type) -> Type.
  Context `{SPFunctor _ F}.

  Definition Spmu (X : C -> Type) := (spmu A B (F X)).

  Global Program Instance Spmu_SPF : SPFunctor Spmu
    := @Comp_SPF C unit (fun _ => F) (Unspmu A B) _ _.

End SPMU.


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
