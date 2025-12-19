Require Import fin list_def.
Require Import spbase icombinator.
From Coq Require Import Program.Tactics List.
Require Import sflib.
(* Axioms *)
Require Import FunctionalExtensionality.

Inductive listcorr {A : Type} : list A -> forall n, (fin n -> A) -> Prop :=
| _listcorr_base f : listcorr nil 0 f
| _listcorr_up (a : A) (l : list A) (n : nat) (f : fin n -> A) (LC : listcorr l n f) (f' : fin (S n) -> A)
  (EQ_0 : f' (inl tt) = a) (EQ_cons : forall a', f' (inr a') = f a') : listcorr (cons a l) (S n) f'
.
Lemma listcorr_length {A : Type} (l : list A) (n : nat) :
  forall (f : fin n -> A) (LC : listcorr l n f), length l = n.
Proof.
  depgen l. induction n; i; depdes LC; ss.
  f_equal. eapply IHn. apply LC.
Qed.

Section UNLIST.

  Definition Unlist (X : unit -> Type) := list (X tt).

  Definition Unlist_Functor : SFunctor Unlist
    := Build_SFunctor (Build_Functor _ (fun _ _ f => List.map (f tt))) (fun _ _ R => List.Forall2 (@R tt)).

  Global Program Instance Unlist_RSPF : RSPFunctor Unlist
    := @Build_RSPFunctor _ _ Unlist_Functor nat (fun n _ => fin n)
        (Build_RNatIso (Build_RNatTr _ _
          (fun X fx gx => match gx with existT _ n f => listcorr fx n (f tt) end) _ _)
            _ _ _ _).
  Next Obligation.
    destruct gx. ss.
    depgen fx. depgen x. induction x; i; depdes fgx; [econs |].
    ss.
    specialize (IHx (fun i m => x0 i (inr m))).
    econs; auto.
    - apply IHx.
      match goal with |- listcorr _ _ ?ff => replace ff with f0; auto end.
      extensionality m. rewrite <-(EQ_cons m). reflexivity.
    - i. reflexivity.
  Qed.
  Next Obligation.
    destruct gx, gy. split; intro Hyp.
    - assert (x = x1). {
        rewrite <- (listcorr_length _ _ _ fgx). rewrite <- (listcorr_length _ _ _ fgy).
        apply (forall2_length _ _ _ Hyp). }
      subst.
      depgen y. depgen x0. depgen fy. depgen fx. induction x1; i; ss.
      depdes fgx fgy Hyp. rename H into HR.
      replace f with (fun a' => x0 tt (inr a')) in *; swap 1 2. {
        extensionality m. apply (EQ_cons m). }
      replace f0 with (fun a' => y tt (inr a')) in *; swap 1 2. {
        extensionality m. apply (EQ_cons0 m). }
      specialize (IHx1 _ _ Hyp (fun i m => x0 i (inr m)) fgx (fun i m => y i (inr m)) fgy).
      depdes IHx1.
      econs. i. destruct i, p; ss. destruct u; ss.
    - assert (x = x1). {
        depdes Hyp; ss. }
      subst.
      depgen y. depgen x0. depgen fy. depgen fx.
      induction x1; i; depdes fgx fgy Hyp; ss.
      econs; ss. rename H into HR.
      replace f with (fun a' => x0 tt (inr a')) in *; swap 1 2. {
        extensionality m. apply (EQ_cons m). }
      replace f0 with (fun a' => y tt (inr a')) in *; swap 1 2. {
        extensionality m. apply (EQ_cons0 m). }
      eapply (IHx1 _ _ (fun i m => x0 i (inr m)) fgx (fun i m => y i (inr m)) fgy).
      econs. ss.
  Qed.
  Next Obligation.
    destruct gy. depgen fz. depgen fx. depgen x.
    induction x; i; ss; depdes xRy zRy; ss.
    replace f with (fun a' => x0 tt (inr a')) in *; swap 1 2. {
      extensionality m. apply (EQ_cons m). }
    replace f0 with (fun a' => x0 tt (inr a')) in *; swap 1 2. {
      extensionality m. apply (EQ_cons0 m). }
    rewrite (IHx (fun i m => x0 i (inr m)) _ xRy _ zRy). reflexivity.
  Qed.
  Next Obligation.
    destruct gy, gz.
    assert (x = x1). {
      rewrite <- (listcorr_length _ _ _ xRy). rewrite <- (listcorr_length _ _ _ xRz). reflexivity. }
    subst.
    f_equal. extensionality u. destruct u.
    depgen x2. depgen x0. depgen fx.
    induction x1; i; ss; depdes xRy xRz; extensionality d; destruct d.
    - destruct u. ss.
    - replace f with (fun a' => x0 tt (inr a')) in *; swap 1 2. {
        extensionality m. apply (EQ_cons m). }
      replace f0 with (fun a' => x2 tt (inr a')) in *; swap 1 2. {
        extensionality m. apply (EQ_cons0 m). }
      specialize (IHx1 _ (fun i m => x0 i (inr m)) xRy (fun i m => x2 i (inr m)) xRz).
      ss. pose proof (equal_f IHx1). ss.
  Qed.
  Next Obligation.
    induction fx.
    - unshelve eexists (existT _ 0 _). {
        simpl. i. destruct H. }
      ss. econs.
    - des. destruct gy.
      unshelve eexists (existT _ (S x) _). {
        simpl. i. destruct X0.
        - destruct i. exact a.
        - exact (x0 i f).
      }
      ss. econs; eauto.
  Qed.
  Next Obligation.
    destruct gy. depgen x0. induction x; i.
    - exists nil. econs.
    - specialize (IHx (fun i a' => x0 i (inr a'))). des.
      exists (cons (x0 tt (inl tt)) fx).
      econs; eauto.
  Qed.

  Global Program Instance Unlist_SPF : SPFunctor Unlist
    := RSPF_TO_SPF Unlist_RSPF.

End UNLIST.

Section LIST.

  Variable C : Type.
  Variable F : (C -> Type) -> Type.
  Context `{SPFunctor _ F}.

  Definition List (X : C -> Type) := (list (F X)).

  Global Program Instance List_SPF : SPFunctor List
    := @Comp_SPF C unit (fun _ => F) Unlist _ _.
  (* seems to have same map, rel with List_SPF in icombinator_list *)

End LIST.