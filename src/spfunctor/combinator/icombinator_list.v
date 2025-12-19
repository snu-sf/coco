Require Import spfunctor_suppl sptactics auxtactics JMeqfacts list_def fin.
From Coq Require Import Lia List EqdepFacts.
Require Import sflib.
Require Import spbase container_combinator.
(* Axioms *)
From Coq Require Import FunctionalExtensionality JMeq Eqdep.

Set Implicit Arguments.

Arguments shape {C} F {SPFunctor}.
Arguments degree {C} F {SPFunctor}.
Arguments NT {C F G H H0} NatTr {X} f.
Arguments NTinv {C F G H H0} NatIso {X} f.
Arguments ISO {C F} SPFunctor.
Arguments NatIso {C F G} H H0.
Arguments Transitive_NatIso {C F G H FnF FnG FnH} H0 H1.

Section UNLIST.

  Definition Unlist (X : unit -> Type) := list (X tt).

  Definition Unlist_Functor : SFunctor Unlist
    := Build_SFunctor (Build_Functor _ (fun _ _ f => List.map (f tt))) (fun _ _ R => List.Forall2 (@R tt)).

  Global Program Instance Unlist_SPF : SPFunctor Unlist
    := @Build_SPFunctor _ _ Unlist_Functor nat (fun n j => prod (tt = j) (fin n))
          (Build_NatIso (Build_NatTr _ _
            (fun X fx =>
              (existT _ (length fx)
                (fun j EQF => eq_rect tt (fun j0 : unit => X j0) (to_fun_from_list fx (snd EQF)) j (fst EQF)))) _ _)
                (fun X fx => match fx with
                  | existT _ v1 v2 => @to_list_from_fun v1 _ (fun n => (v2 tt) (eq_refl, n))
                  end)
            _ _).
  Next Obligation.
    unfold sigTimply. ss.
    pose (length_map (f tt) fx).
    apply eq_dep_eq_sigT. apply JMeq_eq_dep. apply e.
    apply jmeq_funext. i. eapply jmeq_funext3.
    { do 2 f_equal. apply e. }
    i.
    assert (JMeq (snd a0) (snd b)).
    { apply jmeq_snd.
      { ss. }
      { f_equal. apply e. }
      ss.
    }
    destruct a0, b. ss.
    assert (e0 = e1) by apply UIP. subst. ss.
    clear JEQ.
    depgen fx. induction fx.
    { ss. }
    { i. ss.
      destruct f0, f1.
      { ss. }
      { exfalso. apply JMeq_eq_dep in H. inversion H. f_equal. inv e. ss. }
      { exfalso. apply JMeq_eq_dep in H. inversion H. f_equal. inv e. ss. }
      assert (JMeq f0 f1).
      { apply JMeq_eq_dep in H. inversion H. ss. inv e. ss. }
      auto.
    }
  Qed.
  Next Obligation.
    depgen fy.
    induction fx; i; destruct fy; ss.
    { split; i; ss.
      econs. i. destruct p. subst. ss. }
    { split; i; ss; depdes H. }
    { split; i; ss; depdes H. }
    { split; i; ss; depdes H.
      {
        assert (length fx = length fy).
        { eapply forall2_length. apply H0. }
        unshelve eapply eq_ind.
        {
          exact (
            (existT (fun s : nat => forall i0 : unit, (tt = i0) * fin s -> Y i0)
              (S (length fx))
              (fun (j : unit) (EQF : (tt = j) * (unit + fin (length fx))) =>
                eq_rect tt (fun j0 : unit => Y j0)
                (match snd EQF as n' return (n' = snd EQF -> Y tt) with
                  | inl wildcard' => fun _ : inl wildcard' = snd EQF => y
                  | inr n' => fun _ : inr n' = snd EQF => to_fun_from_list fy (eq_rect (length fx) fin n' (length fy) H1)
                end eq_refl) j (fst EQF)))
          ).
        }
        all:swap 1 2.
        { rewrite H1. ss. }
        econs. i. destruct p. subst.
        apply IHfx in H0. clear IHfx.
        inv H0. apply projT2_existT_simp in H4.
        apply eq_sigT_eq_dep in H6. apply eq_dep_JMeq in H6.
        ss. destruct f; ss.
        pose (H3 tt (eq_refl, f)). rewrite H4 in r.
        ss. eapply eq_ind. apply r. clear r.
        unshelve epose (jmeq_equal_f _ _ (eq_refl) _ _ _ _ _ H6 tt tt (JMeq_refl)).
        { i. ss.
          assert (a0 = b).
          { apply JMeq_eq. ss. }
          subst. rewrite H1. ss.
        }
        match type of j with
          | ?H => assert H by ss
        end.
        clear j.
        ss.
        unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H0 (eq_refl, f) (eq_refl, (eq_rect (length fx) fin f (length fy) H1)) _).
        { rewrite H1. ss. }
        { ss. }
        { rewrite <- H1. ss. }
        apply JMeq_eq. apply j.
      }
      {
        econs.
        { specialize (H tt).
          apply eq_sigT_eq_dep in H0. apply eq_dep_JMeq in H0.
          unshelve epose (jmeq_equal_f _ _ (eq_refl) _ _ _ _ _ H0 tt tt (JMeq_refl)).
          { i. ss.
            assert (a0 = b).
            { apply JMeq_eq. ss. }
            subst.
            rewrite x. ss.
          }
          ss.
          match type of j with
          | ?H => assert H by ss
          end.
          clear j.
          unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H1 (eq_refl, inl tt) (eq_refl, inl tt) _).
          { rewrite x. ss. }
          { ss. }
          { rewrite x. ss. }
          ss.
          specialize (H (eq_refl, inl tt)).
          ss. eapply eq_ind. apply H.
          apply JMeq_eq. ss.
        }
        {
          apply IHfx. clear IHfx.
          match goal with
          | |- container_rel R _ ?c =>
            assert (c =
              existT (fun s : nat => forall i0 : unit, (tt = i0) * fin s -> Y i0)
                (length fx)
                (fun (j : unit) (EQF : (tt = j) * fin (length fx)) =>
                  eq_rect tt (fun j0 : unit => Y j0) (to_fun_from_list fy (eq_rect (length fx) fin (snd EQF) (length fy) x)) j
                  (fst EQF))
            )
          end.
          { rewrite x. ss. }
          eapply eq_ind. 2: apply (eq_sym H1).
          econs. i. destruct p. subst. ss.
          specialize (H tt (eq_refl, inr f)). ss.
          eapply eq_ind. apply H.
          apply eq_sigT_eq_dep in H0. apply eq_dep_JMeq in H0.
          unshelve epose (jmeq_equal_f _ _ (eq_refl) _ _ _ _ _ H0 tt tt (JMeq_refl)).
          { i. ss.
            assert (a0 = b).
            { apply JMeq_eq. ss. }
            subst.
            rewrite x. ss.
          }
          match type of j with
          | ?H => assert H by ss
          end.
          clear j.
          ss.
          unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H2 (eq_refl, inr f) (eq_refl, inr (eq_rect (length fx) fin f (length fy) x)) _).
          { rewrite x. ss. }
          { ss. }
          { rewrite <- x. ss. }
          ss. apply JMeq_eq. apply j.
        }
      }
    }
  Qed.
  Next Obligation.
    apply l2f2l.
  Qed.
  Next Obligation.
    destruct gx.
    assert (length (to_list_from_fun (fun n : fin x => x0 tt (eq_refl, n))) = x).
    { apply len_tlff. }
    apply eq_dep_eq_sigT. apply JMeq_eq_dep.
    { ss. }
    apply jmeq_funext. i.
    eapply jmeq_funext3.
    { rewrite H. ss. }
    i.
    assert (JMeq (snd a0) (snd b)).
    { apply jmeq_snd.
      { ss. }
      { f_equal. ss. }
      ss. }
    destruct a0, b. subst. ss.
    epose (f2l2f (fun n : fin x => x0 tt (eq_refl, n))).
    unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ j _ _ H0).
    { f_equal. ss. }
    { ss. }
    ss.
    assert (e0 = eq_refl) by apply UIP. rewrite H1.
    ss.
  Qed.

End UNLIST.

Section LISTIDENT.

  Variable C : Type.
  Variable i : C.

  Definition ListIdent (X : C -> Type) := list (X i).

  Definition ListIdent_Functor : SFunctor ListIdent
    := Build_SFunctor (Build_Functor _ (fun _ _ f => List.map (f i))) (fun _ _ R => List.Forall2 (@R i)).

  Global Program Instance ListIdent_SPF : SPFunctor ListIdent
    := @Build_SPFunctor _ _ ListIdent_Functor nat (fun n j => prod (i = j) (fin n))
          (Build_NatIso (Build_NatTr _ _
            (fun X fx =>
              (existT _ (length fx)
                (fun j EQF => eq_rect i (fun j0 : C => X j0) (to_fun_from_list fx (snd EQF)) j (fst EQF)))) _ _)
                (fun X fx => match fx with
                  | existT _ v1 v2 => @to_list_from_fun v1 _ (fun n => (v2 i) (eq_refl, n))
                  end)
            _ _).
  Next Obligation.
    unfold sigTimply. ss.
    pose (length_map (f i) fx).
    apply eq_dep_eq_sigT. apply JMeq_eq_dep. apply e.
    apply jmeq_funext. i. eapply jmeq_funext3.
    { do 2 f_equal. apply e. }
    i.
    assert (JMeq (snd a0) (snd b)).
    { apply jmeq_snd.
      { ss. }
      { f_equal. apply e. }
      ss.
    }
    destruct a0, b. ss.
    assert (e0 = e1) by apply UIP. subst. ss.
    clear JEQ.
    depgen fx. induction fx.
    { ss. }
    { i. ss.
      destruct f0, f1.
      { ss. }
      { exfalso. apply JMeq_eq_dep in H. inversion H. f_equal. inv e. ss. }
      { exfalso. apply JMeq_eq_dep in H. inversion H. f_equal. inv e. ss. }
      assert (JMeq f0 f1).
      { apply JMeq_eq_dep in H. inversion H. ss. inv e. ss. }
      auto.
    }
  Qed.
  Next Obligation.
    depgen fy.
    induction fx; i; destruct fy; ss.
    { split; i; ss.
      econs. i. destruct p. subst. ss. }
    { split; i; ss; depdes H. }
    { split; i; ss; depdes H. }
    { split; i; ss; depdes H.
      {
        assert (length fx = length fy).
        { eapply forall2_length. apply H0. }
        unshelve eapply eq_ind.
        {
          exact (
            (existT (fun s : nat => forall i0 : C, (i = i0) * fin s -> Y i0)
              (S (length fx))
              (fun (j : C) (EQF : (i = j) * (unit + fin (length fx))) =>
                eq_rect i (fun j0 : C => Y j0)
                (match snd EQF as n' return (n' = snd EQF -> Y i) with
                  | inl wildcard' => fun _ : inl wildcard' = snd EQF => y
                  | inr n' => fun _ : inr n' = snd EQF => to_fun_from_list fy (eq_rect (length fx) fin n' (length fy) H1)
                end eq_refl) j (fst EQF)))
          ).
        }
        all:swap 1 2.
        { rewrite H1. ss. }
        econs. i. destruct p. subst.
        apply IHfx in H0. clear IHfx.
        inv H0. apply projT2_existT_simp in H4.
        apply eq_sigT_eq_dep in H6. apply eq_dep_JMeq in H6.
        ss. destruct f; ss.
        pose (H3 i (eq_refl, f)). rewrite H4 in r.
        ss. eapply eq_ind. apply r. clear r.
        unshelve epose (jmeq_equal_f _ _ (eq_refl) _ _ _ _ _ H6 i i (JMeq_refl)).
        { i. ss.
          assert (a0 = b).
          { apply JMeq_eq. ss. }
          subst. rewrite H1. ss.
        }
        match type of j with
          | ?H => assert H by ss
        end.
        clear j.
        ss.
        unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H0 (eq_refl, f) (eq_refl, (eq_rect (length fx) fin f (length fy) H1)) _).
        { rewrite H1. ss. }
        { ss. }
        { rewrite <- H1. ss. }
        apply JMeq_eq. apply j.
      }
      {
        econs.
        { specialize (H i).
          apply eq_sigT_eq_dep in H0. apply eq_dep_JMeq in H0.
          unshelve epose (jmeq_equal_f _ _ (eq_refl) _ _ _ _ _ H0 i i (JMeq_refl)).
          { i. ss.
            assert (a0 = b).
            { apply JMeq_eq. ss. }
            subst.
            rewrite x. ss.
          }
          ss.
          match type of j with
          | ?H => assert H by ss
          end.
          clear j.
          unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H1 (eq_refl, inl tt) (eq_refl, inl tt) _).
          { rewrite x. ss. }
          { ss. }
          { rewrite x. ss. }
          ss.
          specialize (H (eq_refl, inl tt)).
          ss. eapply eq_ind. apply H.
          apply JMeq_eq. ss.
        }
        {
          apply IHfx. clear IHfx.
          match goal with
          | |- container_rel R _ ?c =>
            assert (c =
              existT (fun s : nat => forall i0 : C, (i = i0) * fin s -> Y i0)
                (length fx)
                (fun (j : C) (EQF : (i = j) * fin (length fx)) =>
                  eq_rect i (fun j0 : C => Y j0) (to_fun_from_list fy (eq_rect (length fx) fin (snd EQF) (length fy) x)) j
                  (fst EQF))
            )
          end.
          { rewrite x. ss. }
          eapply eq_ind. 2: apply (eq_sym H1).
          econs. i. destruct p. subst. ss.
          specialize (H i0 (eq_refl, inr f)). ss.
          eapply eq_ind. apply H.
          apply eq_sigT_eq_dep in H0. apply eq_dep_JMeq in H0.
          unshelve epose (jmeq_equal_f _ _ (eq_refl) _ _ _ _ _ H0 i0 i0 (JMeq_refl)).
          { i. ss.
            assert (a0 = b).
            { apply JMeq_eq. ss. }
            subst.
            rewrite x. ss.
          }
          match type of j with
          | ?H => assert H by ss
          end.
          clear j.
          ss.
          unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H2 (eq_refl, inr f) (eq_refl, inr (eq_rect (length fx) fin f (length fy) x)) _).
          { rewrite x. ss. }
          { ss. }
          { rewrite <- x. ss. }
          ss. apply JMeq_eq. apply j.
        }
      }
    }
  Qed.
  Next Obligation.
    apply l2f2l.
  Qed.
  Next Obligation.
    destruct gx.
    assert (length (to_list_from_fun (fun n : fin x => x0 i (eq_refl, n))) = x).
    { apply len_tlff. }
    apply eq_dep_eq_sigT. apply JMeq_eq_dep.
    { ss. }
    apply jmeq_funext. i.
    eapply jmeq_funext3.
    { rewrite H. ss. }
    i.
    assert (JMeq (snd a0) (snd b)).
    { apply jmeq_snd.
      { ss. }
      { f_equal. ss. }
      ss. }
    destruct a0, b. subst. ss.
    epose (f2l2f (fun n : fin x => x0 a (eq_refl, n))).
    unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ j _ _ H0).
    { f_equal. ss. }
    { ss. }
    ss.
    assert (e0 = eq_refl) by apply UIP. rewrite H1.
    ss.
  Qed.

End LISTIDENT.

Section LIST.

  Variable C : Type.
  Variable F : (C -> Type) -> Type.
  Context `{SPFunctor _ F}.

  Definition List (X : C -> Type) := (list (F X)).

  Definition List_Functor : SFunctor List
    := Build_SFunctor (Build_Functor _ (fun _ _ f => List.map (IFunctor.map f))) (fun _ _ R => List.Forall2 (rel R)).

  Global Program Instance List_SPF : SPFunctor List
    := @Build_SPFunctor _ _ List_Functor {n : nat & fin n -> (shape F)} (fun ns j => { n : fin (projT1 ns) & ((degree F) (projT2 ns n) j)})
        (Build_NatIso (Build_NatTr _ _
          (fun X fx =>
            (existT _ (existT _ (length fx) (fun m : fin (length fx) => projT1 (NT _ (to_fun_from_list fx m))))
              (fun j EQF =>
                (projT2 (NT Tr (to_fun_from_list fx (projT1 EQF))) : ((fun s : shape F => forall i : C, degree F s i -> X i) _)) j (projT2 EQF)
              ))) _ _)
              (fun X fx =>
                (to_list_from_fun (fun y => H.(ISO).(NTinv) (existT (fun s => forall i : C, degree F s i -> X i) ((projT2 (projT1 fx)) y) (fun (i : C) j => (projT2 fx) i (existT _ y j))))))
            _ _).
  Next Obligation.
    unfold sigTimply. ss.
    pose (length_map (map f) fx).
    assert (forall (a : fin (length (List.map (map f) fx))) (b : fin (length fx)) (JEQ : JMeq a b), projT1 (NT Tr (to_fun_from_list (List.map (map f) fx) a)) = projT1 (NT Tr (to_fun_from_list fx b))).
    { i. epose (map_tffl_commute1 fx (map f) b a). symmetry in JEQ. specialize (e0 JEQ).
      rewrite e0.
      rewrite MAP_EQUIV. ss. }
    apply eq_dep_eq_sigT. apply JMeq_eq_dep.
    { apply eq_dep_eq_sigT. apply JMeq_eq_dep. apply e.
      eapply jmeq_funext3. f_equal. apply e. i. rewrite (H0 a b JEQ). ss. }
    apply jmeq_funext. i.
    epose (map_tffl_commute1 fx (map f)).
    assert ((fun n : fin (length (List.map (map f) fx)) =>
      degree F (projT1 (NT Tr (to_fun_from_list (List.map (map f) fx) n))) a) =
      (fun n : fin (length (List.map (map f) fx)) =>
        degree F
          (projT1
            (NT Tr
              (map f
                (to_fun_from_list fx
                  (eq_rect (length (List.map (map f) fx)) fin n (length fx) e)))))
        a)).
      {
        apply functional_extensionality. i. f_equal.
        specialize (e0 (eq_rect (length (List.map (map f) fx)) fin x (length fx) e) x).
        assert (JMeq (eq_rect (length (List.map (map f) fx)) fin x (length fx) e) x).
        { rewrite <- e. ss. }
        rewrite (e0 H1). ss.
      }
    assert ({n : fin (length (List.map (map f) fx)) &
        degree F (projT1 (NT Tr (to_fun_from_list (List.map (map f) fx) n))) a} =
        {n : fin (length (List.map (map f) fx)) &
        degree F
          (projT1
            (NT Tr
              (map f
                 (to_fun_from_list fx
                    (eq_rect (length (List.map (map f) fx)) fin n (length fx) e)))))
        a}).
    {
      rewrite H1. ss.
    }
    assert ({n : fin (length (List.map (map f) fx)) &
      degree F (projT1 (NT Tr (to_fun_from_list (List.map (map f) fx) n))) a} =
      { n : fin (length fx) & degree F (projT1 (NT Tr (to_fun_from_list fx n))) a}).
    { eapply JMeq_ind.
      { apply H2. }
      rewrite e. ss.
      match goal with
      | |- JMeq (sigT ?e1) (sigT ?e2) =>
        assert (e1 = e2)
      end.
      { apply functional_extensionality. i. f_equal.
        rewrite MAP_EQUIV. ss. }
      rewrite H3. ss. }
    apply jmeq_funext3. ss.
    i. ss.
    assert (JMeq (projT1 a0) (projT1 b)).
    { unshelve eapply (jmeq_projT1 _ _ _ _ _ _ a0 b JEQ); auto.
      eapply jmeq_funext3; auto. i.
      rewrite (H0 a1 b0 JEQ0). ss. }
    assert (JMeq (projT2 a0) (projT2 b)).
    { unshelve eapply (jmeq_projT2 _ _ _ _ _ _ a0 b JEQ); auto.
      eapply jmeq_funext3; auto. i.
      rewrite (H0 a1 b0 JEQ0). ss. }
    destruct a0, b. ss.
    epose H4. symmetry in j.
    epose (map_tffl_commute1 fx (map f) _ x j).
    epose (equal_f H1 x). ss.
    epose (eq_rect (degree F (projT1 (NT Tr (to_fun_from_list (List.map (map f) fx) x))) a) id d
      (degree F
        (projT1
          (NT Tr
            (map f
              (to_fun_from_list fx
                (eq_rect (length (List.map (map f) fx)) fin x (length fx) e)))))
        a)
      e2). unfold id in i. ss.
    assert (x0 = eq_rect (length (List.map (map f) fx)) fin x (length fx) e).
    { apply JMeq_eq. eapply JMeq_trans. symmetry. apply H4.
      rewrite <- e. ss. }
    subst.
    assert (JMeq d i).
    { unfold i. rewrite <- e2. ss. }
    epose (MAP_EQUIV _ _ f (to_fun_from_list fx
      (eq_rect (length (List.map (map f) fx)) fin x (length fx) e))).
    unshelve epose (jmeq_projT2 _ _ (eq_refl) _ _ _
      (NT Tr
        (map f
          (to_fun_from_list fx
            (eq_rect (length (List.map (map f) fx)) fin x (length fx) e))))
      (map f
        (NT Tr
          (to_fun_from_list fx
            (eq_rect (length (List.map (map f) fx)) fin x (length fx) e))))
      _ ).
    { ss. }
    { rewrite e3. ss. }
    assert (projT2 (NT Tr (to_fun_from_list (List.map (map f) fx) x)) a d = projT2 (NT Tr (map f (to_fun_from_list fx _))) a i).
    { apply JMeq_eq.
      unshelve epose (jmeq_equal_f _ _ _ _ _
        (projT2 (NT Tr (to_fun_from_list (List.map (map f) fx) x)) a)
        (projT2
          (NT Tr
            (map f
              (to_fun_from_list fx
                (eq_rect (length (List.map (map f) fx)) fin x (length fx) e)))) a)
        _ _ d i H6).
      { ss. }
      { ss. }
      { epose (jmeq_equal_f _ _ (eq_refl) _ _
        (projT2 (NT Tr (to_fun_from_list (List.map (map f) fx) x)))
        (projT2
          (NT Tr
            (map f
              (to_fun_from_list fx
                (eq_rect (length (List.map (map f) fx)) fin x (length fx) e)))))).
        apply j1; auto.
        { i. rewrite e3.
          assert (a0 = b).
          { apply JMeq_eq. ss. }
          subst. rewrite (H0 x _ H4). ss. }
        { unshelve epose (jmeq_projT2 _ _ (eq_refl) _ _ _
            (NT Tr (to_fun_from_list (List.map (map f) fx) x))
            (NT Tr
              (map f
                (to_fun_from_list fx
                  (eq_rect (length (List.map (map f) fx)) fin x (length fx) e))))
          ).
          { ss. }
          apply j2. rewrite e1. ss.
        }
      }
      apply j1. }
    rewrite H7. clear H7.
    unshelve epose (jmeq_equal_f _ _ (eq_refl) _ _ _ _ _ j0 a a (JMeq_refl)).
    { i. rewrite e3.
      assert (a0 = b).
      { apply JMeq_eq. ss. }
      subst. ss. }
    unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ j1 i d0).
    { rewrite MAP_EQUIV. ss. }
    { ss. }
    assert (JMeq i d0).
    { eapply JMeq_trans. symmetry. apply H6. apply H5. }
    specialize (j2 H7).
    ss.
  Qed.
  Next Obligation.
    depgen fy.
    induction fx; i; destruct fy; ss.
    { split; i; ss.
      clear H0.
      assert (forall n : Empty_set,
        projT1 (NT Tr (fin.to_fun_from_list_obligation_1 (F Y) n)) = projT1 (NT Tr (fin.to_fun_from_list_obligation_1 (F X) n))).
      { ss. }
      assert (
        existT (fun n : nat => fin n -> shape F) 0
          (fun m : Empty_set =>
            projT1 (NT Tr (fin.to_fun_from_list_obligation_1 (F Y) m))) =
        existT (fun n : nat => fin n -> shape F) 0
          (fun m : Empty_set =>
            projT1 (NT Tr (fin.to_fun_from_list_obligation_1 (F X) m)))
        ).
      { f_equal. apply functional_extensionality. ss. }
      assert (JMeq
        (fun (j : C)
          (EQF : {n : Empty_set &
            degree F
              (projT1 (NT Tr (fin.to_fun_from_list_obligation_1 (F X) n))) j}) =>
          projT2 (NT Tr (fin.to_fun_from_list_obligation_1 (F X) (projT1 EQF))) j (projT2 EQF))
        (fun (j : C)
          (EQF : {n : Empty_set &
            degree F
              (projT1 (NT Tr (fin.to_fun_from_list_obligation_1 (F Y) n))) j}) =>
            projT2 (NT Tr (fin.to_fun_from_list_obligation_1 (F Y) (projT1 EQF))) j (projT2 EQF))
      ).
      { apply jmeq_funext. i. eapply jmeq_funext3.
        { f_equal. extensionality n. destruct n. }
        i.
        destruct a0. destruct x. }
      inversion H2.
      unshelve epose (existT _
        (existT (fun n : nat => fin n -> shape F) 0
          (fun m : Empty_set =>
            projT1 (NT Tr (fin.to_fun_from_list_obligation_1 (F X) m)))) _ :
        {s : {n : nat & fin n -> shape F} &
          forall i : C, {n : fin (projT1 s) & degree F (projT2 s n) i} -> Y i}).
      { ss. i. destruct X0. destruct x. }
      ss.
      match goal with
      | H: _ |- container_rel _ _ ?e =>
        assert (e = s)
      end.
      { unfold s.
        apply eq_dep_eq_sigT. apply JMeq_eq_dep. apply H1.
        apply jmeq_funext. i.
        eapply jmeq_funext3. ss.
        { f_equal. extensionality n. destruct n. }
        i. ss.
        destruct a0. destruct x.
      }
      rewrite H3. unfold s. econs. i. ss. destruct p. destruct x. }
    { split; i; inversion H0. }
    { split; i; inversion H0. }
    split; i; ss.
    { inversion H0. subst.
      apply IHfx in H6. inversion H6. ss. subst.
      match goal with
      | |- container_rel _ (existT _ ?e1 _) (existT _ ?e2 _) =>
        assert (e1 = e2)
      end.
      { apply eq_dep_eq_sigT. apply JMeq_eq_dep.
        { f_equal. apply H5. }
        eapply jmeq_funext3.
        { repeat f_equal. apply H5. }
        i. ss. destruct a0, b.
        { destruct u, u0. eapply REL_EQUIV in H4. ss.
          inversion H4. ss. }
        { exfalso. apply JMeq_eq_dep in JEQ. inversion JEQ. f_equal. apply H5. }
        { exfalso. apply JMeq_eq_dep in JEQ. inversion JEQ. f_equal. apply H5. }
        { assert (JMeq f1 f3).
          { apply JMeq_eq_dep in JEQ. inversion JEQ. ss. f_equal. apply H5. }
          apply eq_sigT_eq_dep in H7. apply eq_dep_JMeq in H7. inversion H7.
          unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H7 _ _ H1).
          { f_equal. apply H5. }
          { ss. }
          ss.
        }
      }
      apply eq_sigT_eq_dep in H1. apply eq_dep_JMeq in H1. inversion H1.
      assert (forall j : C, @eq Type
        ({n : unit + fin (length fx) &
     degree F
       (projT1
          (NT Tr
             (match n as n' return (n' = n -> F X) with
              | inl wildcard' => fun _ : inl wildcard' = n => a
              | inr n' => fun _ : inr n' = n => to_fun_from_list fx n'
              end eq_refl))) j})
              ({n : unit + fin (length fy) &
     degree F
       (projT1
          (NT Tr
             (match n as n' return (n' = n -> F Y) with
              | inl wildcard' => fun _ : inl wildcard' = n => f
              | inr n' => fun _ : inr n' = n => to_fun_from_list fy n'
              end eq_refl))) j})
      ).
      { i.
        assert (@eq Type
          ({n : unit + fin (length fx) &
            degree F
              (projT1
                (NT Tr
                  (match n as n' return (n' = n -> F X) with
                    | inl wildcard' => fun _ : inl wildcard' = n => a
                    | inr n' => fun _ : inr n' = n => to_fun_from_list fx n'
                  end eq_refl))) j}
          )
          ({n : unit + fin (length fy) &
            degree F
              (projT1
                (NT Tr
                  (match n as n' return (n' = n -> F X) with
                    | inl wildcard' => fun _ : inl wildcard' = n => a
                    | inr n' => fun _ : inr n' = n => to_fun_from_list fx (eq_rect (length fy) fin n' (length fx) (eq_sym H5))
                  end eq_refl))) j}
          )
        ).
        { rewrite <- H5. ss. }
        rewrite H9. f_equal.
        { extensionality x. f_equal.
        destruct x.
        { apply REL_EQUIV in H4. inversion H4. ss. }
        { apply eq_sigT_eq_dep in H12. apply eq_dep_JMeq in H12.
          unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H12 (inr (eq_rect (length fy) fin f1 (length fx) (eq_sym H5))) (inr f1) _).
          { repeat f_equal. apply H5. }
          { ss. }
          { rewrite H5. ss. }
          ss. apply JMeq_eq. apply j0. }
        }
      }
      match goal with
      | |- container_rel _ (existT _ _ ?e1) (existT _ _ ?e2) =>
        pose e1 as tx
      end.
      unshelve epose (_ :
        forall j : C,
          {n : unit + fin (length fy) &
            degree F
              (projT1
                (NT Tr
                  (match n as n' return (n' = n -> F Y) with
                    | inl wildcard' => fun _ : inl wildcard' = n => f
                    | inr n' => fun _ : inr n' = n => to_fun_from_list fy n'
                  end eq_refl)))
          j} -> X j
      ) as sx.
      { i. rewrite <- H9 in X0. apply tx. exact X0. }
      ss.
      pose (existT
        (fun s : {n : nat & fin n -> shape F} =>
          forall i : C, {n : fin (projT1 s) & degree F (projT2 s n) i} -> X i)
        (existT (fun n : nat => fin n -> shape F) (S (length fy))
          (fun m : unit + fin (length fy) =>
            projT1
              (NT Tr
                (match m as n' return (n' = m -> F Y) with
                  | inl wildcard' => fun _ : inl wildcard' = m => f
                  | inr n' => fun _ : inr n' = m => to_fun_from_list fy n'
                end eq_refl))))
        sx
      ) as tsx.
      match goal with
      | |- container_rel _ ?e1 _ =>
        assert (eq e1 tsx)
      end.
      { unfold tsx, sx, tx. apply eq_dep_eq_sigT. apply JMeq_eq_dep.
        { apply eq_dep_eq_sigT. apply JMeq_eq_dep.
          { f_equal. apply H5. }
          { apply eq_sigT_eq_dep in H12. apply eq_dep_JMeq in H12. apply H12. }
        }
        apply jmeq_funext. i. eapply jmeq_funext3.
        { exact (H9 a0). }
        i. ss.
        match goal with
        | |- JMeq _ (projT2 _ _ (projT2 ?e)) =>
          remember e as a2
        end.
        assert (JMeq a1 a2).
        { eapply JMeq_trans. apply JEQ. subst. rewrite H9. ss. }
        clear Heqa2.
        assert ((projT1 a1) = (projT1 a2)).
        { apply JMeq_eq.
          unshelve epose (jmeq_projT1 _ _ eq_refl _ _ _ _ _ H13).
          { ss. }
          apply j. }
        assert (JMeq (projT2 a1) (projT2 a2)).
        { unshelve epose (jmeq_projT2 _ _ eq_refl _ _ _ _ _ H13).
          { ss. }
          apply j. }
        assert (JMeq
          (projT2
            (NT Tr
              (match projT1 a1 as n' return (n' = projT1 a1 -> F X) with
                | inl wildcard' => fun _ : inl wildcard' = projT1 a1 => a
                | inr n' => fun _ : inr n' = projT1 a1 => to_fun_from_list fx n'
              end eq_refl)))
          (projT2
            (NT Tr
              (match projT1 a2 as n' return (n' = projT1 a2 -> F X) with
                | inl wildcard' => fun _ : inl wildcard' = projT1 a2 => a
                | inr n' => fun _ : inr n' = projT1 a2 => to_fun_from_list fx n'
              end eq_refl))
          )
        ).
        { rewrite H14. ss. }
        unshelve epose (jmeq_equal_f _ _ eq_refl _ _ _ _ _ H16 a0 a0 JMeq_refl).
        { i. ss.
          assert (a3 = b0).
          { apply JMeq_eq. ss. }
          subst. ss. }
        ss.
        unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ j _ _ H15).
        { rewrite H14. ss. }
        { ss. }
        apply j0.
      }
      rewrite H13. unfold tsx.
      econs. i. ss.
      unfold sx, tx.
      match goal with
      | |- R _ (projT2 _ _ (projT2 ?e)) _ =>
        remember e as p0
      end.
      assert (JMeq p p0).
      { subst. rewrite H9. ss. }
      assert (JMeq (projT1 p) (projT1 p0)).
      { unshelve epose (jmeq_projT1 _ _ _ _ _ _ _ _ H14).
        { repeat f_equal. symmetry. apply H5. }
        { eapply jmeq_funext3.
          { repeat f_equal. symmetry. apply H5. }
          i.
          destruct a0, b.
          { destruct u, u0. eapply REL_EQUIV in H4. ss.
            inversion H4. ss. }
          { exfalso. apply JMeq_eq_dep in JEQ. inversion JEQ. f_equal. apply (eq_sym H5). }
          { exfalso. apply JMeq_eq_dep in JEQ. inversion JEQ. f_equal. apply (eq_sym H5). }
          { assert (JMeq f1 f3).
            { apply JMeq_eq_dep in JEQ. inversion JEQ. ss. f_equal. apply (eq_sym H5). }
            apply eq_sigT_eq_dep in H7. apply eq_dep_JMeq in H7. inversion H7.
            symmetry in H7.
            unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H7 _ _ H15).
            { f_equal. apply (eq_sym H5). }
            { ss. }
            ss.
            assert (projT1 (NT Tr (to_fun_from_list fy f1)) = projT1 (NT Tr (to_fun_from_list fx f3))).
            { apply JMeq_eq. ss. }
            rewrite H16. ss.
          }
        }
        apply j.
      }
      assert (JMeq (projT2 p) (projT2 p0)).
      { unshelve epose (jmeq_projT2 _ _ _ _ _ _ _ _ H14).
        { repeat f_equal. symmetry. apply H5. }
        { eapply jmeq_funext3.
          { repeat f_equal. apply (eq_sym H5). }
          i.
          destruct a0, b.
          { destruct u, u0. eapply REL_EQUIV in H4. ss.
            inversion H4. ss. }
          { exfalso. apply JMeq_eq_dep in JEQ. inversion JEQ. f_equal. apply (eq_sym H5). }
          { exfalso. apply JMeq_eq_dep in JEQ. inversion JEQ. f_equal. apply (eq_sym H5). }
          { assert (JMeq f1 f3).
            { apply JMeq_eq_dep in JEQ. inversion JEQ. ss. f_equal. apply (eq_sym H5). }
            apply eq_sigT_eq_dep in H7. apply eq_dep_JMeq in H7. inversion H7.
            symmetry in H7.
            unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H7 _ _ H16).
            { f_equal. apply (eq_sym H5). }
            { ss. }
            ss.
            assert (projT1 (NT Tr (to_fun_from_list fy f1)) = projT1 (NT Tr (to_fun_from_list fx f3))).
            { apply JMeq_eq. ss. }
            rewrite H17. ss.
          }
        }
        apply j.
      }
      destruct p, p0; ss.
      destruct x, x0; ss.
      { apply REL_EQUIV in H4. inversion H4.
        epose (eq_rect_r (fun c : Container (degree F) X => degree F (projT1 c) i) d0 H17) as n_d0.
        epose (eq_rect_r (fun c : Container (degree F) Y => degree F (projT1 c) i) d H18) as n_d.
        ss.
        assert (n_d0 = n_d).
        { eapply JMeq_eq. unfold n_d0, n_d.
          eapply JMeq_trans. instantiate (1 := d0).
          { rectjm. }
          eapply JMeq_trans. symmetry. apply H16.
          rectjm.
        }
        assert (R i (f1 i n_d0) (f3 i n_d)).
        { rewrite H20. ss. }
        eapply JMeq_ind. instantiate (1 := f3 i n_d).
        eapply (@JMeq_ind _ _ (fun x => R i x (f3 i n_d))). instantiate (1 := f1 i n_d0).
        { ss. }
        { assert (JMeq (f1 i) (projT2 (NT Tr a) i)).
          { rewrite <- H17. ss. }
          assert (JMeq n_d0 d0).
          { unfold n_d0. rectjm. }
          unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H22 _ _ H23).
          { f_equal. rewrite <- H17. ss. }
          { ss. }
          apply j.
        }
        { assert (JMeq (f3 i) (projT2 (NT Tr f) i)).
          { rewrite <- H18. ss. }
          assert (JMeq n_d d).
          { unfold n_d. rectjm. }
          unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H22 _ _ H23).
          { f_equal. rewrite <- H18. ss. }
          { ss. }
          apply j.
        }
      }
      { exfalso. apply JMeq_eq_dep in H15. inversion H15. f_equal. apply (eq_sym H5). }
      { exfalso. apply JMeq_eq_dep in H15. inversion H15. f_equal. apply (eq_sym H5). }
      { assert (f0 =
          (fun (j : C)
            (EQF : {n : fin (length fx) &
                  degree F (projT1 (NT Tr (to_fun_from_list fx n))) j}) =>
          projT2 (NT Tr (to_fun_from_list fx (projT1 EQF))) j (projT2 EQF))
        ).
        { apply JMeq_eq.
          apply eq_sigT_eq_dep in H3. apply eq_dep_JMeq in H3. ss. }
        assert (JMeq
          f2
          (fun (j : C)
            (EQF : {n : fin (length fy) &
                  degree F (projT1 (NT Tr (to_fun_from_list fy n))) j}) =>
          projT2 (NT Tr (to_fun_from_list fy (projT1 EQF))) j (projT2 EQF))
        ).
        { apply eq_sigT_eq_dep in H8. apply eq_dep_JMeq in H8. ss. }
        epose (equal_f_dep H17 i).
        unshelve epose (jmeq_equal_f _ _ (eq_refl) _ _ _ _ _ H18 i i (JMeq_refl)).
        { i.
          assert (a0 = b).
          { apply JMeq_eq. ss. }
          subst.
          assert (
            {n : fin (length fx) & degree F (projT1 (NT Tr (to_fun_from_list fx n))) b} =
            {n : fin (length fy) & degree F (projT1 (NT Tr (to_fun_from_list fy n))) b}
          ).
          {
            assert (
              {n : fin (length fx) & degree F (projT1 (NT Tr (to_fun_from_list fx n))) b} =
              {n : fin (length fx) & degree F (projT1 (NT Tr (to_fun_from_list fy (eq_rect (length fx) fin n (length fy) H5)))) b}
            ).
            { f_equal. extensionality n. f_equal.
              apply JMeq_eq.
              apply eq_sigT_eq_dep in H7. apply eq_dep_JMeq in H7.
              assert (JMeq n (eq_rect (length fx) fin n (length fy) H5)) by rectjm.
              unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H7 _ _ H17).
              { f_equal. apply H5. }
              { ss. }
              ss.
            }
            rewrite H17. rewrite H5. ss.
          }
          rewrite H17. ss.
        }
        ss.
        epose (equal_f e (existT _ f3 d0)). ss.
        rewrite <- e0. clear e0.
        pose (H2 i (existT _ f3 d0)).
        eapply JMeq_ind. apply r. clear r.
        assert (JMeq
          (f2 i)
          (fun EQF : {n : fin (length fy) &
            degree F (projT1 (NT Tr (to_fun_from_list fy n))) i} =>
              projT2 (NT Tr (to_fun_from_list fy (projT1 EQF))) i (projT2 EQF))
        ) by ss. clear j.
        assert (JMeq f1 f3).
        { apply JMeq_eq_dep in H15. inversion H15. ss. f_equal. apply (eq_sym H5). }
        unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H19
          (existT
            (fun n : fin (length fx) => degree F (projT1 (NT Tr (to_fun_from_list fx n))) i)
          f3 d0)
          (existT _ f1 d)
        ).
        { assert (@eq Type
            {n : fin (length fx) & degree F (projT1 (NT Tr (to_fun_from_list fx n))) i}
            {n : fin (length fx) & degree F (projT1 (NT Tr (to_fun_from_list fy (eq_rect (length fx) fin n (length fy) H5)))) i}
          ).
          { f_equal.
            extensionality n. f_equal.
            apply JMeq_eq.
            apply eq_sigT_eq_dep in H7. apply eq_dep_JMeq in H7.
            assert (JMeq n (eq_rect (length fx) fin n (length fy) H5)) by rectjm.
            unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H7 _ _ H21).
            { f_equal. apply H5. }
            { ss. }
            ss.
          }
          rewrite H21. rewrite H5. ss.
        }
        { ss. }
        ss. apply j. clear j H19.
        eapply nested_existT_JMeq.
        { i. f_equal. apply JMeq_eq.
          apply eq_sigT_eq_dep in H7. apply eq_dep_JMeq in H7.
          unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H7 _ _ AEQ).
          { f_equal. apply H5. }
          { ss. }
          ss.
        }
        { symmetry. ss. }
        { symmetry. ss. }
      }
    }
    { inv H0.
      apply projT2_existT_simp in H3.
      apply eq_sigT_eq_dep in H5.
      assert (
        (existT (fun n : nat => fin n -> shape F) (S (length fx))
          (fun m : unit + fin (length fx) =>
           projT1
             (NT Tr
                (match m as n' return (n' = m -> F X) with
                 | inl wildcard' => fun _ : inl wildcard' = m => a
                 | inr n' => fun _ : inr n' = m => to_fun_from_list fx n'
                 end eq_refl)))) =
        (existT (fun n : nat => fin n -> shape F) (S (length fy))
          (fun m : unit + fin (length fy) =>
           projT1
             (NT Tr
                (match m as n' return (n' = m -> F Y) with
                 | inl wildcard' => fun _ : inl wildcard' = m => f
                 | inr n' => fun _ : inr n' = m => to_fun_from_list fy n'
                 end eq_refl))))
      ).
      { apply eq_dep_simp in H5. ss. }
      apply eq_sigT_eq_dep in H0. apply eq_dep_JMeq in H0.
      unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H0) as H6.
      { repeat f_equal. apply H4. }
      { ss. }
      ss.
      unshelve epose (H6 (inl tt) (inl tt) _).
      { apply eq_dep_JMeq. rewrite H4. ss. }
      ss.
      assert (projT1 (NT Tr a) = projT1 (NT Tr f)).
      { apply JMeq_eq. ss. }
      clear j.
      assert (forall (a: fin (length fx)) (b: fin (length fy)) (JEQ: JMeq a b),
        JMeq (projT1 (NT Tr (to_fun_from_list fx a))) (projT1 (NT Tr (to_fun_from_list fy b)))
      ).
      { i.
        unshelve epose (H6 (inr a0) (inr b) _).
        { apply JMeq_eq_dep in JEQ. inversion JEQ. ss. apply H4. }
        ss.
      }
      clear H6.
      econs.
      { rcom. ss.
        remember (NT Tr a) as u; destruct u.
        remember (NT Tr f) as u; destruct u.
        ss. subst. econs. i.
        unshelve epose (_ :
          {n : unit + fin (length fx) &
          degree F
            (projT1
              (NT Tr
                (match n as n' return (n' = n -> F X) with
                 | inl wildcard' => fun _ : inl wildcard' = n => a
                 | inr n' => fun _ : inr n' = n => to_fun_from_list fx n'
                 end eq_refl))) i}
        ).
        { unshelve econs. apply (inl tt). ss. rewrite <- Hequ. exact p. }
        ss.
        pose (H2 i s).
        unfold s in r. ss.
        assert (
          (projT2 (NT Tr a) i
            (eq_rect
              (existT (fun s : shape F => forall i : C, degree F s i -> X i) x1
              x0) (fun c : Container (degree F) X => degree F (projT1 c) i) p
              (NT Tr a) Hequ)
          ) =
          (x0 i p)
        ).
        { match goal with
          | |- ?a ?b _ _ = ?c _ _ =>
            assert (JMeq (a b) c)
          end.
          { rewrite <- Hequ. ss. }
          unshelve epose (jmeq_equal_f _ _ (eq_refl) _ _ _ _ _ H1 i i (JMeq_refl)).
          { i. ss.
            assert (a0 = b).
            { apply JMeq_eq. ss. }
            subst.
            rewrite <- Hequ. ss.
          }
          unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ j
            (eq_rect
              (existT (fun s0 : shape F => forall i0 : C, degree F s0 i0 -> X i0) x1
              x0) (fun c : Container (degree F) X => degree F (projT1 c) i) p
              (NT Tr a) Hequ)
            p
          ).
          { f_equal. rewrite <- Hequ. ss. }
          { ss. }
          apply JMeq_eq.
          apply j0.
          rewrite <- Hequ. ss.
        }
        assert (
          (f2 i
            (existT
            (fun n : unit + fin (length fx) =>
              degree F
                (projT1
                  (NT Tr
                    (match n as n' return (n' = n -> F X) with
                     | inl wildcard' => fun _ : inl wildcard' = n => a
                     | inr n' => fun _ : inr n' = n => to_fun_from_list fx n'
                     end eq_refl))) i) (inl tt)
            (eq_rect
              (existT (fun s : shape F => forall i : C, degree F s i -> X i)
                 x1 x0)
              (fun c : Container (degree F) X => degree F (projT1 c) i) p
              (NT Tr a) Hequ))
          ) =
          (y i p)
        ).
        {
          apply eq_dep_JMeq in H5.
          unshelve epose (jmeq_equal_f _ _ (eq_refl) _ _ _ _ _ H5 i i (JMeq_refl)).
          { i. ss.
            assert (a0 = b).
            { apply JMeq_eq. ss. }
            subst.
            unshelve etransitivity.
            {
              exact (
                {n : unit + fin (length fx) &
                  degree F
                  (projT1
                    (NT Tr
                      (match n as n' return (n' = n -> F Y) with
                      | inl wildcard' => fun _ : inl wildcard' = n => f
                      | inr n' => fun _ : inr n' = n => to_fun_from_list fy (eq_rect (length fx) fin n' (length fy) H4)
                      end eq_refl))) b
                } -> Y b
              ).
            }
            {
              assert (@eq Type
                {n : unit + fin (length fx) &
                  degree F
                  (projT1
                  (NT Tr
                    (match n as n' return (n' = n -> F X) with
                      | inl wildcard' => fun _ : inl wildcard' = n => a
                      | inr n' => fun _ : inr n' = n => to_fun_from_list fx n'
                    end eq_refl))) b}
                {n : unit + fin (length fx) &
                  degree F
                  (projT1
                  (NT Tr
                    (match n as n' return (n' = n -> F Y) with
                      | inl wildcard' => fun _ : inl wildcard' = n => f
                      | inr n' =>
                        fun _ : inr n' = n =>
                        to_fun_from_list fy (eq_rect (length fx) fin n' (length fy) H4)
                    end eq_refl))) b}
              ).
              { f_equal. extensionality n.
                unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H0 n (eq_rect (length fx) (fun n : nat => (unit + fin n)%type) n (length fy) H4) _).
                { repeat f_equal. apply H4. }
                { ss. }
                { rewrite <- H4. ss. }
                ss.
                apply JMeq_eq in j. rewrite j.
                repeat f_equal.
                destruct n; ss.
                { rewrite H4. ss. }
                { des_ifs.
                  { exfalso. rewrite <- H4 in Heq. ss. }
                  { f_equal. symmetry in Heq.
                    epose (eq_rect_eq_dep _ _ _ _ _ _ _ Heq).
                    inversion e. apply eq_sigT_eq_dep in H10.
                    epose (eq_dep_eq_rect _ _ _ _ _ _ H10).
                    destruct s0. feta. rewrite e0.
                    f_equal. apply UIP.
                  }
                }
              }
              unfold fin in H6. unfold fin. rewrite H6. ss.
            }
            rewrite H4. ss.
          }
          assert (JMeq
            (f2 i)
            (
              (fun (j : C)
                (EQF : {n : unit + fin (length fy) &
                  degree F
                    (projT1
                      (NT Tr
                        (match n as n' return (n' = n -> F Y) with
                        | inl wildcard' => fun _ : inl wildcard' = n => f
                        | inr n' => fun _ : inr n' = n => to_fun_from_list fy n'
                        end eq_refl))) j}) =>
                  projT2
                    (NT Tr
                      (match projT1 EQF as n' return (n' = projT1 EQF -> F Y) with
                      | inl wildcard' => fun _ : inl wildcard' = projT1 EQF => f
                      | inr n' => fun _ : inr n' = projT1 EQF => to_fun_from_list fy n'
                      end eq_refl)) j (projT2 EQF)) i
            )
          ) by ss.
          clear j.
          ss.
          unshelve epose (_ :
            {n : unit + fin (length fy) &
              degree F
                (projT1
                  (NT Tr
                    (match n as n' return (n' = n -> F Y) with
                      | inl wildcard' => fun _ : inl wildcard' = n => f
                      | inr n' => fun _ : inr n' = n => to_fun_from_list fy n'
                    end eq_refl)))
            i}
          ).
          {
            exact (
              existT
              (fun n : unit + fin (length fy) =>
              degree F
              (projT1
              (NT Tr
                 (match n as n' return (n' = n -> F Y) with
                  | inl wildcard' => fun _ : inl wildcard' = n => f
                  | inr n' => fun _ : inr n' = n => to_fun_from_list fy n'
                  end eq_refl))) i) (inl tt)
              (eq_rect
              (existT (fun s : shape F => forall i : C, degree F s i -> Y i) x1 y)
              (fun c : Container (degree F) Y => degree F (projT1 c) i) p
              (NT Tr f) Hequ0)
            ).
          }
          ss.
          remember (
            (existT
            (fun n : unit + fin (length fx) =>
            degree F
            (projT1
            (NT Tr
              (match n as n' return (n' = n -> F X) with
               | inl wildcard' => fun _ : inl wildcard' = n => a
               | inr n' => fun _ : inr n' = n => to_fun_from_list fx n'
               end eq_refl))) i) (inl tt)
            (eq_rect
            (existT (fun s1 : shape F => forall i0 : C, degree F s1 i0 -> X i0) x1
            x0) (fun c : Container (degree F) X => degree F (projT1 c) i) p
            (NT Tr a) Hequ))
          ).
          assert (JMeq s1 s0).
          {
            unfold s0. rewrite Heqs1.
            eapply nested_existT_JMeq.
            { i. f_equal.
              unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H0 _ _ AEQ).
              { repeat f_equal. apply H4. }
              { ss. }
              apply JMeq_eq. ss. }
            { apply eq_dep_JMeq. rewrite H4. ss. }
            rewrite <- Hequ. rewrite <- Hequ0. ss.
          }
          unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H3 _ _ H6).
          { pose H0.
            unshelve etransitivity.
            {
              exact (
                {n : unit + fin (length fx) &
                  degree F
                  (projT1
                    (NT Tr
                      (match n as n' return (n' = n -> F Y) with
                      | inl wildcard' => fun _ : inl wildcard' = n => f
                      | inr n' => fun _ : inr n' = n => to_fun_from_list fy (eq_rect (length fx) fin n' (length fy) H4)
                      end eq_refl))) i
                }
              ).
            }
            { f_equal. extensionality n. f_equal.
              unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H0 n (eq_rect (length fx) (fun n : nat => (unit + fin n)%type) n (length fy) H4) _).
              { repeat f_equal. apply H4. }
              { ss. }
              { rewrite <- H4. ss. }
              ss.
              apply JMeq_eq in j0. unfold fin in j0. unfold fin. rewrite j0.
              repeat f_equal.
              destruct n; ss.
              { rewrite H4. ss. }
              { des_ifs.
                { exfalso. rewrite <- H4 in Heq. ss. }
                { f_equal. symmetry in Heq.
                  epose (eq_rect_eq_dep _ _ _ _ _ _ _ Heq).
                  inversion e. apply eq_sigT_eq_dep in H11.
                  epose (eq_dep_eq_rect _ _ _ _ _ _ H11).
                  destruct s1. feta. rewrite e0.
                  f_equal. apply UIP.
                }
              }
            }
            rewrite H4. ss.
          }
          { ss. }
          assert (JMeq
            (f2 i s1)
            (
              (fun
              EQF : {n : unit + fin (length fy) &
                degree F
                (projT1
                  (NT Tr
                    (match n as n' return (n' = n -> F Y) with
                     | inl wildcard' => fun _ : inl wildcard' = n => f
                     | inr n' => fun _ : inr n' = n => to_fun_from_list fy n'
                     end eq_refl))) i} =>
              projT2
              (NT Tr
              (match projT1 EQF as n' return (n' = projT1 EQF -> F Y) with
              | inl wildcard' => fun _ : inl wildcard' = projT1 EQF => f
              | inr n' => fun _ : inr n' = projT1 EQF => to_fun_from_list fy n'
              end eq_refl)) i (projT2 EQF)) s0
            )
          ) by ss.
          clear j. ss.
          apply JMeq_eq. eapply JMeq_trans. apply H8.
          rewrite <- Hequ0. ss.
        }
        rewrite <- H1. rewrite <- H3. ss.
      }
      {
        apply IHfx.
        clear IHfx.
        assert (
          (existT (fun n : nat => fin n -> shape F) (length fx)
            (fun m : fin (length fx) => projT1 (NT Tr (to_fun_from_list fx m)))) =
          (existT (fun n : nat => fin n -> shape F) (length fy)
            (fun m : fin (length fy) => projT1 (NT Tr (to_fun_from_list fy m))))
        ).
        { apply eq_dep_eq_sigT. apply JMeq_eq_dep.
          { apply H4. }
          eapply jmeq_funext3.
          { f_equal. apply H4. }
          i. apply H7. ss.
        }
        match goal with
        | |- container_rel R _ (existT _ _ ?c) =>
          pose c
        end.
        eapply eq_ind. all:swap 1 2.
        {
          Unshelve. all:swap 1 2.
          unshelve eapply (existT
            (fun s : {n : nat & fin n -> shape F} =>
              forall i : C, {n : fin (projT1 s) & degree F (projT2 s n) i} -> Y i)
            (existT (fun n : nat => fin n -> shape F) (length fx)
              (fun m : fin (length fx) => projT1 (NT Tr (to_fun_from_list fx m))))
            _
          ).
          rewrite H6. apply y.
          unfold y. rewrite H6. ss.
        }
        econs. i. ss.
        unfold y. clear y.
        destruct p. ss.
        unshelve epose (_ :
          {n : unit + fin (length fx) &
            degree F
            (projT1
              (NT Tr
                 (match n as n' return (n' = n -> F X) with
                  | inl wildcard' => fun _ : inl wildcard' = n => a
                  | inr n' => fun _ : inr n' = n => to_fun_from_list fx n'
                  end eq_refl))) i}
        ).
        { unshelve econs. exact (inr x). exact d. }
        ss. pose (H2 i s).
        unfold s in r. clear s.
        assert (
          f0 i
          (existT
           (fun n : unit + fin (length fx) =>
            degree F
              (projT1
                 (NT Tr
                    (match n as n' return (n' = n -> F X) with
                     | inl wildcard' => fun _ : inl wildcard' = n => a
                     | inr n' => fun _ : inr n' = n => to_fun_from_list fx n'
                     end eq_refl))) i) (inr x) d) =
          projT2 (NT Tr (to_fun_from_list fx x)) i d
        ).
        { rewrite H3. ss. }
        match goal with
        | |- R i _ ?c =>
          assert (
            f2 i
            (existT
            (fun n : unit + fin (length fx) =>
              degree F
                (projT1
                  (NT Tr
                    (match n as n' return (n' = n -> F X) with
                     | inl wildcard' => fun _ : inl wildcard' = n => a
                     | inr n' => fun _ : inr n' = n => to_fun_from_list fx n'
                     end eq_refl))) i) (inr x) d) =
            c
          )
        end.
        {
          clear r.
          apply eq_dep_JMeq in H5.
          unshelve epose (jmeq_equal_f _ _ (eq_refl) _ _ _ _ _ H5 i i (JMeq_refl)).
          { i. ss.
            assert (a0 = b).
            { apply JMeq_eq. ss. }
            subst.
            unshelve etransitivity.
            {
              exact (
                {n : unit + fin (length fx) &
                  degree F
                  (projT1
                    (NT Tr
                      (match n as n' return (n' = n -> F Y) with
                      | inl wildcard' => fun _ : inl wildcard' = n => f
                      | inr n' => fun _ : inr n' = n => to_fun_from_list fy (eq_rect (length fx) fin n' (length fy) H4)
                      end eq_refl))) b
                } -> Y b
              ).
            }
            {
              assert (@eq Type
                {n : unit + fin (length fx) &
                  degree F
                  (projT1
                  (NT Tr
                    (match n as n' return (n' = n -> F X) with
                      | inl wildcard' => fun _ : inl wildcard' = n => a
                      | inr n' => fun _ : inr n' = n => to_fun_from_list fx n'
                    end eq_refl))) b}
                {n : unit + fin (length fx) &
                  degree F
                  (projT1
                  (NT Tr
                    (match n as n' return (n' = n -> F Y) with
                      | inl wildcard' => fun _ : inl wildcard' = n => f
                      | inr n' =>
                        fun _ : inr n' = n =>
                        to_fun_from_list fy (eq_rect (length fx) fin n' (length fy) H4)
                    end eq_refl))) b}
              ).
              { f_equal. extensionality n.
                unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H0 n (eq_rect (length fx) (fun n : nat => (unit + fin n)%type) n (length fy) H4) _).
                { repeat f_equal. apply H4. }
                { ss. }
                { rewrite <- H4. ss. }
                ss.
                apply JMeq_eq in j. rewrite j.
                repeat f_equal.
                destruct n; ss.
                { rewrite H4. ss. }
                { remember (
                    eq_rect (length fx) (fun n : nat => (unit + fin n)%type)
                      (inr f0) (length fy) H4
                  ).
                  destruct s.
                  { exfalso. rewrite <- H4 in Heqs. ss. }
                  { f_equal.
                    epose (eq_rect_eq_dep _ _ _ _ _ _ _ Heqs).
                    inversion e. apply eq_sigT_eq_dep in H12.
                    epose (eq_dep_eq_rect _ _ _ _ _ _ H12).
                    destruct s. feta. rewrite e0.
                    f_equal. apply UIP.
                  }
                }
              }
              rewrite <- H3. ss.
            }
            rewrite H4. ss.
          }
          assert (JMeq
            (f2 i)
            (
              (fun (j : C)
                (EQF : {n : unit + fin (length fy) &
                degree F
                (projT1
                  (NT Tr
                     (match n as n' return (n' = n -> F Y) with
                      | inl wildcard' => fun _ : inl wildcard' = n => f
                      | inr n' => fun _ : inr n' = n => to_fun_from_list fy n'
                      end eq_refl))) j}) =>
                projT2
                  (NT Tr
                    (match projT1 EQF as n' return (n' = projT1 EQF -> F Y) with
                    | inl wildcard' => fun _ : inl wildcard' = projT1 EQF => f
                    | inr n' => fun _ : inr n' = projT1 EQF => to_fun_from_list fy n'
                    end eq_refl)
                  ) j (projT2 EQF)) i
            )
          ) by ss.
          clear j. ss.
          unshelve epose (_ :
            {n : unit + fin (length fy) &
              degree F
                (projT1
                  (NT Tr
                    (match n as n' return (n' = n -> F Y) with
                      | inl wildcard' => fun _ : inl wildcard' = n => f
                      | inr n' => fun _ : inr n' = n => to_fun_from_list fy n'
                    end eq_refl)))
            i}
          ).
          {
            unshelve eapply (
              existT
              (fun n : unit + fin (length fy) =>
              degree F
              (projT1
              (NT Tr
                 (match n as n' return (n' = n -> F Y) with
                  | inl wildcard' => fun _ : inl wildcard' = n => f
                  | inr n' => fun _ : inr n' = n => to_fun_from_list fy n'
                  end eq_refl))) i)
              (inr (eq_rect (length fx) (fun n : nat => fin n) x (length fy) H4))
              _
            ).
            {
              ss.
              assert (
                projT1 (NT Tr (to_fun_from_list fx x)) =
                projT1
                  (NT Tr
                    (to_fun_from_list fy
                      (eq_rect (length fx) (fun n : nat => fin n) x (length fy) H4)))
              ).
              { apply eq_sigT_eq_dep in H6. apply eq_dep_JMeq in H6.
                apply JMeq_eq.
                unshelve eapply (jmeq_equal_f _ _ _ _ _ _ _ _ H6).
                { f_equal. apply H4. }
                { ss. }
                symmetry. apply eq_rect_JMeq.
              }
              rewrite <- H10.
              exact d.
            }
          }
          ss.
          remember (
            (existT
            (fun n : unit + fin (length fx) =>
            degree F
            (projT1
            (NT Tr
              (match n as n' return (n' = n -> F X) with
               | inl wildcard' => fun _ : inl wildcard' = n => a
               | inr n' => fun _ : inr n' = n => to_fun_from_list fx n'
               end eq_refl))) i) (inr x) d)
          ).
          assert (JMeq s0 s).
          {
            unfold s. rewrite Heqs0.
            eapply nested_existT_JMeq.
            { i. f_equal.
              unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H0 _ _ AEQ).
              { repeat f_equal. apply H4. }
              { ss. }
              apply JMeq_eq. ss. }
            { apply eq_dep_JMeq. rewrite <- H4. ss. }
            rectjm.
          }
          unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H9 _ _ H10).
          { pose H0.
            unshelve etransitivity.
            {
              exact (
                {n : unit + fin (length fx) &
                  degree F
                  (projT1
                    (NT Tr
                      (match n as n' return (n' = n -> F Y) with
                      | inl wildcard' => fun _ : inl wildcard' = n => f
                      | inr n' => fun _ : inr n' = n => to_fun_from_list fy (eq_rect (length fx) fin n' (length fy) H4)
                      end eq_refl))) i
                }
              ).
            }
            { f_equal. extensionality n. f_equal.
              unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H0 n (eq_rect (length fx) (fun n : nat => (unit + fin n)%type) n (length fy) H4) _).
              { repeat f_equal. apply H4. }
              { ss. }
              { rewrite <- H4. ss. }
              ss.
              apply JMeq_eq in j0. unfold fin in j0. unfold fin. rewrite j0.
              repeat f_equal.
              destruct n; ss.
              { rewrite H4. ss. }
              { des_ifs.
                { exfalso. rewrite <- H4 in Heq. ss. }
                { f_equal. symmetry in Heq.
                  epose (eq_rect_eq_dep _ _ _ _ _ _ _ Heq).
                  inversion e. apply eq_sigT_eq_dep in H13.
                  epose (eq_dep_eq_rect _ _ _ _ _ _ H13).
                  destruct s0. feta. rewrite e0.
                  f_equal. apply UIP.
                }
              }
            }
            rewrite H4. ss.
          }
          { ss. }
          assert (JMeq
            (f2 i s0)
            (
              (fun
              EQF : {n : unit + fin (length fy) &
                    degree F
                      (projT1
                         (NT Tr
                            (match n as n' return (n' = n -> F Y) with
                             | inl wildcard' => fun _ : inl wildcard' = n => f
                             | inr n' => fun _ : inr n' = n => to_fun_from_list fy n'
                             end eq_refl))) i} =>
            projT2
              (NT Tr
                 (match projT1 EQF as n' return (n' = projT1 EQF -> F Y) with
                  | inl wildcard' => fun _ : inl wildcard' = projT1 EQF => f
                  | inr n' => fun _ : inr n' = projT1 EQF => to_fun_from_list fy n'
                  end eq_refl)) i (projT2 EQF)) s
            )
          ) by ss.
          clear j. ss.
          apply JMeq_eq. eapply JMeq_trans. apply H11.
          match goal with
          | H: _ |- JMeq _ (@eq_rect_r ?U ?p ?A ?a ?q ?EQ _ _) =>
            assert (JMeq a (@eq_rect_r U p A a q EQ)) by rectjm
          end.
          unshelve epose (jmeq_equal_f _ _ (eq_refl) _ _ _ _ _ H12 i i (JMeq_refl)).
          { i. ss.
            assert (a0 = b).
            { apply JMeq_eq. ss. }
            subst.
            assert (@eq Type
              {n : fin (length fy) & degree F (projT1 (NT Tr (to_fun_from_list fy n))) b}
              {n : fin (length fx) & degree F (projT1 (NT Tr (to_fun_from_list fx n))) b}
            ).
            {
              assert (@eq Type
                {n : fin (length fx) & degree F (projT1 (NT Tr (to_fun_from_list fx n))) b}
                {n : fin (length fx) & degree F (projT1 (NT Tr (to_fun_from_list fy (eq_rect (length fx) fin n (length fy) H4)))) b}
              ).
              { f_equal. extensionality n. f_equal. apply JMeq_eq.
                apply (H7 n (eq_rect (length fx) fin n (length fy) H4)).
                rewrite <- H4. ss. }
              rewrite H3. clear H3.
              rewrite H4. ss.
            }
            rewrite H3. ss.
          }
          match type of j with
          | ?H => assert H by ss
          end.
          clear j. ss.
          assert (forall n,
            projT1 (NT Tr (to_fun_from_list fx n)) =
            projT1 (NT Tr (to_fun_from_list fy (eq_rect (length fx) fin n (length fy) H4)))
          ).
          { i. apply JMeq_eq.
            apply (H7 n (eq_rect (length fx) fin n (length fy) H4)).
            rewrite <- H4. ss. }
          unshelve epose (_ :
            {n : fin (length fy) &
              degree F (projT1 (NT Tr (to_fun_from_list fy n))) i}
          ).
          {
            unshelve econs. rewrite <- H4. exact x.
            rewrite <- H14. exact d.
          }
          ss.
          remember (
            (existT
              (fun n : fin (length fx) =>
                degree F (projT1 (NT Tr (to_fun_from_list fx n))) i) x d)
          ).
          assert (JMeq s1 s2).
          {
            unfold s1. rewrite Heqs2.
            eapply nested_existT_JMeq.
            { i. f_equal. apply JMeq_eq. symmetry. eapply H7. symmetry. ss. }
            { rewrite <- H4. ss. }
            rectjm.
          }
          assert (forall b, @eq Type
            {n : fin (length fy) & degree F (projT1 (NT Tr (to_fun_from_list fy n))) b}
            {n : fin (length fx) & degree F (projT1 (NT Tr (to_fun_from_list fx n))) b}
          ).
          { i.
            assert (@eq Type
              {n : fin (length fx) & degree F (projT1 (NT Tr (to_fun_from_list fx n))) b}
              {n : fin (length fx) & degree F (projT1 (NT Tr (to_fun_from_list fy (eq_rect (length fx) fin n (length fy) H4)))) b}
            ).
            { f_equal.
              extensionality n. f_equal. apply JMeq_eq.
              apply (H7 n (eq_rect (length fx) fin n (length fy) H4)).
              rewrite <- H4. ss. }
            rewrite H16. clear H16.
            rewrite H4. ss.
          }
          unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H13 _ _ H15).
          { rewrite H16. ss. }
          { ss. }
          match type of j with
          | ?H => assert H by ss
          end.
          clear j. ss.
          eapply JMeq_trans. 2: apply H17.
          match goal with
          | |- JMeq ?c1 ?c2 =>
            assert (c1 = c2)
          end.
          { repeat f_equal. apply UIP. }
          rewrite H18. ss.
        }
        rewrite <- H8. rewrite <- H9. ss.
      }
    }
  Qed.
  Next Obligation.
    rewrite <- (l2f2l fx) at 2. f_equal.
    extensionality y.
    remember (to_fun_from_list fx y).
    remember (NT Tr f) as u; destruct u. ss.
    apnt. rewrite <- Hequ. ss.
  Qed.
  Next Obligation.
    destruct gx. eapply eq_dep_eq_sigT. eapply JMeq_eq_dep.
    { ss. destruct x. ss. eapply eq_dep_eq_sigT. eapply JMeq_eq_dep.
      { apply len_tlff. }
      eapply jmeq_funext3.
      { f_equal. apply len_tlff. }
      i.
      remember (fun y : fin x =>
        NTinv (ISO H)
          (existT (fun s0 : shape F => forall i : C, degree F s0 i -> X i)
            (s y)
            (fun (i : C) (j : degree F (s y) i) =>
              x0 i (existT (fun n : fin x => degree F (s n) i) y j)))).
      epose (f2l2f f).
      assert (to_fun_from_list (to_list_from_fun f) a = f b).
      { apply JMeq_eq.
        unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ j _ _ JEQ).
        { f_equal. apply len_tlff. }
        { ss. }
        apply j0. }
      rewrite H0.
      rewrite Heqf. bj2. ss.
    }
    apply jmeq_funext. i. ss.
    destruct x. ss.
    assert (
      fin
        (length
          (to_list_from_fun
            (fun y : fin x =>
              NTinv (ISO H)
              (existT (fun s0 : shape F => forall i : C, degree F s0 i -> X i)
                (s y)
                (fun (i : C) (j : degree F (s y) i) =>
                 x0 i (existT (fun n : fin x => degree F (s n) i) y j)))))) =
      fin x
    ).
    { f_equal. apply len_tlff. }
    assert (JMeq
      (fun
      n : fin
            (length
               (to_list_from_fun
                  (fun y : fin x =>
                   NTinv (ISO H)
                     (existT
                        (fun s0 : shape F => forall i : C, degree F s0 i -> X i)
                        (s y)
                        (fun (i : C) (j : degree F (s y) i) =>
                         x0 i (existT (fun n : fin x => degree F (s n) i) y j))))))
      =>
      degree F
      (projT1
         (NT Tr
            (to_fun_from_list
               (to_list_from_fun
                  (fun y : fin x =>
                   NTinv (ISO H)
                     (existT
                        (fun s0 : shape F => forall i : C, degree F s0 i -> X i)
                        (s y)
                        (fun (i : C) (j : degree F (s y) i) =>
                         x0 i (existT (fun n0 : fin x => degree F (s n0) i) y j)))))
               n))) a)
      (fun n : fin x => degree F (s n) a)
    ).
    { eapply jmeq_funext3.
      { f_equal. apply len_tlff. }
      i.
      match goal with
      | |- JMeq ?c1 ?c2 =>
        assert (c1 = c2)
      end.
      { f_equal.
        remember (
          fun y : fin x =>
            NTinv (ISO H)
              (existT
                 (fun s0 : shape F => forall i : C, degree F s0 i -> X i)
                 (s y)
                 (fun (i : C) (j : degree F (s y) i) =>
                  x0 i (existT (fun n0 : fin x => degree F (s n0) i) y j)))
        ).
        assert (to_fun_from_list (to_list_from_fun f) a0 = f b).
        { apply JMeq_eq.
          unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ (f2l2f f) _ _ JEQ).
          { f_equal. apply len_tlff. }
          { ss. }
          apply j.
        }
        rewrite H1. rewrite Heqf. bj2. ss. }
      rewrite H1. ss. }
    eapply jmeq_funext3.
    { remember (
        to_list_from_fun
        (fun y : fin x =>
          NTinv (ISO H)
          (existT
            (fun s0 : shape F => forall i : C, degree F s0 i -> X i)
            (s y)
            (fun (i : C) (j : degree F (s y) i) =>
             x0 i (existT (fun n : fin x => degree F (s n) i) y j))))
      ).
      assert (
        {n : fin (length l) & degree F (projT1 (NT Tr (to_fun_from_list l n))) a} =
        {n : fin x & degree F (projT1 (NT Tr (to_fun_from_list l (simple_cast (eq_sym H0) n)))) a}
      ).
      { rewrite <- H0. ss. }
      rewrite H2. f_equal.
      extensionality n. f_equal.
      epose (f2l2f (fun y : fin x =>
        NTinv (ISO H)
          (existT (fun s0 : shape F => forall i : C, degree F s0 i -> X i)
            (s y)
            (fun (i : C) (j : degree F (s y) i) =>
            x0 i (existT (fun n : fin x => degree F (s n) i) y j))))
      ).
      rewrite <- Heql in j.
      assert (
        (to_fun_from_list l (simple_cast (eq_sym H0) n)) =
        (fun y : fin x =>
        NTinv (ISO H)
        (existT (fun s0 : shape F => forall i : C, degree F s0 i -> X i)
          (s y)
          (fun (i : C) (j : degree F (s y) i) =>
           x0 i (existT (fun n : fin x => degree F (s n) i) y j)))) n
      ).
      { apply JMeq_eq.
        unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ j (simple_cast (eq_sym H0) n) n).
        { apply H0. }
        { ss. }
        apply j0.
        rewrite H0. ss.
      }
      rewrite H3. bj2. ss.
    }
    i.
    unshelve epose (jmeq_projT1 _ _ _ _ _ _ _ _ JEQ).
    { f_equal. apply len_tlff. }
    { ss. }
    match type of j with
      | ?H => assert H by ss
    end.
    clear j.
    unshelve epose (jmeq_projT2 _ _ _ _ _ _ _ _ JEQ).
    { f_equal. apply len_tlff. }
    { ss. }
    match type of j with
      | ?H => assert H by ss
    end.
    clear j.
    destruct a0, b. ss.
    remember (fun y : fin x =>
      NTinv (ISO H)
        (existT
          (fun s0 : shape F => forall i : C, degree F s0 i -> X i)
          (s y)
          (fun (i : C) (j : degree F (s y) i) =>
            x0 i (existT (fun n : fin x => degree F (s n) i) y j)))
    ).
    assert (to_fun_from_list (to_list_from_fun f) x1 = f x2).
    { apply JMeq_eq.
      unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ (f2l2f f) _ _ H2).
      { f_equal. apply len_tlff. }
      { ss. }
      apply j. }
    epose (equal_f Heqf x2). rewrite e in H4. clear e.
    match goal with
    | H: _ |- JMeq (?a ?b _ _) _ =>
      match type of H4 with
      | _ = NTinv _ (existT _ _ ?c) =>
        assert (JMeq (a b) c)
      end
    end.
    { rewrite H4. bj2. ss. }
    unshelve epose (jmeq_equal_f _ _ (eq_refl) _ _ _ _ _ H5 a a (JMeq_refl)).
    { i.
      assert (a0 = b).
      { apply JMeq_eq. ss. }
      subst.
      match goal with
      | H: _ |- (?a -> _) = (?b -> _) =>
        assert (a = b)
      end.
      { f_equal.
        remember (fun y : fin x =>
          NTinv (ISO H)
            (existT
              (fun s0 : shape F => forall i : C, degree F s0 i -> X i)
              (s y)
              (fun (i : C) (j : degree F (s y) i) =>
                x0 i (existT (fun n : fin x => degree F (s n) i) y j)))
        ).
        assert (to_fun_from_list (to_list_from_fun f) x1 = f x2).
        { apply JMeq_eq.
          unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ (f2l2f f) _ _ H2).
          { apply H0. }
          { ss. }
          apply j. }
        rewrite H7. rewrite Heqf. bj2. ss.
      }
      rewrite H7. ss.
    }
    match type of j with
      | ?H => assert H by ss
    end.
    clear j.
    unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H6 _ _ H3).
    { apply JMeq_eq.
      unshelve epose (jmeq_equal_f _ _ _ _ _ _ _ _ H1 _ _ H2).
      { apply H0. }
      { ss. }
      apply j.
    }
    { ss. }
    ss.
  Qed.

End LIST.

Arguments shape {C F SPFunctor}.
Arguments degree {C F SPFunctor}.
(* Arguments NT {C F G H H0 NatTr X}.
Arguments NTinv {C F G H H0 NatIso X}. *)

Unset Implicit Arguments.