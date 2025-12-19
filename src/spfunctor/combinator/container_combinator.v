Require Import EqdepFacts.
Require Import auxtactics JMeqfacts.
Require Import sflib.
Require Import op_monad spbase iso.
(* Axioms *)
Require Import FunctionalExtensionality JMeq Eqdep.

Set Implicit Arguments.

Arguments shape {C} F {SPFunctor}.
Arguments degree {C} F {SPFunctor}.
Arguments NT {C F G H H0} NatTr {X} f.
Arguments NTinv {C F G H H0} NatIso {X} f.

Section DEP_FUN_CONTAINER.

  Variable C A : Type.
  Variable BS : A -> Type.
  Variable BP : forall a, (BS a) -> C -> Type.

  Program Definition Dep_Fun_Container
    : @NatIso C _ _
              (Dep_fun_Functor (fun a => Container (@BP a)))
              (Functor_Container (fun f i => sigT (fun a => BP (f a) i)))
    :=
      Build_NatIso (Build_NatTr _ _
                                (fun X fx => existT _ (fun a => projT1 (fx a))
                                                    (fun i x => projT2 (fx (projT1 x)) i
                                                                       (projT2 x)))
                                (fun _ _ _ _ => eq_refl) _)
                   (fun X fx a => existT _ (projT1 fx a)
                                         (fun i x => projT2 fx i (existT _ a x))) _ _.
  Next Obligation.
    split; intro Hyp.
    - assert (forall a, projT1 (fx a) = projT1 (fy a)) as EQ_fxfy. { 
        i. specialize (Hyp a). inv Hyp. ss. }
      match goal with |- container_rel _ (existT ?l1 ?l2 ?l3) (existT ?r1 ?r2 ?r3) => 
        replace (existT r1 r2 r3) with (existT r1 l2
          (fun (i : C) (x : {a : A & BP (projT1 (fx a)) i}) =>
            projT2 (fy (projT1 x)) i 
              (eq_rect _ (fun u => @BP (projT1 x) u i) (projT2 x) _ (EQ_fxfy (projT1 x))))) 
      end; swap 1 2. {
        symmetry.
        apply eq_dep_eq_sigT. unshelve eapply JMeq_eq_dep. {
          extensionality a. ss.
        }
        apply jmeq_funext. intro c.
        eapply jmeq_funext3. {
          f_equal. extensionality a. rewrite EQ_fxfy. ss. }
        i. assert (projT1 a = projT1 b) as EQab_p1. {
          eapply JMeq_eq. eapply jmeq_projT1; ss.
          eapply jmeq_funext. i. rewrite EQ_fxfy. ss. }
        destruct a, b. ss. subst. eapply jmeq_f_equal.
        eapply (@JMeq_trans _ _ _ _ b _). 
        - unshelve eapply (jmeq_projT2 _ _ eq_refl _ _ _ _ _ JEQ).
          eapply jmeq_funext. i. rewrite EQ_fxfy. ss.
        - rectjm.
      }
      econs. i. destruct p. ss.
      specialize (Hyp x). inv Hyp.
      rename H into Hfx. rename H0 into Hfy.
      assert (projT1 (fx x) = s) as Hfx_p1. { 
        rewrite <- Hfx. ss. }
      assert (projT1 (fy x) = s) as Hfy_p1. { 
        rewrite <- Hfy. ss. }
      unshelve epose (_ : BP s i) as b0. { 
        rewrite <- Hfx_p1. exact b. }
      specialize (H1 i b0) as HR. clear H1.
      match goal with _ : R i ?xx ?yy |- R i ?xx' ?yy' => 
        replace yy' with yy; [replace xx' with xx; eauto |] end.
      + jm2eq. 
        unshelve eapply (jmeq_equal_f _ _ _ _ _ (f1 i) (projT2 (fx x) i)).
        * rewrite Hfx_p1. reflexivity.
        * i. reflexivity.
        * unshelve eapply (jmeq_equal_f_simple _ _ _ f1 (projT2 (fx x))).
          --i. rewrite Hfx_p1. reflexivity.
          --rewrite <- Hfx. ss.
        * unfold b0. rectjm.
      + jm2eq.
        unshelve eapply (jmeq_equal_f _ _ _ _ _ (f2 i) (projT2 (fy x) i)).
        * rewrite Hfy_p1. reflexivity.
        * i. reflexivity.
        * unshelve eapply (jmeq_equal_f_simple _ _ _ f2 (projT2 (fy x))).
          --i. rewrite Hfy_p1. reflexivity.
          --rewrite <-Hfy. ss.
        * rewrite <- EQ_fxfy. ss. unfold b0. rewrite <- Hfx_p1. ss.

    - intros. inv Hyp. 
      rename H0 into HR. rename H2 into EQfxfy.
      rename H1 into EQf0. apply projT2_existT_simp in EQf0.
      rename H3 into EQdep. apply eq_sigT_eq_dep in EQdep. apply eq_dep_JMeq in EQdep.
      pose proof (equal_f_dep EQfxfy) as EQfxfy'. pose proof (EQfxfy' a) as EQfxfy''. ss. 
      destruct (fx a) eqn:EQ_fxa. destruct (fy a) eqn:EQ_fya. ss. subst.
      econs. i. 
      unshelve epose proof (HR i _) as HR. {
        econs. rewrite EQ_fxa. exact p. }
      ss.
      match goal with HR: R i ?xh ?yh |- R i ?xg ?yg => replace xg with xh; [replace yg with yh; eauto |] end.
      + unshelve epose proof (jmeq_equal_f_simple _ _ _ _ _ _ EQdep i) as JMEQ.
        { i. ss. 
          match goal with |- (?T1 -> _) = (?T2 -> _) => assert (T1=T2) as EQ; [| rewrite EQ; reflexivity] end.
          f_equal. extensionality a1. rewrite EQfxfy'. reflexivity.
        }
        unshelve epose proof (jmeq_equal_f _ _ _ _ _ _ _ _ JMEQ
          (existT (fun a0 : A => BP (projT1 (fx a0)) i) a
            (eq_rect (existT (fun s : BS a => forall i0 : C, BP s i0 -> X i0) x1 x0)
              (fun c : Container (BP (a:=a)) X => BP (projT1 c) i) p
              (fx a) (eq_sym EQ_fxa)))
          _ _
        ) as JMEQ2.
        * f_equal. extensionality a0. rewrite EQfxfy'. ss. 
        * i. reflexivity. 
        * unshelve econs. apply a. rewrite EQ_fya. exact p. 
        * eapply nested_existT_JMeq; ss.
          --i. replace a1 with a2 by jm2eq. rewrite EQfxfy'. reflexivity.
          --rewrite EQ_fxa. rewrite EQ_fya. reflexivity.
        * ss. rewrite EQ_fya in JMEQ2. ss. jm2eq.
      + rewrite EQ_fxa. reflexivity.
  Qed.
  Next Obligation.
    extensionality a. symmetry. apply sigT_eta.
  Qed.
  Next Obligation.
    rewrite sigT_eta. f_equal.
    extensionality i. extensionality x.
    f_equal. symmetry. apply sigT_eta.
  Qed.

End DEP_FUN_CONTAINER.

Section OP_CONTAINER.

  Variable C : Type.
  Variable S1 : Type.
  Variable P1 : S1 -> C -> Type.

  Program Instance Op_Container
    : @NatIso _ _ _ (@Op_Functor _ (Container P1) _ )
              (Functor_Container (fun (s : op S1) i => match s with | udf => Empty_set | df s' => P1 s' i end)) :=
    Build_NatIso (Build_NatTr _ _
                 (fun X fx => match fx with | udf => existT _ udf (fun i H => match H with end)
                                            | df fx' => existT _ (df (projT1 fx')) (projT2 fx')
                                            end) _ _)
                 (fun X fx => match fx with | existT _ udf f => udf
                                            | existT _ (df s) f => df (existT _ s f)
                                            end) _ _.
  Next Obligation.
    uf_op. destruct fx; unfold sigTimply; simpl; f_equal.
    extensionality i. extensionality p. destruct p.
  Qed.
  Next Obligation.
    split; destruct fx, fy; intro; simpl in *; try contradiction; depdes H; try econs.
    - i. destruct p.
    - auto.
    - destruct nd, nd0. simpl in *. subst. depdes H0. econs. auto.
  Qed.
  Next Obligation.
    destruct fx; f_equal. destruct nd; reflexivity.
  Qed.
  Next Obligation.
    destruct gx; destruct x; f_equal.
    extensionality i. extensionality p. destruct p.
  Qed.

End OP_CONTAINER.

Section COPROD_CONTAINER.

  Variable C : Type.
  Variable S1 S2 : Type.
  Variable P1 : S1 -> C -> Type.
  Variable P2 : S2 -> C -> Type.

  Program Instance Coprod_Container
    : @NatIso _ _ _ (@Coprod_Functor _ (Container P1) (Container P2) _ _ )
              (Functor_Container (sum_rect _ P1 P2)) :=
    Build_NatIso (Build_NatTr _ _
                 (fun X x => match x return (Container (sum_rect _ P1 P2) X) with
                             | inl fx => existT _ (inl (projT1 fx)) (projT2 fx)
                             | inr gx => existT _ (inr (projT1 gx)) (projT2 gx)
                             end) _ _)
                 (fun X fx => match (projT1 fx) as s' return
                                    ((forall i, (sum_rect (fun _ => C -> Type) P1 P2 s') i -> X i)
                                     -> Container P1 X + Container P2 X) with
                              | inl s =>
                                fun x => inl (existT _ s x)
                              | inr s =>
                                fun x => inr (existT _ s x)
                              end (projT2 fx)) _ _.
  Next Obligation.
    destruct fx; reflexivity.
  Qed.
  Next Obligation.
    split; intro.
    - destruct fx, fy, H; constructor; apply H.
    - destruct fx, fy; try (inversion H; fail);
        apply CONTAINER_REL2; apply CONTAINER_REL2 in H; destruct H; simpl in *.
      + rewrite <- ((sum_eq_inl (projT1 c0) (inl (projT1 c))).(bij1) x) in H.
        simpl in *. exists (sum_eq_inl1 x). destruct c. simpl in *.
        destruct (sum_eq_inl1 x). apply H.
      + rewrite <- ((sum_eq_inr (projT1 c0) (inr (projT1 c))).(bij1) x) in H.
        simpl in *. exists (sum_eq_inr1 x). destruct c. simpl in *.
        destruct (sum_eq_inr1 x). apply H.
  Qed.
  Next Obligation.
    destruct fx; simpl; f_equal; symmetry; apply sigT_eta.
  Qed.
  Next Obligation.
    destruct gx. destruct x; reflexivity.
  Qed.

End COPROD_CONTAINER.

Section PROD_CONTAINER.

  Variable C : Type.
  Variable S1 S2 : Type.
  Variable P1 : S1 -> C -> Type.
  Variable P2 : S2 -> C -> Type.

  Program Instance Prod_Container
    : @NatIso _ _ _ (@Prod_Functor _ (Container P1) (Container P2) _ _ )
              (Functor_Container (fun s i => (P1 (fst s) i + P2 (snd s) i)%type)) :=
    Build_NatIso (Build_NatTr _ _
                 (fun X fx => existT _ (projT1 (fst fx), projT1 (snd fx))
                                     (fun i => sum_rect _ (projT2 (fst fx) i)
                                                        (projT2 (snd fx) i))) _ _)
                 (fun X fx => (existT _ (fst (projT1 fx))
                                      (fun i p => projT2 fx i (inl p)),
                               existT _ (snd (projT1 fx))
                                      (fun i p => projT2 fx i (inr p)))) _ _.
  Next Obligation.
    unfold sigTimply. simpl. f_equal.
    extensionality i. extensionality p. destruct p; reflexivity.
  Qed.
  Next Obligation.
    split.
    - intros [[s1 fx1 fy1 R1] [s2 fx2 fy2 R2]]. simpl. constructor.
      intros. destruct p; [apply R1 | apply R2].
    - intro CR. apply CONTAINER_REL2 in CR; destruct CR as [EQ HR]. ss. 
      destruct fx as [fx1 fx2]; destruct fy as [fy1 fy2]. ss.
      pose proof EQ as EQ'. inversion EQ' as [EQ1]. rename H into EQ2. clear EQ'. 
      destruct fx1, fx2, fy1, fy2. ss. subst.
      replace EQ with (@eq_refl _ (x,x1)) in * by apply UIP. ss.
      split; apply CONTAINER_REL2; ss.
      + exists eq_refl. i. specialize (HR i (inl p)). ss.
      + exists eq_refl. i. specialize (HR i (inr p)). ss.
  Qed.
  Next Obligation.
    rewrite surjective_pairing. f_equal; rewrite sigT_eta; f_equal.
  Qed.
  Next Obligation.
    destruct gx as [[s1 s2] f]. simpl in *. f_equal.
    extensionality i. extensionality p. destruct p; reflexivity.
  Qed.

End PROD_CONTAINER.

Section DEP_SUM_CONTAINER.

  Variable C A : Type.
  Variable BS : A -> Type.
  Variable BP : forall a, (BS a) -> C -> Type.

  Program Definition Dep_Sum_Container
    : @NatIso C _ _
              (Dep_sum_Functor (fun a => Container (@BP a)))
              (Functor_Container (fun (s : sigT BS) => BP (projT2 s)))
    :=
      Build_NatIso (Build_NatTr _ _
                   (fun X fx => existT _ (existT _ (projT1 fx) (projT1 (projT2 fx)))
                                       (projT2 (projT2 fx)))
                   (fun _ _ _ _ => eq_refl) _)
                   (fun X fx => existT _ (projT1 (projT1 fx))
                                       (existT _ (projT2 (projT1 fx)) (projT2 fx)))
                   _ _.
  Next Obligation.
    split; i; inv H.
    - ss. destruct fx0, fy0. ss. inv REL.
      apply projT2_existT_simp in H1, H3. subst. ss.
    - destruct fx, fy. ss. subst. apply projT2_existT_simp in H2, H4. subst.
      econs. ss. destruct c, c0. ss. subst. apply projT2_existT_simp in H5.
      subst. ss.
  Qed.
  Next Obligation.
    rewrite sigT_eta. f_equal. symmetry. apply sigT_eta.
  Qed.
  Next Obligation.
    destruct gx as [[a s] f]; reflexivity.
  Qed.

End DEP_SUM_CONTAINER.

Section COMP_CONTAINER.

  Variable C1 C2 : Type.

  Variable S1 : C2 -> Type.
  Variable P1 : forall c, S1 c -> C1 -> Type.

  Variable S2 : Type.
  Variable P2 : S2 -> C2 -> Type.

  Program Definition Comp_Container
    : @NatIso C1 _ _
              (@Comp_Functor _ _ (fun c => Container (@P1 c)) (Container P2) _ _)
              (Functor_Container (fun (s1 : sigT (fun s : S2 =>
                                 (forall (i : C2), P2 s i -> S1 i))) (j : C1) =>
                           sigT (fun (i : C2) => sigT (fun (p : P2 (projT1 s1) i) =>
                                                         P1 ((projT2 s1) i p) j))))
    :=
      Build_NatIso (Build_NatTr _ _
                   (fun X fx =>
                      existT _ (existT (fun s => forall i, P2 s i -> S1 i)
                                       (projT1 fx) (fun i p => projT1 (projT2 fx i p)))
                             (fun i p => projT2 (projT2 fx (projT1 p) (projT1 (projT2 p))) _
                                                (projT2 (projT2 p)))) _ _)
                   (fun X fx =>
                      existT _ (projT1 (projT1 fx))
                             (fun i p1 => existT _ (projT2 (projT1 fx) i p1)
                                                 (fun j p2 => projT2 fx j (existT _ i
                                                                                  (existT _ p1 p2)))))
                   _ _.
  Next Obligation.
    split.
    - intro Hyp. inv Hyp. rename H into Hyp. ss.
      assert (forall i p, projT1 (f1 i p) = projT1 (f2 i p)) as f1f2_p1. { 
        i. specialize (Hyp i p). inv Hyp. reflexivity. }
      assert (forall (i: C1) (p : {i0 : C2 & {p : P2 s i0 & P1 (projT1 (f1 i0 p)) i}}),
        P1 (projT1 (f1 (projT1 p) (projT1 (projT2 p)))) i =
        P1 (projT1 (f2 (projT1 p) (projT1 (projT2 p)))) i
      ) as f1f2_P1. { 
        i. destruct p. destruct s0. ss. rewrite f1f2_p1. reflexivity. }
      match goal with |- container_rel R _ (existT ?x1 ?x2 ?x3) => 
        replace (existT x1 x2 x3) with 
          (existT x1 
            (existT _ s (fun i p => projT1 (f1 i p)))
            (fun i p => 
              projT2 (f2 (projT1 p) (projT1 (projT2 p))) i (simple_cast (f1f2_P1 i p) (projT2 (projT2 p))))
          )
      end; swap 1 2. { 
        apply JMeq_eq. apply nested_existT_JMeq.
        { i. replace a1 with a2 by jm2eq. reflexivity. }
        { eq2jm_t. f_equal. extensionality i. extensionality p. rewrite f1f2_p1. reflexivity. }
        apply jmeq_funext. i.
        eapply jmeq_funext3. { 
          simpl. f_equal. extensionality i0. f_equal. extensionality p. rewrite f1f2_p1. reflexivity. }
        i. ss.
        assert (JMeq (fun i : C2 => {p : P2 s i & P1 (projT1 (f1 i p)) a}) 
          (fun i : C2 => {p : P2 s i & P1 (projT1 (f2 i p)) a})) as JMEQ_a0b. {
          apply jmeq_funext. i. eq2jm_t. f_equal.
          - i. rewrite H0. reflexivity.
          - extensionality p. rewrite f1f2_p1. reflexivity. 
        }
        assert (projT1 a0 = projT1 b) as EQ_a0b_p1. { 
          apply JMeq_eq. 
          unshelve eapply (jmeq_projT1 _ _ eq_refl _ _ JMEQ_a0b _ _ JEQ).
        }
        pose proof (jmeq_projT2 _ _ eq_refl _ _ JMEQ_a0b _ _ JEQ : JMeq (projT2 a0) (projT2 b)) as JMEQ_a0b_p2.
        destruct a0, b. ss. subst.
        assert (JMeq (fun p : P2 s x0 => P1 (projT1 (f1 x0 p)) a) 
          (fun p : P2 s x0 => P1 (projT1 (f2 x0 p)) a)) as JMEQ_s0s1. {
          apply jmeq_funext. i. eq2jm_t. f_equal.
          rewrite f1f2_p1. reflexivity.
        }
        assert (projT1 s0 = projT1 s1) as EQ_s0s1_p1.
        { apply JMeq_eq. 
          unshelve eapply (jmeq_projT1 _ _ eq_refl _ _ JMEQ_s0s1 _ _ JMEQ_a0b_p2).
        }
        destruct s0, s1. ss. subst.
        eq2jm_t. f_equal. apply JMeq_eq. 
        eapply JMeq_trans. 
        - apply simple_cast_good. 
        - apply (jmeq_projT2 _ _ eq_refl _ _ JMEQ_s0s1 _ _ JMEQ_a0b_p2).
      }
      econs. i. destruct p. ss. destruct s0. ss.
      pose proof (Hyp x x0) as H5. inversion H5. specialize (H1 i).
      rename H1 into HR. rename H into Hf1. rename H0 into Hf2.
      assert (projT1 (f1 x x0) = s0) as EQ2. { 
        rewrite <-Hf1. reflexivity. }
      subst.
      assert (projT2 (f1 x x0) = f0) as EQ3. 
      { apply JMeq_eq.
        unshelve eapply (jmeq_projT2 _ _ eq_refl _ _ _ (f1 x x0) 
          (existT (fun s : S1 x => forall i : C1, P1 s i -> X i) (projT1 (f1 x x0)) f0) _).
        - reflexivity. 
        - rewrite Hf1. reflexivity.
      }
      subst. 
      eapply eq_ind. apply HR. 
      jm2eq. unshelve eapply (jmeq_equal_f _ _ _ _ _ (f3 i) (projT2 (f2 x x0) i)).
      + rewrite f1f2_p1. reflexivity. 
      + simpl. reflexivity. 
      + unshelve eapply (jmeq_equal_f_simple _ _ _ f3 (projT2 (f2 x x0))).
        * i. rewrite f1f2_p1. reflexivity.
        * match type of Hf2 with ?T = _ => 
            unshelve eapply (jmeq_projT2 _ _ eq_refl _ _ _ T (f2 x x0)) 
          end.
        -- reflexivity. 
        -- rewrite Hf2. reflexivity. 
      + symmetry. apply simple_cast_good. 

    - intro Hyp. inv Hyp. ss. 
      rename f0 into fX. rename f2 into fY.
      rename H0 into HR. rename H1 into EQ_eTfX. rename H2 into fxfy_p1.
      rename H3 into EQ_fxfy_eT. rename H4 into EQ_eTfY.
      destruct fx, fy. ss. subst.
      apply projT2_existT_simp in EQ_eTfX, EQ_fxfy_eT. subst.
      assert (forall i p, projT1 (c i p) = projT1 (c0 i p)) as EQ_cc0_p1.
      { i. exact (equal_f (equal_f_dep EQ_fxfy_eT i) p). }
      clear EQ_fxfy_eT.
      econs. i. destruct (c i p) eqn:EQcip. destruct (c0 i p) eqn:EQc0ip.
      assert (x = x2). { 
        specialize (EQ_cc0_p1 i p). rewrite EQcip in EQ_cc0_p1. rewrite EQc0ip in EQ_cc0_p1. ss. }
      subst. econs. i.
      unshelve epose proof (HR i0 (existT _ i (existT _ p _))) as HR'. {
        simpl. rewrite EQcip. exact p0. }
      ss.
      match goal with
      | H : R _ ?a ?b |- R _ ?c ?d =>
        replace c with a; [replace d with b; auto |]
      end.
      + clear HR. apply eq_sigT_eq_dep in EQ_eTfY. apply eq_dep_JMeq in EQ_eTfY.
        assert (forall i2, {i1 : C2 & {p1 : P2 x0 i1 & P1 (projT1 (c i1 p1)) i2}} = 
          {i1 : C2 & {p1 : P2 x0 i1 & P1 (projT1 (c0 i1 p1)) i2}}) as EQ_ex_C2. 
        { i. f_equal. extensionality i1. f_equal. extensionality p1. rewrite EQ_cc0_p1. ss. }
        unshelve epose proof (jmeq_equal_f _ _ (eq_refl) _ _ _ _ _ EQ_eTfY i0 i0 (JMeq_refl)) as JMEQ_fY. { 
          i. replace a with b by jm2eq. ss. rewrite EQ_ex_C2. reflexivity. }
        unshelve epose proof (jmeq_equal_f _ _ (EQ_ex_C2 i0) _ _ _ _ _ JMEQ_fY ) as JMEQ_fY'. { 
          i. reflexivity. }
        ss. apply JMeq_eq. eapply JMeq_trans.
        * unshelve eapply (JMEQ_fY' _ (existT _ i (existT _ p _)) _).
          --simpl. rewrite EQc0ip. exact p0. 
          --eapply nested_existT_JMeq; try eapply JMeq_refl. { 
              i. replace a1 with a2 by jm2eq. f_equal. extensionality p1. rewrite EQ_cc0_p1. ss. }
            eapply nested_existT_JMeq; try eapply JMeq_refl. { 
              i. replace a1 with a2 by jm2eq. f_equal. apply EQ_cc0_p1. }
            eapply (@JMeq_trans _ _ _ _ p0 _); rectjm.
        * ss. rewrite EQc0ip. ss.
      + rewrite EQcip. ss. 
  Qed.
  Next Obligation.
    rewrite sigT_eta. f_equal.
    extensionality i. extensionality p1. symmetry. apply sigT_eta.
  Qed.
  Next Obligation.
    destruct gx as [[s1 s2] f]. simpl.
    rewrite sigT_eta. f_equal.
    extensionality i. extensionality p. simpl. f_equal.
    rewrite sigT_eta. f_equal.
    symmetry. apply sigT_eta.
  Qed.

End COMP_CONTAINER.

Section SUBST2_CONTAINER.

  Variable C0 C : Type.
  Variable T : C0 -> Type.
  Variable S1 : Type.
  Variable P1 : S1 -> C0 + C -> Type.

  Definition subst_shape : Type :=
    { s1 : S1 & forall i : C0, P1 s1 (inl i) -> T i }.
  Definition subst_degree : subst_shape -> C -> Type :=
    fun s' i => P1 (projT1 s') (inr i).

  Program Instance Subst2_Container
    : @NatIso _ _ _ (@Subst2_Functor _ _ (Container P1) T _)
              (Functor_Container subst_degree) :=
    Build_NatIso (Build_NatTr _ _
                 (fun X x => match x with | existT _ x y => existT (fun s : subst_shape => forall i : C, subst_degree s i -> X i) (existT _ x (fun i d => y (inl i) d)) (fun i X0 => y (inr i) X0) end) _ _)
                 (fun X fx => _) _ _.
  Next Obligation.
    destruct fx. ss.
  Qed.
  Next Obligation.
    destruct fx, fy. split; intro Hyp. 
    - depdes Hyp.
      match goal with 
        |- container_rel R (existT _ (existT _ _ ?yy') _) (existT _ (existT _ _ ?yy0') _) => 
        replace yy' with yy0' 
      end; swap 1 2. { 
        subst. extensionality i. extensionality d. specialize (H (inl i) d).
        depdes H. ss. }
      econs. i. specialize (H (inr i) p).
      depdes H. ss.
    - depdes Hyp. ss. econs. i. destruct i.
      + match goal with |- Subst2_rel _ _ _ _ _ ?yy1 ?yy2 => 
          replace yy1 with yy2 
        end; swap 1 2. { 
          epose proof (@equal_f_dep _ _ _ _ x c) as x'. 
          eapply equal_f. ss. }
        econs.
      + econs. specialize (H c p).
        match goal with _: R c _ ?xx1 |- R c _ ?xx2 => replace xx2 with xx1; eauto end.
        clear H.
        apply eq_sigT_eq_dep in H0. apply eq_dep_JMeq in H0.
        apply JMeq_eq.
        unshelve epose proof (jmeq_equal_f _ _ eq_refl _ _ _ _ _ H0 c c JMeq_refl).
        { i. ss. assert (a = b). { jm2eq. } subst. ss. }
        unshelve epose proof (jmeq_equal_f _ _ eq_refl _ _ _ _ _ H p p JMeq_refl); ss.
  Qed.
  Next Obligation.
    destruct fx. destruct x.
    exact (existT
      (fun s => forall i : C0 + C, P1 s i -> match i with
        | inl c0 => T c0
        | inr c => X c
      end)
      x (fun i => match i with | inl c => t c | inr c => x0 c end)).
  Defined.
  Next Obligation.
    destruct fx. unfold Subst2_Container_obligation_3.
    f_equal. extensionality i. destruct i; ss.
  Qed.
  Next Obligation.
    destruct gx. destruct x. unfold Subst2_Container_obligation_3. ss.
  Qed.

End SUBST2_CONTAINER.

Unset Implicit Arguments.