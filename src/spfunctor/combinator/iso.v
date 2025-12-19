Require Import uips.
(* Axioms *)
Require Import FunctionalExtensionality.
Require Import op_monad spbase.

Set Implicit Arguments.

Arguments shape {C} F {SPFunctor}.
Arguments degree {C} F {SPFunctor}.
Arguments NT {C F G H H0} NatTr {X} f.
Arguments NTinv {C F G H H0} NatIso {X} f.

Section DEP_FUN.

  Variable C A : Type.
  Variable (B: A -> (C -> Type) -> Type).
  Context `{forall (a : A), SFunctor (B a)}.

  Definition Dep_fun (X : C -> Type) := forall a, B a X.

  Program Definition Dep_fun_Functor : SFunctor Dep_fun
    := Build_SFunctor
         (Build_Functor _
         (fun _ _ f fx a => map f (fx a)))
         (fun _ _ R fx fy => forall (a : A), rel R (fx a) (fy a)).

End DEP_FUN.

Section DEP_FUN_TR.

  Variable C A : Type.
  Variable (B1 B2 : A -> (C -> Type) -> Type).
  Context `{forall (a : A), SFunctor (B1 a)}.
  Context `{forall (a : A), SFunctor (B2 a)}.

  Context `{forall (a : A), @NatTr _ (B1 a) (B2 a) _ _}.

  Program Definition Dep_Fun_Tr : @NatTr C _ _ (Dep_fun_Functor B1)
                                           (Dep_fun_Functor B2) :=
    Build_NatTr _ _
                 (fun X fx a => NT _ (fx a))
                 _ _.
  Next Obligation.
    extensionality a. apply MAP_EQUIV.
  Qed.
  Next Obligation.
    split; intros; apply (@REL_EQUIV _ _ _ _ _ (H1 a)); apply H2.
  Qed.

End DEP_FUN_TR.

Section DEP_FUN_ISO.

  Variable C A : Type.
  Variable (B1 B2 : A -> (C -> Type) -> Type).
  Context `{forall (a : A), SFunctor (B1 a)}.
  Context `{forall (a : A), SFunctor (B2 a)}.

  Context `{forall (a : A), @NatIso _ (B1 a) (B2 a) _ _}.

  Program Definition Dep_Fun_Iso : @NatIso C _ _ (Dep_fun_Functor B1)
                                           (Dep_fun_Functor B2) :=
    Build_NatIso (Dep_Fun_Tr B1 B2)
                 (fun X fx a => NTinv _ (fx a))
                 _ _.
  Next Obligation.
    extensionality a. apply BIJECTION1.
  Qed.
  Next Obligation.
    extensionality a. apply BIJECTION2.
  Qed.

End DEP_FUN_ISO.

Section COMP.

  Variable C1 C2 : Type.
  Variable F1 : C2 -> (C1 -> Type) -> Type.
  Variable F2 : (C2 -> Type) -> Type.

  Context `{SFunctor _ F2}.
  Context `{forall (i : C2), SFunctor (F1 i)}.

  Arguments map {C} F {Functor X Y}.
  Arguments rel {C} F {SFunctor X Y} R fx fy.

  Definition Comp (X : C1 -> Type) := F2 (fun (i : C2) => F1 i X).

  Program Definition Comp_Functor : SFunctor Comp
    := Build_SFunctor
         (Build_Functor _
         (fun _ _ f => map F2 (fun i x => map (F1 i) f x)))
         (fun X Y R => rel F2 (fun (i : C2) => rel (F1 i) R)).

End COMP.

Section COMP_TR1.

  Variable C1 C2 : Type.
  Variable F1 : C2 -> (C1 -> Type) -> Type.
  Variable F2 F2' : (C2 -> Type) -> Type.

  Context `{SFunctor _ F2}.
  Context `{SFunctor _ F2'}.
  Context `{forall (i : C2), SFunctor (F1 i)}.

  Arguments map {C} F {Functor X Y}.
  Arguments rel {C} F {SFunctor X Y} R fx fy.

  Context `{@NatTr _ F2 F2' _ _}.

  Program Definition Comp_Tr1 : @NatTr C1 _ _
                                         (@Comp_Functor _ _ F1 F2 _ _)
                                         (@Comp_Functor _ _ F1 F2' _ _) :=
    Build_NatTr _ _ (fun X => NT H2)
                 (fun X1 X2 f  => MAP_EQUIV _ _ (fun i => map (F1 i) f))
                 (fun X Y R => REL_EQUIV _ _ (fun i => rel (F1 i) R)).

End COMP_TR1.

Section COMP_ISO1.

  Variable C1 C2 : Type.
  Variable F1 : C2 -> (C1 -> Type) -> Type.
  Variable F2 F2' : (C2 -> Type) -> Type.

  Context `{SFunctor _ F2}.
  Context `{SFunctor _ F2'}.
  Context `{forall (i : C2), SFunctor (F1 i)}.

  Arguments map {C} F {Functor X Y}.
  Arguments rel {C} F {SFunctor X Y} R fx fy.

  Context `{@NatIso _ F2 F2' _ _}.

  Definition Comp_Iso1 : @NatIso C1 _ _
                                         (@Comp_Functor _ _ F1 F2 _ _)
                                         (@Comp_Functor _ _ F1 F2' _ _) :=
    Build_NatIso (@Comp_Tr1 _ _ _ _ _ _ _ _ _) (fun X => NTinv H2)
                 (fun X => BIJECTION1 (fun i => F1 i X))
                 (fun X => BIJECTION2 (fun i => F1 i X)).

End COMP_ISO1.

Section COMP_TR2.

  Variable C1 C2 : Type.
  Variable F1 F1' : C2 -> (C1 -> Type) -> Type.
  Variable CS : Type.
  Variable CP : CS -> C2 -> Type.

  Context `{forall (i : C2), SFunctor (F1 i)}.
  Context `{forall (i : C2), SFunctor (F1' i)}.

  Arguments map {C} F {Functor X Y}.
  Arguments rel {C} F {SFunctor X Y} R fx fy.

  Context `{forall (i : C2), @NatTr _ (F1 i) (F1' i) _ _}.

  Program Definition Comp_Tr2 : @NatTr C1 _ _
                                        (@Comp_Functor _ _ F1 (Container CP) _ _)
                                        (@Comp_Functor _ _ F1' (Container CP) _ _) :=
    Build_NatTr _ _
                 (fun X => map (Container CP) (fun i => NT (H1 i))) _ _.
  Next Obligation.
    unfold sigTimply. simpl. f_equal.
    extensionality i. extensionality p.
    apply MAP_EQUIV.
  Qed.
  Next Obligation.
    split; intro.
    - apply (MAP_REL_C _ _ (fun i => NT (H1 i)) (fun i => NT (H1 i))).
      apply REL_EQ_C with
          (R' := fun i x y => rel (F1' i) R (NT (H1 i) x) (NT (H1 i) y)) in H2.
      apply H2. apply (fun i => REL_EQUIV _ _ _).
    - apply (MAP_REL_C _ _ (fun i => NT (H1 i)) (fun i => NT (H1 i))) in H2.
      apply REL_EQ_C with
          (R' := fun i x y => rel (F1' i) R (NT (H1 i) x) (NT (H1 i) y)).
      apply (fun i => REL_EQUIV _ _ _). apply H2.
  Qed.

End COMP_TR2.

Section COMP_ISO2.

  Variable C1 C2 : Type.
  Variable F1 F1' : C2 -> (C1 -> Type) -> Type.
  Variable CS : Type.
  Variable CP : CS -> C2 -> Type.

  Context `{forall (i : C2), SFunctor (F1 i)}.
  Context `{forall (i : C2), SFunctor (F1' i)}.

  Arguments map {C} F {Functor X Y}.
  Arguments rel {C} F {SFunctor X Y} R fx fy.

  Context `{forall (i : C2), @NatIso _ (F1 i) (F1' i) _ _}.

  Program Definition Comp_Iso2 : @NatIso C1 _ _
                                        (@Comp_Functor _ _ F1 (Container CP) _ _)
                                        (@Comp_Functor _ _ F1' (Container CP) _ _) :=
    Build_NatIso (Comp_Tr2 _ _ _)
                 (fun X => map (Container CP) (fun i => NTinv (H1 i)))
                 _ _.
  Next Obligation.
    destruct fx. unfold sigTimply. simpl. f_equal.
    extensionality i. extensionality p.
    apply BIJECTION1.
  Qed.
  Next Obligation.
    destruct gx. unfold sigTimply. simpl. f_equal.
    extensionality i. extensionality p.
    apply BIJECTION2.
  Qed.

End COMP_ISO2.

Section OP.

  Variable C : Type.
  Variable (F : (C -> Type) -> Type).
  Context `{SFunctor _ F}.

  Definition Op (X : C -> Type) := op (F X)%type.

  Definition Op_Functor : SFunctor Op
    := Build_SFunctor (Build_Functor _ (fun X Y f => lift_m (map f)))
                     (fun _ _ R => lift_R (rel R)).

End OP.

Section OP_TR.

  Variable C : Type.
  Variable (F1 F2 : (C -> Type) -> Type).
  Context `{SFunctor _ F1}.
  Context `{SFunctor _ F2}.

  Context `{@NatTr _ F1 F2 _ _}.

  Program Instance Op_Tr : @NatTr _ _ _ (@Op_Functor _ F1 _)
                                    (@Op_Functor _ F2 _)
    := Build_NatTr _ _
                   (fun X => lift_m (NT _))
                   _ _.
  Next Obligation.
    uf_op. destruct fx; f_equal. apply MAP_EQUIV.
  Qed.
  Next Obligation.
    split; intro REL; destruct fx, fy; auto; simpl in *; apply REL_EQUIV; auto.
  Qed.

End OP_TR.

Section OP_ISO.

  Variable C : Type.
  Variable (F1 F2 : (C -> Type) -> Type).
  Context `{SFunctor _ F1}.
  Context `{SFunctor _ F2}.

  Context `{@NatIso _ F1 F2 _ _}.

  Program Instance Op_Iso : @NatIso _ _ _ (@Op_Functor _ F1 _)
                                      (@Op_Functor _ F2 _)
    := Build_NatIso (@Op_Tr _ _ _ _ _ _ )
                    (fun X => lift_m (NTinv _)) _ _.
  Next Obligation.
    uf_op. destruct fx; f_equal.
    rewrite BIJECTION1. reflexivity.
  Qed.
  Next Obligation.
    uf_op. destruct gx; f_equal.
    rewrite BIJECTION2. reflexivity.
  Qed.

End OP_ISO.

Section COPROD.

  Variable C : Type.
  Variable (F G : (C -> Type) -> Type).
  Context `{SFunctor _ F}.
  Context `{SFunctor _ G}.

  Definition Coprod (X : C -> Type) := (F X + G X)%type.

  Inductive Coprod_rel X Y (R : forall i : C, X i -> Y i -> Prop)
    : Coprod X -> Coprod Y -> Prop :=
  | coprod_rel_inl fx fy (REL : rel R fx fy) : Coprod_rel R (inl fx) (inl fy)
  | coprod_rel_inr gx gy (REL : rel R gx gy) : Coprod_rel R (inr gx) (inr gy)
  .

  Program Definition Coprod_Functor : SFunctor Coprod
    := Build_SFunctor (Build_Functor _ (fun X Y f x => match x return Coprod Y with
                                       | inl fx => inl (map f fx)
                                       | inr gx => inr (map f gx) end))
                     (fun X Y R x y =>
                        match x return Prop with
                        | inl fx =>
                          match y return Prop with
                          | inl fy => rel R fx fy
                          | inr gy => False end
                        | inr gx =>
                          match y return Prop with
                          | inl fy => False
                          | inr gy => rel R gx gy end
                        end).

End COPROD.

Section COPROD_TR.

  Variable C : Type.
  Variable (F1 G1 F2 G2 : (C -> Type) -> Type).
  Context `{SFunctor _ F1}.
  Context `{SFunctor _ G1}.
  Context `{SFunctor _ F2}.
  Context `{SFunctor _ G2}.

  Context `{@NatTr _ F1 F2 _ _}.
  Context `{@NatTr _ G1 G2 _ _}.

  Program Instance Coprod_Tr : @NatTr _ _ _ (@Coprod_Functor _ F1 G1 _ _ )
                                        (@Coprod_Functor _ F2 G2 _ _) :=
    Build_NatTr _ _
                 (fun X x => match x return (Coprod F2 G2 X) with
                             | inl fx => inl (NT _ fx)
                             | inr gx => inr (NT _ gx)
                             end) _ _.
  Next Obligation.
    destruct fx; f_equal; apply MAP_EQUIV.
  Qed.
  Next Obligation.
    destruct fx, fy; try reflexivity; apply REL_EQUIV.
  Qed.

End COPROD_TR.

Section COPROD_ISO.

  Variable C : Type.
  Variable (F1 G1 F2 G2 : (C -> Type) -> Type).
  Context `{SFunctor _ F1}.
  Context `{SFunctor _ G1}.
  Context `{SFunctor _ F2}.
  Context `{SFunctor _ G2}.

  Context `{@NatIso _ F1 F2 _ _}.
  Context `{@NatIso _ G1 G2 _ _}.

  Program Instance Coprod_Iso : @NatIso _ _ _ (@Coprod_Functor _ F1 G1 _ _ )
                                        (@Coprod_Functor _ F2 G2 _ _) :=
    Build_NatIso (@Coprod_Tr _ _ _ _ _ _ _ _ _ _ _)
                 (fun X x => match x return (Coprod F1 G1 X) with
                             | inl fx => inl (NTinv _ fx)
                             | inr gx => inr (NTinv _ gx)
                             end) _ _.
  Next Obligation.
    destruct fx; f_equal; apply BIJECTION1.
  Qed.
  Next Obligation.
    destruct gx; f_equal; apply BIJECTION2.
  Qed.

End COPROD_ISO.

Section BINCOPROD.

  Definition Bincoprod (X : bool -> Type) := (X true + X false)%type.

  Program Definition Bincoprod_Functor : SFunctor Bincoprod
    := Build_SFunctor (Build_Functor _ (fun X Y f x => match x with
                                          | inl x' => inl (f true x') | inr x' => inr (f false x') end))
                     (fun _ _ R x y => match x return Prop with
                     | inl fx =>
                       match y return Prop with
                       | inl fy => R true fx fy
                       | inr gy => False end
                     | inr gx =>
                       match y return Prop with
                       | inl fy => False
                       | inr gy => R false gx gy end
                     end).

End BINCOPROD.

Section BINCOPROD_TR.

  Program Instance Bincoprod_Tr : @NatTr _ _ _ (Bincoprod_Functor)
                                    (Functor_Container (fun (b1 : bool) (b2 : bool) => match b1, b2 with
                                      | true, true => unit
                                      | false, false => unit
                                      | true, false => Empty_set
                                      | false, true => Empty_set
                                      end))
    := Build_NatTr _ _
                   (fun X x => match x with
                     | inl x' => existT _ true (fun i _ => match i with | true => x' | false => False_rect _ _ end)
                     | inr x' => existT _ false (fun i _ => match i with | true => False_rect _ _ | false => x' end)
                     end)
                   _ _.
  Next Obligation.
    destruct y.
  Defined.
  Next Obligation.
    destruct y.
  Defined.
  Next Obligation.
    destruct fx; unfold sigTimply; f_equal; extensionality i; destruct i; extensionality p; destruct p; f_equal.
  Qed.
  Next Obligation.
    split; intro REL; destruct fx, fy; try contradiction.
    - econstructor. intros. destruct i; destruct p; auto.
    - econstructor. intros. destruct i; destruct p; auto.
    - inversion REL; subst. specialize (H0 true tt).
      pose proof (projT2_eq (eq_sym H1)) as H1'. pose proof (projT2_eq (eq_sym H2)) as H2'. simpl in *.
      assert (H1'EQ : projT1_eq (eq_sym H1) = eq_refl) by apply bool_eq_uip'. 
      rewrite H1'EQ in H1'; clear H1'EQ.
      assert (H2'EQ : projT1_eq (eq_sym H2) = eq_refl) by apply bool_eq_uip'. 
      rewrite H2'EQ in H2'; clear H2'EQ.
      simpl in *.
      rewrite <- H1' in H0. rewrite <- H2' in H0. auto.
    - inversion REL.
    - inversion REL.
    - inversion REL; subst. specialize (H0 false tt).
      pose proof (projT2_eq (eq_sym H1)) as H1'. pose proof (projT2_eq (eq_sym H2)) as H2'. simpl in *.
      assert (H1'EQ : projT1_eq (eq_sym H1) = eq_refl) by apply bool_eq_uip'. 
      rewrite H1'EQ in H1'; clear H1'EQ.
      assert (H2'EQ : projT1_eq (eq_sym H2) = eq_refl) by apply bool_eq_uip'. 
      rewrite H2'EQ in H2'; clear H2'EQ.
      simpl in *.
      rewrite <- H1' in H0. rewrite <- H2' in H0. auto.
  Qed.

End BINCOPROD_TR.

Section BINCOPROD_ISO.

  Program Instance Bincoprod_Iso : @NatIso _ _ _ (Bincoprod_Functor)
                                      (Functor_Container (fun (b1 : bool) (b2 : bool) => match b1, b2 with
                                      | true, true => unit
                                      | false, false => unit
                                      | true, false => Empty_set
                                      | false, true => Empty_set
                                      end))
    := Build_NatIso (Bincoprod_Tr)
                    (fun X x => match x with
                      | existT _ true x' => inl (x' true tt)
                      | existT _ false x' => inr (x' false tt)
                    end) _ _.
  Next Obligation.
    destruct fx; reflexivity.
  Qed.
  Next Obligation.
    destruct gx; destruct x; f_equal; extensionality i; destruct i; extensionality p; destruct p; f_equal.
  Qed.

End BINCOPROD_ISO.

Section PROD.

  Variable C : Type.
  Variable (F G : (C -> Type) -> Type).
  Context `{SFunctor _ F}.
  Context `{SFunctor _ G}.

  Definition Prod (X : C -> Type) := (F X * G X)%type.

  Program Definition Prod_Functor : SFunctor Prod
    := Build_SFunctor (Build_Functor _ (fun X Y f x => (map f (fst x), map f (snd x))))
                     (fun _ _ R x y => rel R (fst x) (fst y)/\ rel R (snd x) (snd y)).

End PROD.

Section PROD_TR.

  Variable C : Type.
  Variable (F1 G1 F2 G2 : (C -> Type) -> Type).
  Context `{SFunctor _ F1}.
  Context `{SFunctor _ G1}.
  Context `{SFunctor _ F2}.
  Context `{SFunctor _ G2}.

  Context `{@NatTr _ F1 F2 _ _}.
  Context `{@NatTr _ G1 G2 _ _}.

  Program Instance Prod_Tr : @NatTr _ _ _ (@Prod_Functor _ F1 G1 _ _)
                                    (@Prod_Functor _ F2 G2 _ _)
    := Build_NatTr _ _
                   (fun X x => (NT _ (fst x), NT _ (snd x)))
                   _ _.
  Next Obligation.
    f_equal; apply MAP_EQUIV.
  Qed.
  Next Obligation.
    split; intro REL; destruct REL; split.
    - apply (@REL_EQUIV _ _ _ _ _ H3), H5.
    - apply (@REL_EQUIV _ _ _ _ _ H4), H6.
    - apply (@REL_EQUIV _ _ _ _ _ H3), H5.
    - apply (@REL_EQUIV _ _ _ _ _ H4), H6.
  Qed.

End PROD_TR.

Section PROD_ISO.

  Variable C : Type.
  Variable (F1 G1 F2 G2 : (C -> Type) -> Type).
  Context `{SFunctor _ F1}.
  Context `{SFunctor _ G1}.
  Context `{SFunctor _ F2}.
  Context `{SFunctor _ G2}.

  Context `{@NatIso _ F1 F2 _ _}.
  Context `{@NatIso _ G1 G2 _ _}.

  Program Instance Prod_Iso : @NatIso _ _ _ (@Prod_Functor _ F1 G1 _ _)
                                      (@Prod_Functor _ F2 G2 _ _)
    := Build_NatIso (@Prod_Tr _ _ _ _ _ _ _ _ _ _ _ )
                    (fun X x => (NTinv _ (fst x), NTinv _ (snd x))) _ _.
  Next Obligation.
    repeat rewrite BIJECTION1. symmetry. apply surjective_pairing.
  Qed.
  Next Obligation.
    repeat rewrite BIJECTION2. symmetry. apply surjective_pairing.
  Qed.

End PROD_ISO.

Section BINPROD.

  Definition Binprod (X : bool -> Type) := (X true * X false)%type.

  Program Definition Binprod_Functor : SFunctor Binprod
    := Build_SFunctor (Build_Functor _ (fun X Y f x => (f true (fst x), f false (snd x))))
                     (fun _ _ R x y => R true (fst x) (fst y) /\ R false (snd x) (snd y)).

End BINPROD.

Section BINPROD_TR.

  Program Instance Binprod_Tr : @NatTr _ _ _ (Binprod_Functor)
                                    (Functor_Container (fun (_ : unit) (_ : bool) => unit))
    := Build_NatTr _ _
                   (fun X x => existT _ tt (fun i _ => match i with | true => fst x | false => snd x end))
                   _ _.
  Next Obligation.
    unfold sigTimply.
    f_equal. extensionality i. extensionality p. destruct i; f_equal.
  Qed.
  Next Obligation.
    split; intro REL.
    - destruct REL. econstructor. intros. destruct i; auto.
    - inv REL. split; [specialize (H0 true tt) | specialize (H0 false tt)]; simpl in *; auto.
  Qed.

End BINPROD_TR.

Section BINPROD_ISO.

  Program Instance Binprod_Iso : @NatIso _ _ _ (Binprod_Functor)
                                      (Functor_Container (fun (_ : unit) (_ : bool) => unit))
    := Build_NatIso (Binprod_Tr)
                    (fun X x => (projT2 x true tt, projT2 x false tt)) _ _.
  Next Obligation.
    destruct fx. reflexivity.
  Qed.
  Next Obligation.
    destruct gx. simpl. f_equal. 
    - destruct x. reflexivity.
    - extensionality i. extensionality p. destruct p. destruct i; auto.
  Qed.

End BINPROD_ISO.

Section DEP_SUM.

  Variable C A : Type.
  Variable (B : A -> (C -> Type) -> Type).
  Context `{forall (a : A), SFunctor (B a)}.

  Definition Dep_sum (X : C -> Type) := sigT (fun a => B a X).

  Inductive Dep_sum_rel X Y (R : forall i : C, X i -> Y i -> Prop)
    : Dep_sum X -> Dep_sum Y -> Prop :=
  | dep_sum_rel a (fx : B a X) (fy : B a Y) (REL : rel R fx fy) :
      Dep_sum_rel R (existT _ a fx) (existT _ a fy)
  .

  Lemma DEP_SUM_REL X Y (R : forall i : C, X i -> Y i -> Prop) x y :
    Dep_sum_rel R x y <-> exists (e : projT1 y = projT1 x),
      rel R (projT2 x) (eq_rect (projT1 y) (fun a => B a Y) (projT2 y) (projT1 x) e).
  Proof.
    split; intro.
    - inversion H0. exists eq_refl. apply REL.
    - destruct x, y. destruct H0. simpl in *. subst. constructor.
      apply H0.
  Qed.

  Program Definition Dep_sum_Functor : SFunctor Dep_sum
    := Build_SFunctor (Build_Functor _
                     (fun _ _ f fx => existT _ (projT1 fx) (map f (projT2 fx))))
                     Dep_sum_rel.

End DEP_SUM.

Section DEP_SUM_TR.

  Variable C A : Type.
  Variable (B1 B2 : A -> (C -> Type) -> Type).
  Context `{forall (a : A), SFunctor (B1 a)}.
  Context `{forall (a : A), SFunctor (B2 a)}.

  Context `{forall (a : A), @NatTr _ (B1 a) (B2 a) _ _}.

  Program Definition Dep_sum_Tr : @NatTr _ _ _ (Dep_sum_Functor B1)
                                         (Dep_sum_Functor B2) :=
    Build_NatTr _ _
                (fun X fx => existT _ (projT1 fx) (NT _ (projT2 fx)))
                _ _.
  Next Obligation.
    f_equal. apply MAP_EQUIV.
  Qed.
  Next Obligation.
    split; intro; apply DEP_SUM_REL in H2; apply DEP_SUM_REL;
      destruct H2 as [e REL]; exists e; simpl in *.
    - apply (@REL_EQUIV _ _ _ _ _ (H1 _)) in REL.
      destruct fx, fy. simpl in *. destruct e. apply REL.
    - apply (@REL_EQUIV _ _ _ _ _ (H1 _)).
      destruct fx, fy. simpl in *. destruct e. apply REL.
  Qed.

End DEP_SUM_TR.

Section DEP_SUM_ISO.

  Variable C A : Type.
  Variable (B1 B2 : A -> (C -> Type) -> Type).
  Context `{forall (a : A), SFunctor (B1 a)}.
  Context `{forall (a : A), SFunctor (B2 a)}.

  Context `{forall (a : A), @NatIso _ (B1 a) (B2 a) _ _}.

  Program Definition Dep_sum_Iso : @NatIso _ _ _ (Dep_sum_Functor B1)
                                           (Dep_sum_Functor B2) :=
    Build_NatIso (Dep_sum_Tr _ _)
                 (fun X fx => existT _ (projT1 fx) (NTinv _ (projT2 fx))) _ _.
  Next Obligation.
    (* pattern fx at 17. *)
    rewrite sigT_eta. f_equal.
    apply BIJECTION1.
  Qed.
  Next Obligation.
    (* pattern gx at 17. *)
    rewrite sigT_eta. f_equal.
    apply BIJECTION2.
  Qed.

End DEP_SUM_ISO.

Section SUBST2.

  Variable C0 C : Type.
  Variable (F : (C0 + C -> Type) -> Type).
  Variable T : (C0 -> Type).

  Context `{SPF : SFunctor _ F}.

  Definition Subst2 (X : C -> Type) : Type :=
                              F (fun (i : C0 + C) =>
                               match i with
                               | inl c0 => T c0
                               | inr c => X c
                               end).

  Variant Subst2_rel X Y (R : forall i : C, X i -> Y i -> Prop)
    : forall i : C0 + C,
    match i with
    | inl c0 => T c0
    | inr c => X c
    end ->
    match i with
    | inl c0 => T c0
    | inr c => Y c
    end -> Prop :=
  | subst2_rel_left (a : C0) (fxy : T a) :
      Subst2_rel X Y R (inl a) fxy fxy
  | subst2_rel_right (b : C) (fx : X b) (fy : Y b) (REL : R _ fx fy) :
      Subst2_rel X Y R (inr b) fx fy
  .

  Definition Subst2_Functor : SFunctor Subst2
    := Build_SFunctor (Build_Functor _
                     (fun T1 T2 f fx => (SPF.(Fnt).(@map _ _)
                        (fun i' : C0 + C => match i' with
                          | inl c0 => T c0
                          | inr c => T1 c
                        end)
                        (fun i' : C0 + C => match i' with
                          | inl c0 => T c0
                          | inr c => T2 c
                        end)
                        (fun i' : C0 + C => match i' with | inl i0 => id | inr i1 => f i1 end)
                        fx))
                     )
                     (fun T1 T2 R fx fy => (SPF.(@rel _ _)
                        (fun i' : C0 + C => match i' with
                          | inl c0 => T c0
                          | inr c => T1 c
                        end)
                        (fun i' : C0 + C => match i' with
                          | inl c0 => T c0
                          | inr c => T2 c
                        end)
                        (Subst2_rel _ _ R)
                        fx fy
                        )
                      ).

End SUBST2.

Section SUBST2_TR.

  Variable C0 C : Type.
  Variable (F1 F2 : (C0 + C -> Type) -> Type).
  Variable T : (C0 -> Type).

  Context `{SPF1 : SFunctor _ F1}.
  Context `{SPF2 : SFunctor _ F2}.
  Context `{TR : @NatTr _ F1 F2 _ _}.

  Program Definition Subst2_Tr : @NatTr _ _ _ (@Subst2_Functor C0 C F1 T _)
                                         (@Subst2_Functor C0 C F2 T _) :=
    Build_NatTr _ _
                (fun X fx => NT TR fx)
                _ _.
  Next Obligation.
    rewrite MAP_EQUIV. reflexivity.
  Qed.
  Next Obligation.
    split; intro.
    - apply (@REL_EQUIV _ _ _ _ _ TR). auto.
    - apply (@REL_EQUIV _ _ _ _ _ TR) in H. auto.
  Qed.

End SUBST2_TR.

Section SUBST2_ISO.

  Variable C0 C : Type.
  Variable (F1 F2 : (C0 + C -> Type) -> Type).
  Variable T : (C0 -> Type).

  Context `{SPF1 : SFunctor _ F1}.
  Context `{SPF2 : SFunctor _ F2}.
  Context `{ISO : @NatIso _ F1 F2 _ _}.

  Program Definition Subst2_Iso : @NatIso _ _ _ (@Subst2_Functor C0 C F1 T _)
                                           (@Subst2_Functor C0 C F2 T _) :=
    Build_NatIso (@Subst2_Tr _ _ _ _ _ _ _ (ISO.(Tr)))
                 (fun X fx => NTinv ISO fx) _ _.
  Next Obligation.
    apply (ISO).(BIJECTION1).
  Qed.
  Next Obligation.
    apply (ISO).(BIJECTION2).
  Qed.

End SUBST2_ISO.

Unset Implicit Arguments.