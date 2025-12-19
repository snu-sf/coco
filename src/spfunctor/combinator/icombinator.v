Require Import spbase iso container_combinator.
(* Axioms *)
Require Import FunctionalExtensionality JMeq Eqdep.

Set Implicit Arguments.

Arguments shape {C} F {SPFunctor}.
Arguments degree {C} F {SPFunctor}.
Arguments NT {C F G H H0} NatTr {X} f.
Arguments NTinv {C F G H H0} NatIso {X} f.
Arguments ISO {C F} SPFunctor.
Arguments NatIso {C F G} H H0.
Arguments Transitive_NatIso {C F G H FnF FnG FnH} H0 H1.

Section IDENT.

  Variable C : Type.
  Variable i : C.

  Definition Ident (X : C -> Type) := X i.

  Inductive Ident_eq (X : C -> Type) (x : Ident X) :
    forall i, X i -> Prop :=
  | Ident_eq_refl : Ident_eq X x i x.

  Definition Ident_Functor : SFunctor Ident
    := Build_SFunctor (Build_Functor _ (fun _ _ f => f i)) (fun _ _ R => @R i).

  Global Program Instance Ident_SPF : SPFunctor Ident
    := @Build_SPFunctor _ _ Ident_Functor unit (fun _ j => i = j)
                        (Build_NatIso (Build_NatTr _ _
                                      (fun X fx =>
                                         (existT _ tt
                                                 (fun j EQ => eq_rect i X fx j EQ))) _ _)
                                      (fun X gx => projT2 gx i eq_refl)
                                      _ _).
  Next Obligation.
    compute. f_equal.
    extensionality i0. extensionality e.
    destruct e. reflexivity.
  Qed.
  Next Obligation.
    split; intros.
    - constructor. intros.
      destruct p. apply H.
    - inversion H. subst. apply (H1 i eq_refl).
  Qed.
  Next Obligation.
    compute. destruct gx. destruct x. f_equal.
    extensionality i0. extensionality e.
    destruct e. reflexivity.
  Qed.

End IDENT.

Section UNIDENT.

  Definition Unident (X : unit -> Type) := X tt.

  Global Program Instance Unident_SPF : SPFunctor (Unident) := Ident_SPF tt.

End UNIDENT.

Section CONST.

  Variable C D : Type.

  Definition Const (X : C -> Type) := D.

  Definition Const_Functor : SFunctor Const
    := Build_SFunctor  (Build_Functor _ (fun _ _ _ => @id D))
                      (fun _ _ _ => eq).

  Global Program Instance Const_SPF : SPFunctor Const
    := @Build_SPFunctor _ _ Const_Functor D (fun _ _ => False)
                        (Build_NatIso (Build_NatTr _ _
                                      (fun _ fx => existT _ fx (fun _ => False_rect _))
                                      _ _)
                                      (fun _ => @projT1 _ _) _ _).
  Next Obligation.
    compute. f_equal.
    extensionality i. extensionality x. destruct x.
  Qed.
  Next Obligation.
    split; compute; intros.
    - destruct H. apply Container_rel.
      intros. destruct p.
    - inversion H. reflexivity.
  Qed.
  Next Obligation.
    destruct gx.
    compute. f_equal.
    extensionality i. extensionality f. destruct f.
  Qed.

End CONST.

Section OP.

  Variable C : Type.
  Variable (F : (C -> Type) -> Type).
  Context `{SPF_F : SPFunctor _ F}.

  Global Program Instance Op_SPF : SPFunctor (uFct_nv F) :=
    @Build_SPFunctor _ _ (@Op_Functor _ F Fn) _ _
                     (Transitive_NatIso
                        (@Op_Iso _ _ _ _ _ (ISO SPF_F))
                        (Op_Container (degree F))).

End OP.

Section PROD.

  Variable C : Type.
  Variable (F G : (C -> Type) -> Type).
  Context `{SPF_F : SPFunctor _ F}.
  Context `{SPF_G : SPFunctor _ G}.

  Global Program Instance Prod_SPF : SPFunctor (Prod F G) :=
    @Build_SPFunctor _ _ (@Prod_Functor _ F G Fn Fn) _ _
                     (Transitive_NatIso
                        (@Prod_Iso _ _ _ _ _ _ _ _ _ (ISO SPF_F) (ISO SPF_G))
                        (Prod_Container (degree F) (degree G))).

End PROD.

Section BINPROD.

  Global Program Instance Binprod_SPF : SPFunctor (Binprod) :=
    @Build_SPFunctor _ _ Binprod_Functor _ _ Binprod_Iso.

End BINPROD.

Section COPROD.

  Variable C : Type.
  Variable (F G : (C -> Type) -> Type).
  Context `{SPF_F : SPFunctor _ F}.
  Context `{SPF_G : SPFunctor _ G}.

  Global Program Instance Coprod_SPF : SPFunctor (Coprod F G) :=
    @Build_SPFunctor _ _ (@Coprod_Functor _ F G Fn Fn) _ _
                     (Transitive_NatIso
                        (@Coprod_Iso _ _ _ _ _ _ _ _ _ (ISO SPF_F) (ISO SPF_G))
                        (Coprod_Container (degree F) (degree G))).

End COPROD.

Section BINCOPROD.

  Global Program Instance Bincoprod_SPF : SPFunctor (Bincoprod) :=
    @Build_SPFunctor _ _ Bincoprod_Functor _ _ Bincoprod_Iso.

End BINCOPROD.

Section DEP_FUN.

  Variable C A : Type.
  Variable (B: A -> (C -> Type) -> Type).
  Context `{SPF_F : forall (a : A), SPFunctor (B a)}.

  Global Program Instance Dep_fun_SPF : SPFunctor (Dep_fun B) :=
    @Build_SPFunctor _ _ (@Dep_fun_Functor _ _ B (fun a => Fn)) _ _
                     (Transitive_NatIso
                        (@Dep_Fun_Iso _ _ _ _ _ _ (fun a => ISO (SPF_F a)))
                        (Dep_Fun_Container _ (fun a : A => degree (B a)))).

End DEP_FUN.

Section DEP_SUM.

  Variable C A : Type.
  Variable (B: A -> (C -> Type) -> Type).
  Context `{SPF_F : forall (a : A), SPFunctor (B a)}.

  Global Program Instance Dep_sum_SPF : SPFunctor (Dep_sum B) :=
    @Build_SPFunctor _ _ (@Dep_sum_Functor _ _ B (fun a => Fn)) _ _
                     (Transitive_NatIso
                        (@Dep_sum_Iso _ _ _ _ _ _ (fun a => ISO (SPF_F a)))
                        (Dep_Sum_Container _ (fun a : A => degree (B a)))).

End DEP_SUM.

Section COMP.

  Variable C1 C2 : Type.
  Variable F1 : C2 -> (C1 -> Type) -> Type.
  Variable F2 : (C2 -> Type) -> Type.

  Context `{SPF_F2 : SPFunctor _ F2}.
  Context `{SPF_F1 : forall (i : C2), SPFunctor (F1 i)}.

  Global Program Instance Comp_SPF : SPFunctor (Comp F1 F2) :=
    @Build_SPFunctor _ _ (@Comp_Functor _ _ _ _ Fn (fun i => Fn)) _ _
                     (Transitive_NatIso (Transitive_NatIso
                                           (@Comp_Iso1 _ _ F1 _ _ _ _ _ (ISO SPF_F2))
                                           (@Comp_Iso2 _ _ F1 _ _ (degree F2) _ _
                                                       (fun i => ISO (SPF_F1 i))))
                                        (Comp_Container _ (fun i => degree (F1 i)) (degree F2))).

End COMP.

Section COMP_PROP.
  Variable C1 C2 C3 : Type.
  Variable F1 : C2 -> (C1 -> Type) -> Type.
  Variable F2 : C3 -> (C2 -> Type) -> Type.
  Variable F3 : (C3 -> Type) -> Type.

  Context `{SPF_F3 : SPFunctor _ F3}.
  Context `{SPF_F2 : forall (i : C3), SPFunctor (F2 i)}.
  Context `{SPF_F1 : forall (i : C2), SPFunctor (F1 i)}.

  (* WRONG in this form, sound only as SFunctor, not SPFunctor *)
  (* Theorem Comp_SPF_ASSOC :
    (@Comp_SPF _ _ (fun c3 => Comp F1 (F2 c3)) F3 SPF_F3 (fun c3 => @Comp_SPF _ _ (fun c2 => F1 c2) (F2 c3) (SPF_F2 c3) _)) =
    (@Comp_SPF _ _ F1 _ (@Comp_SPF _ _ F2 F3 SPF_F3 _) _). *)

End COMP_PROP.

Section EXPN.

  Variable C D : Type.
  Variable F : (C -> Type) -> Type.
  Context `{SPFunctor _ F}.

  Definition Expn (X : C -> Type) := (D -> F X).

  Global Instance Expn_SPF : SPFunctor Expn := Dep_fun_SPF (fun d : D => F).

End EXPN.

Section UNEXPN.

  Variable D : Type.

  Definition Unexpn (X : unit -> Type) := (D -> X tt).

  Global Instance Unexpn_SPF : SPFunctor Unexpn := @Expn_SPF _ D _ (Ident_SPF tt).

End UNEXPN.

Section DEPFUN.

  Variable D : Type.

  Definition DepFun (X : D -> Type) := (forall d : D, X d).

  Global Instance DepFun_SPF : SPFunctor DepFun := Dep_fun_SPF (fun d : D => Ident d).

End DEPFUN.

Section DEPPAIR.

  Variable D : Type.

  Definition DepPair (X : D -> Type) := { d : D & X d }.

  Global Instance DepPair_SPF : SPFunctor DepPair := Dep_sum_SPF (fun d : D => Ident d).

End DEPPAIR.

Section SUBST.

  Variable C0 C : Type.
  Variable (F : (C0 + C -> Type) -> Type).
  Variable T : (C0 -> Type).

  Context `{SPFunctor _ F}.

  Definition Subst := (Comp (fun (i : C0 + C) =>
                               match i with
                               | inl c0 => @Const C (T c0)
                               | inr c => @Ident C c
                               end) F).

  Global Instance Subst_SPFunctor : SPFunctor Subst :=
    @Comp_SPF _ _ _ _ _
              (fun i : C0 + C =>
                 match i with
                 | inl c => Const_SPF C (T c)
                 | inr c => Ident_SPF c
                 end).

End SUBST.

Section SUBST2.

  Variable C0 C : Type.
  Variable (F : (C0 + C -> Type) -> Type).
  Variable T : (C0 -> Type).

  Context `{SPF_F : SPFunctor _ F}.

  Global Instance Subst2_SPFunctor : SPFunctor (@Subst2 C0 C F T) :=
        @Build_SPFunctor _ _ (@Subst2_Functor C0 C F T Fn) _ _
                     (Transitive_NatIso
                        (@Subst2_Iso _ _ _ _ _ _ _ (ISO SPF_F))
                        (@Subst2_Container C0 C T _ (degree F))).

End SUBST2.

Section DEPEND.

  Variable A B : Type.
  Variable f : A -> B.
  Variable (F : A -> (B -> Type) -> Type).
  Context `{forall a, SPFunctor (F a)}.

  Definition Depend (b : B) (X : B -> Type) :=
    sigT (fun a : A => ((F a X) * (f a = b))%type).

  Global Instance Depend_SPFunctor (b : B) : SPFunctor (Depend b) :=
    @Dep_sum_SPF _ _ _ (fun a => @Prod_SPF _ _ _ _ (Const_SPF B ((f a) = b))).

End DEPEND.

Arguments shape {C F SPFunctor}.
Arguments degree {C F SPFunctor}.
(* Arguments NT {C F G H H0 NatTr X}.
Arguments NTinv {C F G H H0 NatIso X}. *)

Unset Implicit Arguments.


Definition option_SPF {F} (SPF : SPFunctor F) : SPFunctor (fun X => unit + (F X))%type :=
  @Coprod_SPF unit _ _ (Const_SPF unit unit) SPF.