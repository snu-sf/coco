Require Import class.
From Coq Require Import RelationClasses Relation_Definitions.
Require Import sflib.
(* Axioms *)
From Coq Require Import FunctionalExtensionality.

Declare Scope op_scope.
Delimit Scope op_scope with op.

Variant op (A : Type) : Type :=
| udf
| df (nd : A)
.

Arguments udf {A}.
Arguments df {A}.

Theorem eq_df {A} (c1 c2 : A) :
  c1 = c2 <-> df c1 = df c2.
Proof.
  split; i; [subst | depdes H]; ss.
Qed.
Theorem eq_df_oneway1 {A} (c1 c2 : A) :
  df c1 = df c2 -> c1 = c2.
Proof.
  apply eq_df.
Qed.
Theorem eq_df_oneway2 {A} (c1 c2 : A) :
  c1 = c2 -> df c1 = df c2.
Proof.
  apply eq_df.
Qed.

Theorem diff_df {A} (c1 c2 : A) :
  c1 <> c2 <-> df c1 <> df c2.
Proof.
  split; i; intro; [depdes H0 | subst]; ss.
Qed.
Theorem diff_df_oneway1 {A} (c1 c2 : A) :
  df c1 <> df c2 -> c1 <> c2.
Proof.
  apply diff_df.
Qed.
Theorem diff_df_oneway2 {A} (c1 c2 : A) :
  c1 <> c2 -> df c1 <> df c2.
Proof.
  apply diff_df.
Qed.

Ltac eqdf_all :=
  repeat match goal with
  | H : df _ = df _ |- _ =>
    apply eq_df_oneway1 in H
  | |- df _ = df _ =>
    apply eq_df_oneway2
  end.
Ltac dfdf_concl :=
  match goal with
  | |- df _ <> df _ =>
    apply diff_df_oneway2
  end.
Ltac dfdf_hyp H :=
  match type of H with
  | df _ <> df _ =>
    apply diff_df_oneway1 in H
  end.
Ltac dfdf_all :=
  repeat match goal with
  | H : df _ <> df _ |- _ =>
    apply diff_df_oneway1 in H
  | |- df _ <> df _ =>
    apply diff_df_oneway2
  end.

Tactic Notation "eqdf" :=
  eqdf_all.
Tactic Notation "dfdf" :=
  dfdf_all.
Tactic Notation "dfdf" ident(H) :=
  dfdf_hyp H.
Tactic Notation "dfdf" ident(H1) ident(H2) :=
  dfdf_hyp H1; dfdf_hyp H2.

Definition op_to_option {A} (c : op A) : option A :=
  match c with
  | udf => None
  | df n => Some n
  end.
Definition option_to_op {A} (c : option A) : op A :=
  match c with
  | None => udf
  | Some n => df n
  end.
Coercion option_to_op : option >-> op.

Definition ret {A : Type} (x : A) : op A := df x.

Definition bind {A B : Type} (a : op A) (f : A -> op B) : op B :=
  match a with
    | df x => f x
    | udf => udf
  end.

Definition bind_s {A B : Type} (a : op A) (b : op B) : op B :=
  bind a (fun _ => b).

Notation "A >>= F" := (bind A F) (at level 42, left associativity).
Notation "F =<< A" := (bind A F) (at level 43, right associativity).
Notation "A >> B" := (bind_s A B) (at level 42, left associativity).

Definition fret {A: Type} {B} (f : forall (a : A), B a) (a : A) : op (B a) :=
  ret (f a).

Definition lift_m {A B : Type} (f : A -> B) (a: op A) : op B :=
  a >>= (fret f).

Definition ulift {F G : Type -> Type} (nt: forall X, F X -> G X) (X: Type) : op (F X) -> op (G X) :=
  lift_m (nt X).

Definition uliftC {C} {F G : (C -> Type) -> C -> Type}
  (nt: forall X i, F X i -> G X i)
  (X: C -> Type) (i : C) : op (F X i) -> op (G X i) :=
  lift_m (nt X i).

Definition bind' {A B : Type} (a : op A) (f : A -> B) : op B :=
  lift_m f a.

Notation "A >>>= F" := (bind' A F) (at level 42, left associativity).

Definition pdf {A} (a : op A) : Prop :=
  match a with
  | udf => False
  | df _ => True
  end.

Definition fpdf {X} {A} (f : X -> op A) : Prop :=
  forall x, pdf (f x).

Program Definition fpdf_base {X} {A} {f : X -> op A} (FPDF: fpdf f) (x : X) : A :=
  match (f x) with
  | udf => False_rect A _
  | df x' => x'
  end.
Next Obligation.
  pose (FPDF x). rewrite <- Heq_anonymous in p. auto.
Defined.
Lemma fpdf_base_fret {X} {A} {f : X -> op A} (FPDF: fpdf f) :
  fret (fpdf_base FPDF) = f.
Proof.
  extensionality x. destruct (f x) eqn: EQ_fx.
  - exfalso. pose proof (FPDF x) as F. rewrite EQ_fx in F. destruct F.
  - unfold fpdf_base, fret, ret.
    remember (fun Heq_anonymous : udf = f x => False_rect A (fpdf_base_obligation_1 X A f FPDF x Heq_anonymous)).
    clear Heqa. des_ifs.
Qed.

Definition lift_P {A} (P : A -> Prop) (a : op A) : Prop :=
  match a with
  | udf => False
  | df b => P b
  end.

Lemma lift_P_pdf {A} (P : A -> Prop) (a : op A)
  (LFT: lift_P P a) : pdf a.
Proof.
  destruct a; ss.
Qed.

Lemma lift_P_mon {A} (P Q : A -> Prop)
  (SUB: forall (a : A), P a -> Q a) :
  forall a (LFT: lift_P P a), lift_P Q a.
Proof.
  i. destruct a; ss. auto.
Qed.

Lemma lift_P_forall_mon {A I} (P : I -> A -> Prop) (Q: A -> Prop)
  (INH: inhabited I)
  (SUB: forall (a : A), (forall i : I, P i a) -> Q a) :
  forall a (LFT: forall i : I, lift_P (P i) a), lift_P Q a.
Proof.
  i. destruct a; ss; auto.
  inv INH. auto.
Qed.

Definition lift_P2 {A B} (P : A -> B -> Prop) (a : op A) (b : op B) : Prop :=
  match a, b with
  | df a, df b => P a b
  | _, _ => False
  end.

Lemma lift_P2_pdf {A B} (P : A -> B -> Prop) (a : op A) (b : op B)
  (LFT: lift_P2 P a b) : pdf a /\ pdf b.
Proof.
  destruct a, b; ss.
Qed.

Lemma lift_P2_mon {A B} (P Q : A -> B -> Prop)
  (SUB: forall (a : A) (b : B), P a b -> Q a b) :
  forall a b (LFT: lift_P2 P a b), lift_P2 Q a b.
Proof.
  i. destruct a, b; ss. auto.
Qed.

Lemma lift_P_lift_P2 {A} (P : A -> Prop) (Q : A -> A -> Prop)
  (SUB: forall (a : A), P a -> Q a a) :
  forall a (LFT: lift_P P a), lift_P2 Q a a.
Proof.
  i. destruct a; ss. auto.
Qed.

Lemma lift_P2_lift_P {A} (P : A -> Prop) (Q : A -> A -> Prop)
  (SUB: forall (a : A), Q a a -> P a) :
  forall a (LFT: lift_P2 Q a a), lift_P P a.
Proof.
  i. destruct a; ss. auto.
Qed.

Definition lift_R {A B} (P : A -> B -> Prop) (a : op A) (b : op B) : Prop :=
  match a, b with
  | df a, df b => P a b
  | udf, udf => True
  | _, _ => False
  end.

Variant lift_fP {A B} (P : (A -> B) -> Prop) (f : A -> op B) : Prop :=
  | _lift_fP (f' : A -> B) (FEQ : f = fret f') (Pf : P f') : lift_fP P f.

Lemma lift_fP_pdf {A B} (P : (A -> B) -> Prop) (f : A -> op B)
  (LFT: lift_fP P f) : fpdf f.
Proof.
  depdes LFT. rewrite FEQ. ss.
Qed.

Lemma lift_fP_mon {A B} (P Q : (A -> B) -> Prop)
  (SUB: forall (f : A -> B), P f -> Q f) :
  forall f (LFT: lift_fP P f), lift_fP Q f.
Proof.
  i. depdes LFT. rewrite FEQ. econs; eauto.
Qed.

Lemma lift_fP_forall_mon {A B I} (P : I -> (A -> B) -> Prop) (Q: (A -> B) -> Prop)
  (INH: inhabited I)
  (SUB: forall (f : A -> B), (forall i : I, P i f) -> Q f) :
  forall f (LFT: forall i : I, lift_fP (P i) f), lift_fP Q f.
Proof.
  i. inv INH. destruct (LFT X). econs; eauto. apply SUB. i. destruct (LFT i).
  enough (f' = f'0). {subst. auto. }
  rewrite FEQ in FEQ0. extensionality x. unfold fret, ret in FEQ0.
  eapply equal_f with x in FEQ0. depdes FEQ0. ss.
Qed.

Tactic Notation "uf_op" :=
  unfold uliftC, lift_m, lift_R, bind, fret, ret in *.