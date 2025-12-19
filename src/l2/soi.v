Require Import l1all so.
From Coq Require Import RelationClasses Arith Lia Basics FunctionalExtensionality.
Require Import sflib.
(* Axioms *)
Require Import Classical.

Definition c2FunpI {I : Type} (C1 C2 : I -> CTT) (C3 C4 : CTT) : Type :=
  (cFunI C1 C2) -> (cFun C3 C4). (* mathematically, c2FunI with I2 = unit *)

Definition c2FunpI_to_c2FunI {I1 I2 : Type}
  {C1 C2 : I1 -> CTT} {C3 C4 : I2 -> CTT}
  (pIs : forall i2 : I2, c2FunpI C1 C2 (C3 i2) (C4 i2)) :
  c2FunI C1 C2 C3 C4 :=
  fun f i2 => pIs i2 f.
Notation "⩗" := (c2FunpI_to_c2FunI) (at level 0) : cocosym_scope.

Definition eq_productive_atI {I : Type} {C1 C2 : I -> CTT}
  (R : forall i, Rel2 (level (C1 i)) (level (C2 i)))
  i
  (n : level (C2 i))
  (f f' : cFunI C1 C2) : Prop :=
  forall (c c' : <[ C1 i ]>)
    (EQ: forall (m : level (C1 i)) (Rel : R i m n), eq_upto m c c'),
  eq_upto n (f i c) (f' i c').

Lemma eq_productive_atI_equiv {I} {C1 C2 : I -> CTT}
  (R : forall i, Rel2 (level (C1 i)) (level (C2 i)))
  i (n : level (C2 i))
  (f1 f2 : cFunI C1 C2) :
  eq_productive_atI R i n f1 f2 <->
  (productive_at (R i) n (f1 i) /\ (forall x, eq_upto n (f1 i x) (f2 i x))).
Proof.
  i. repeat split; ii.
  - etransitivity. eapply H. exact EQ.
    symmetry. eapply H. i. reflexivity.
  - eapply H. i. reflexivity.
  - des. etransitivity. eapply H. exact EQ.
    eapply H0.
Qed.

#[export] Program Instance eq_productive_atI_Transitive {I : Type} {C1 C2 : I -> CTT}
  R i n :
  Transitive (@eq_productive_atI I C1 C2 R i n).
Next Obligation.
  ii. etransitivity; eauto. apply H0. i; reflexivity.
Qed.

#[export] Program Instance eq_productive_atI_Symmetric {I : Type} {C1 C2 : I -> CTT}
  R i n :
  Symmetric (@eq_productive_atI I C1 C2 R i n).
Next Obligation.
  ii. symmetry. apply H. i. symmetry; auto.
Qed.

Theorem eq_productive_atI_eord_monotone {I : Type} {C1 C2 : I -> CTT} :
  forall (R1 R1' : forall i, Rel2 (level (C1 i)) (level (C2 i)))
  (MON: forall i m n, (R1 i m n) ->
    exists m', m <l= m' /\ R1' i m' n)
  i (n : level (C2 i))
  (f f' : cFunI C1 C2)
  (PROD12 : eq_productive_atI R1 i n f f'),
  eq_productive_atI R1' i n f f'.
Proof.
  i. unfold eq_productive_atI in *. i. apply PROD12. i.
  specialize (MON _ m _ Rel). des.
  eapply (eq_upto_mon). eapply MON. eapply EQ. ss.
Qed.

(* second order productive *)
Definition so_productive_atI {I1 I2 : Type} {C1 C2 : I1 -> CTT} {C3 C4 : I2 -> CTT}
  (R1 : forall i, Rel2 (level (C1 i)) (level (C2 i)))
  (R2 : forall i, Rel2 (level (C3 i)) (level (C4 i)))
  (Q : forall i1 i2, Rel2 (level (C2 i1)) (level (C4 i2)))
  i2 (n : level (C4 i2))
  (F : c2FunI C1 C2 C3 C4) : Prop :=
  forall (f f' : cFunI C1 C2)
    (EQ: forall i1 (m : level (C2 i1))
      (Rel : Q i1 i2 m n),
      eq_productive_atI R1 i1 m f f'),
    eq_productive_atI R2 i2 n (F f) (F f').

Definition so_productiveI {I1 I2 : Type} {C1 C2 : I1 -> CTT} {C3 C4 : I2 -> CTT}
  (R1 : forall i, Rel2 (level (C1 i)) (level (C2 i)))
  (R2 : forall i, Rel2 (level (C3 i)) (level (C4 i)))
  (Q : forall i1 i2, Rel2 (level (C2 i1)) (level (C4 i2)))
  (F : c2FunI C1 C2 C3 C4) : Prop :=
  forall i2 n, so_productive_atI R1 R2 Q i2 n F.

Definition so_productive_atpI {I : Type} {C1 C2 : I -> CTT} {C3 C4 : CTT}
  (R1 : forall i, Rel2 (level (C1 i)) (level (C2 i)))
  (R2 : Rel2 (level C3) (level C4))
  (Q : forall i, Rel2 (level (C2 i)) (level C4))
  (n : level C4)
  (F : c2FunpI C1 C2 C3 C4) : Prop :=
  forall (f f' : cFunI C1 C2)
    (EQ: forall i (m : level (C2 i))
      (Rel : Q i m n),
      eq_productive_atI R1 i m f f'),
    eq_productive_at R2 n (F f) (F f').

Definition so_productivepI {I : Type} {C1 C2 : I -> CTT} {C3 C4 : CTT}
  (R1 : forall i, Rel2 (level (C1 i)) (level (C2 i)))
  (R2 : Rel2 (level C3) (level C4))
  (Q : forall i, Rel2 (level (C2 i)) (level C4))
  (F : c2FunpI C1 C2 C3 C4) : Prop :=
  forall n, so_productive_atpI R1 R2 Q n F.

Lemma so_productivepI_to_so_productiveI {I1 I2 : Type}
  {C1 C2 : I1 -> CTT} {C3 C4 : I2 -> CTT}
  (R1 : forall i, Rel2 (level (C1 i)) (level (C2 i)))
  (R2 : forall i, Rel2 (level (C3 i)) (level (C4 i)))
  (Q : forall i1 i2, Rel2 (level (C2 i1)) (level (C4 i2)))
  (pIs : forall i2 : I2, c2FunpI C1 C2 (C3 i2) (C4 i2))
  (PROD : forall i2, so_productivepI R1 (R2 i2) (fun i1 => Q i1 i2) (pIs i2)) :
  so_productiveI R1 R2 Q (c2FunpI_to_c2FunI pIs).
Proof.
  ss.
Qed.
Lemma so_productiveI_to_so_productivepI {I1 I2 : Type}
  {C1 C2 : I1 -> CTT} {C3 C4 : I2 -> CTT}
  (R1 : forall i, Rel2 (level (C1 i)) (level (C2 i)))
  (R2 : forall i, Rel2 (level (C3 i)) (level (C4 i)))
  (Q : forall i1 i2, Rel2 (level (C2 i1)) (level (C4 i2)))
  (pIs : forall i2 : I2, c2FunpI C1 C2 (C3 i2) (C4 i2))
  (PROD : so_productiveI R1 R2 Q (c2FunpI_to_c2FunI pIs)) :
  forall i2, so_productivepI R1 (R2 i2) (fun i1 => Q i1 i2) (pIs i2).
Proof.
  ss.
Qed.

(* inclusion *)
Theorem so_productiveI_inclusion {I1 I2 : Type} {C1 C2 : I1 -> CTT} {C3 C4 : I2 -> CTT} :
  forall R1 R2 Q1 Q2
  (F : c2FunI C1 C2 C3 C4)
  (INC : forall i1 i2, (Q1 i1 i2) =R> (Q2 i1 i2))
  (SPROD : so_productiveI R1 R2 Q1 F),
  so_productiveI R1 R2 Q2 F.
Proof.
  ii. eapply SPROD; ss.
  i. eapply EQ. unfold "=R>" in *. eauto.
Qed.

Theorem so_productive_atI_inclusion {I1 I2 : Type} {C1 C2 : I1 -> CTT} {C3 C4 : I2 -> CTT} :
  forall R1 R2 i2 n
  (Q1 Q2 : forall i1 i2, Rel2 (level (C2 i1)) (level (C4 i2)))
  (F : c2FunI C1 C2 C3 C4)
  (INC : forall i1 i2, Q1 i1 i2 =R> Q2 i1 i2)
  (SPROD : so_productive_atI R1 R2 Q1 i2 n F),
  so_productive_atI R1 R2 Q2 i2 n F.
Proof.
  ii. apply SPROD; ss.
  ii.
  apply EQ; ss.
  eapply INC; eauto.
Qed.
Theorem so_productive_atI_inclusion' {I1 I2 : Type} {C1 C2 : I1 -> CTT} {C3 C4 : I2 -> CTT} :
  forall R1 R2 i2 n
  (Q1 Q2 : forall i1 i2, Rel2 (level (C2 i1)) (level (C4 i2)))
  (F : c2FunI C1 C2 C3 C4)
  (INC : forall i1 i2 m n, Q1 i1 i2 m n /\ ~ n <l= level_bot -> Q2 i1 i2 m n)
  (SPROD : so_productive_atI R1 R2 Q1 i2 n F),
  so_productive_atI R1 R2 Q2 i2 n F.
Proof.
  ii.  destruct (classic (n <l= level_bot)).
  - eapply eq_upto_mon; eauto. eapply eq_upto_level_bot.
  - apply SPROD; ss.
    ii.
    apply EQ; ss.
    eapply INC; eauto.
Qed.

Theorem so_productiveI_inclusion_two {I1 I2 : Type} {C1 C2 : I1 -> CTT} {C3 C4 : I2 -> CTT} :
  forall R1 R2 R2' Q1 Q2
  (F : c2FunI C1 C2 C3 C4)
  (INC : forall i1 i2, (Q1 i1 i2) =R> (Q2 i1 i2))
  (INC_R : forall i, (R2 i) =R> (R2' i))
  (SPROD : so_productiveI R1 R2 Q1 F),
  so_productiveI R1 R2' Q2 F.
Proof.
  ii. unfold "=R>" in *. eapply SPROD; ss.
  i. eapply EQ. eauto.
  i. auto.
Qed.
Theorem so_productiveI_inclusion_two' {I1 I2 : Type} {C1 C2 : I1 -> CTT} {C3 C4 : I2 -> CTT} :
  forall R1 (R2 R2' : forall i, Rel2 (level (C3 i)) (level (C4 i))) Q1 Q2
  (F : c2FunI C1 C2 C3 C4)
  (INC : forall i1 i2, (Q1 i1 i2) =R> (Q2 i1 i2))
  (INC_R : forall i m n, (R2 i m n) ->
    exists (m' : level (C3 i)),
    (m <l= m' /\ R2' i m' n))
  (SPROD : so_productiveI R1 R2 Q1 F),
  so_productiveI R1 R2' Q2 F.
Proof.
  ii. unfold "=R>" in *. eapply SPROD.
  i. eapply EQ. eauto.
  i. specialize (INC_R _ m _ Rel). des.
  eapply (eq_upto_mon); eauto.
Qed.

Theorem so_productivepI_inclusion {I : Type} {C1 C2 : I -> CTT} {C3 C4 : CTT} :
  forall R1 R2 Q1 Q2
  (F : c2FunpI C1 C2 C3 C4)
  (INC : forall i, (Q1 i) =R> (Q2 i))
  (SPROD : so_productivepI R1 R2 Q1 F),
  so_productivepI R1 R2 Q2 F.
Proof.
  ii. eapply SPROD; ss.
  i. eapply EQ. unfold "=R>" in *. eauto.
Qed.

Theorem so_productive_atpI_inclusion' {I : Type} {C1 C2 : I -> CTT} {C3 C4 : CTT} :
  forall R1 R2 n
  (Q1 Q2 : forall i, Rel2 (level (C2 i)) (level C4))
  (F : c2FunpI C1 C2 C3 C4)
  (INC : forall i m n, Q1 i m n /\ ~n <l= level_bot -> Q2 i m n)
  (SPROD : so_productive_atpI R1 R2 Q1 n F),
  so_productive_atpI R1 R2 Q2 n F.
Proof.
  ii. destruct (classic (n <l= level_bot)).
  - eapply eq_upto_mon; eauto. eapply eq_upto_level_bot.
  - apply SPROD; ss.
    ii.
    apply EQ; ss.
    eapply INC; eauto.
Qed.

Theorem so_productivepI_inclusion_two {I : Type} {C1 C2 : I -> CTT} {C3 C4 : CTT} :
  forall R1 R2 R2' Q1 Q2
  (F : c2FunpI C1 C2 C3 C4)
  (SPROD : so_productivepI R1 R2 Q1 F)
  (INC : forall i, (Q1 i) =R> (Q2 i))
  (INC_R : R2 =R> R2'),
  so_productivepI R1 R2' Q2 F.
Proof.
  ii. unfold "=R>" in *. eapply SPROD; ss.
  i. eapply EQ. eauto.
  i. auto.
Qed.

Theorem so_productivepI_inclusion_two' {I : Type} {C1 C2 : I -> CTT} {C3 C4 : CTT} :
  forall R1 R2 R2' Q1 Q2
  (F : c2FunpI C1 C2 C3 C4)
  (SPROD : so_productivepI R1 R2 Q1 F)
  (INC : forall i, (Q1 i) =R> (Q2 i))
  (INC_R : R2 /R\ (fun _ n => ~ n <l= level_bot) =R> R2'),
  so_productivepI R1 R2' Q2 F.
Proof.
  ii. unfold "=R>" in *.
  destruct (classic (n <l= level_bot)).
  - eapply eq_upto_mon; eauto. eapply eq_upto_level_bot.
  - eapply SPROD; ss.
    i. eapply EQ. eauto.
    i. eapply EQ0. eapply INC_R. split; auto.
Qed.

Theorem so_productivepI_inclusion_two_Rsat {I : Type} {C1 C2 : I -> CTT} {C3 C4 : CTT} :
  forall R1 R2 R2' Q
  (F : c2FunpI C1 C2 C3 C4)
  (* (INC : forall i, (Q1 i) =R> (Q2 i)) *)
  (INC_R : R2 =Rsat> R2')
  (SPROD : so_productivepI R1 R2 Q F),
  so_productivepI R1 R2' Q F.
Proof.
  unfold so_productivepI, so_productive_atpI. i.
  eapply Rsat_eq_productive_at; eauto.
Qed.

Definition so_one_productiveI {I} {C D : I -> CTT}
  (p : forall i, Rel2 (level (C i)) (level (D i))) (F: c2FunI C D C D) :=
  so_productiveI p p (fun i1 i2 => uniformP_G (produce1)) F.

(* Function combinators *)

(* self *)
Definition spifself {I} {C1 C2 : I -> CTT} (i : I) : c2FunpI C1 C2 (C1 i) (C2 i) :=
  fun f => f i.

Theorem so_productivepI_self {I} {C1 C2 : I -> CTT} :
  forall R i
  (Q : forall i1, Rel2 (level (C2 i1)) (level (C2 i)))
  (Q_cond : eq =R> (Q i)),
  so_productivepI R (R i) Q (@spifself I C1 C2 i).
Proof.
  ii. eapply EQ; ss. eauto.
Qed.

(* independent *)
Definition spifindep {I : Type} {C1 C2 : I -> CTT} {C3 C4 : CTT} (f : cFun C3 C4) :
    c2FunpI C1 C2 C3 C4 :=
  fun _ => f.
Notation " λ-pi f " := (spifindep f)
  (at level 41, left associativity) : cocosym_scope.

Theorem so_productivepI_independent {I : Type} {C1 C2 : I -> CTT} {C3 C4 : CTT} :
  forall R0 R1 Q
  (f : cFun C3 C4)
  (PROD : productive R1 f),
  so_productivepI R0 R1 Q (@spifindep I C1 C2 C3 C4 f).
Proof.
  ii. eapply PROD. i.
  apply EQ0. ss.
Qed.

Theorem so_productivepI_independent_false {I : Type} {C1 C2 : I -> CTT} {C3 C4 : CTT} :
  forall R0 R1
  (f : cFun C3 C4)
  (PROD : productive R1 f),
  so_productivepI R0 R1 (fun _ _ _ => False) (@spifindep I C1 C2 C3 C4 f).
Proof.
  ii. eapply PROD. i. eapply EQ0. ss.
Qed.

(* grancncomposition *)
(*
Theorem so_productiveI_grancncomposition {I1 I2 I3 : Type} {C1 C2 : I1 -> CTT} {C3 C4 : I2 -> CTT} {C5 C6 : I3 -> CTT} :
  forall R1 R2 R2' R3 Q1 Q2
  (F1 : c2FunI C1 C2 C3 C4)
  (F2 : c2FunI C3 C4 C5 C6)
  (SPROD12 : so_productiveI R1 R2 Q1 F1)
  (SPROD23 : so_productiveI R2' R3 Q2 F2)
  (R_cond : forall i, R2 i =R> R2' i),
  so_productiveI R1 R3 (fun i1 i2 x y => exists j3, ((Q1 i1 j3) <.> (Q2 j3 i2)) x y) (fcompose F2 F1).
Proof.
  i. unfold so_productiveI. i. eapply so_productive_atI_grancncomposition; eauto.
Qed. *)

(* composition *)
Definition spifcompose {I} {C1 C2 : I -> CTT} {C3 C4 C5 : CTT}
    (F2 : c2FunpI C1 C2 C4 C5)
    (F1 : c2FunpI C1 C2 C3 C4) :
    c2FunpI C1 C2 C3 C5 :=
    fun f x => F2 f (F1 f x).
Notation " f ⊚2pi g " := (spifcompose f g)
  (at level 38, left associativity) : cocosym_scope.

Theorem so_productive_atpI_composition {I} {C1 C2 : I -> CTT} {C3 C4 C5 : CTT} :
  forall R0 R0' R1 R2 Q1 Q2 Q3
  (n : level C5)
  (F1 : c2FunpI C1 C2 C3 C4)
  (F2 : c2FunpI C1 C2 C4 C5)
  (SPROD12 : so_productivepI R0' R1 Q1 F1)
  (SPROD23 : so_productive_atpI R0 R2 Q3 n F2)
  (R_cond : forall i, (R0 i) =R> (R0' i))
  (Q_cond : forall i1, (Q1 i1) <.> R2 \R/ (Q3 i1) =R> (Q2 i1)),
  so_productive_atpI R0 (R1 <.> R2) Q2 n (spifcompose F2 F1).
Proof.
  ii. unfold "=R>", so_productivepI, so_productive_atpI, eq_productive_atI, eq_productive_at, "<.>", rel_composition in *.
  eapply SPROD23; i.
  - apply EQ; ss. eapply Q_cond. right; ss.
  - apply SPROD12; i.
    * apply EQ. eapply Q_cond. left. eauto. i. apply EQ1. eauto.
    * apply EQ0. eauto.
Qed.

Theorem so_productivepI_composition {I} {C1 C2 : I -> CTT} {C3 C4 C5 : CTT} :
  forall R0 R0' R1 R2 Q1 Q2 Q3
  (F1 : c2FunpI C1 C2 C3 C4)
  (F2 : c2FunpI C1 C2 C4 C5)
  (SPROD12 : so_productivepI R0' R1 Q1 F1)
  (SPROD23 : so_productivepI R0 R2 Q3 F2)
  (R_cond : forall i, (R0 i) =R> (R0' i))
  (Q_cond : forall i1, (Q1 i1) <.> R2 \R/ (Q3 i1) =R> (Q2 i1)),
  so_productivepI R0 (R1 <.> R2) Q2 (spifcompose F2 F1).
Proof.
  i. intros n. eapply so_productive_atpI_composition; eauto.
Qed.

(* map *)
Definition spifmap {I} {C1 C2 : I -> CTT} {C3 C4 : CTT}
    (ASPF : ASPFunctor unit)
    (F1 : c2FunpI C1 C2 C3 C4) :
    c2FunpI C1 C2 (cttNode unit (build_CTTOp ASPF) (fun _ => C3)) (cttNode unit (build_CTTOp ASPF) (fun _ => C4)) :=
  fun f => fmap ASPF (F1 f).

Theorem so_productive_atpI_fmap {I} {C1 C2 : I -> CTT} {C3 C4 : CTT}
  (ASPF : ASPFunctor unit) :
  forall R0 R1 Q1 Q n4
  (F1 : c2FunpI C1 C2 C3 C4)
  (SPROD1 : so_productive_atpI R0 R1 Q1 n4 F1)
  (Q_cond : forall i, productivity_sfmap ASPF (Q1 i) =R> (Q i)),
  @so_productive_atpI _ C1 C2 (cttNode unit (build_CTTOp ASPF) (fun _ => C3)) (cttNode unit (build_CTTOp ASPF) (fun _ => C4)) R0 (productivity_fmap ASPF R1) Q (Some (fun _ => n4)) (spifmap ASPF F1).
Proof.
  ii. unfold so_productivepI, so_productive_atpI, eq_productive_atI, spifmap, productivity_fmap, fmap, productivity_sfmap in *. ss.
  apply REL_EQUIV. fold (@eq_upto C4). mcom.
  unshelve epose proof (EQ0 (Some (fun _ => level_bot)) _) as EQ0'; ss.
  { do 2 eexists. do 2 exists eq_refl. right. ss. }
  unfold sigTimply. apply REL_EQUIV in EQ0'. fold (@eq_upto C3) in EQ0'.
  ss. depdes EQ0'. rewrite <-x, <-x0. ss.
  econs. i. eapply SPROD1; i.
  - destruct i. apply EQ; eauto. apply Q_cond. eauto.
  - unshelve epose proof (EQ0 (Some (fun _ => m)) _) as EQ0; ss.
    { do 2 eexists. do 2 exists eq_refl. left. destruct i. ss. }
    eapply REL_EQUIV in EQ0. fold (@eq_upto C3) in EQ0.
    ss. depdes EQ0. rewrite <-x1 in x0. rewrite <-x2 in x.
    depdes x0. depdes x. eauto.
Qed.

Theorem so_productivepI_fmap {I} {C1 C2 : I -> CTT} {C3 C4 : CTT}
  (ASPF : ASPFunctor unit) :
  forall R0 R1 Q1 Q
  (F1 : c2FunpI C1 C2 C3 C4)
  (SPROD1 : so_productivepI R0 R1 Q1 F1)
  (Q_cond : forall i, productivity_sfmap ASPF (Q1 i) =R> (Q i)),
  @so_productivepI _ C1 C2 (cttNode unit (build_CTTOp ASPF) (fun _ => C3)) (cttNode unit (build_CTTOp ASPF) (fun _ => C4)) R0 (productivity_fmap ASPF R1) Q (spifmap ASPF F1).
Proof.
  unfold so_productivepI. i. destruct n; ss. assert (l = fun _ => l tt). { extensionality u. destruct u. ss. }
  rewrite H.
  eapply (so_productive_atpI_fmap ASPF R0 R1); eauto.
Qed.

(* lmap *)
Definition spiflmap {I} {C1 C2 : I -> CTT} {C3 C4: CTT}
    (F1 : c2FunpI C1 C2 C3 C4) :
    c2FunpI C1 C2 ([list] C3) ([list] C4) :=
  fun f => flmap (F1 f).

Theorem so_productivepI_flmap {I} {C1 C2 : I -> CTT} {C3 C4 : CTT} :
  forall R0 R1 Q1 Q
  (F1 : c2FunpI C1 C2 C3 C4)
  (SPROD : so_productivepI R0 R1 Q1 F1)
  (Q_cond : forall i, productivity_sfmap (build_ASPFunctor _ Unlist_SPF dummy_hint) (Q1 i) =R> (Q i)),
  so_productivepI R0 (productivity_flmap R1) Q (spiflmap F1).
Proof.
  eapply (so_productivepI_fmap (build_ASPFunctor _ Unlist_SPF dummy_hint)); eauto.
Qed.

(* emap *)
Definition spifemap (E : Type) {I} {C1 C2 : I -> CTT} {C3 C4: CTT}
    (F1 : c2FunpI C1 C2 C3 C4) :
    c2FunpI C1 C2 (E [->] C3) (E [->] C4) :=
  fun f => femap E (F1 f).

Theorem so_productivepI_femap (E : Type) {I} {C1 C2 : I -> CTT} {C3 C4 : CTT} :
  forall R0 R1 Q1 Q
  (F1 : c2FunpI C1 C2 C3 C4)
  (SPROD : so_productivepI R0 R1 Q1 F1)
  (Q_cond : forall i, productivity_sfmap (build_ASPFunctor _ (Unexpn_SPF E) singleton_expnunit_hint) (Q1 i) =R> (Q i)),
  so_productivepI R0 (productivity_femap E R1) Q (spifemap E F1).
Proof.
  unfold spifemap, femap, productivity_femap, productivity_sfmap in *.
  ii. rewrite_eq_upto. ss. des_ifs. i.
  apply SPROD.
  { i. apply EQ. apply Q_cond. eexists. exists eq_refl. auto. }
  i. specialize (EQ0 (Some (fun _ => m))). apply EQ0. do 2 eexists. do 2 exists eq_refl. auto.
Qed.

(* pair *)
Definition spifpair {I} {C1 C2 : I -> CTT} {C3 C4 C5 : CTT}
    (F1 : c2FunpI C1 C2 C3 C4)
    (F2 : c2FunpI C1 C2 C3 C5) :
    c2FunpI C1 C2 C3 (C4 [*] C5) :=
  fun f => fpair (F1 f) (F2 f).
Notation " f ⊗2pi g " := (spifpair f g)
  (at level 38, left associativity) : cocosym_scope.

Theorem so_productivepI_fpair {I} {C1 C2 : I -> CTT} {C3 C4 C5 : CTT} :
  forall R0 R1 R2 Q1 Q2 Q
  (F1 : c2FunpI C1 C2 C3 C4)
  (F2 : c2FunpI C1 C2 C3 C5)
  (SPROD1 : so_productivepI R0 R1 Q1 F1)
  (SPROD2 : so_productivepI R0 R2 Q2 F2)
  (Q_cond : forall i1, (Q1 i1) <,> (Q2 i1) =R> (Q i1)),
  so_productivepI R0 (R1 <,> R2) Q (spifpair F1 F2).
Proof.
  unfold sfpair, fpair, "<,>".
  ii. destruct n; ss.
  econs; [fold (@eq_upto C4) | fold (@eq_upto C5)]; ss.
  - eapply SPROD1; i; eauto. apply EQ. apply Q_cond. eauto.
  - eapply SPROD2; i; eauto. apply EQ. apply Q_cond. eauto.
Qed.

(* product *)
Definition spifproduct {I} {C1 C2 : I -> CTT} {C3 C4 C5 C6 : CTT}
    (F1 : c2FunpI C1 C2 C3 C4)
    (F2 : c2FunpI C1 C2 C5 C6) :
    c2FunpI C1 C2 (C3 [*] C5) (C4 [*] C6) :=
  fun f => fproduct (F1 f) (F2 f).
Notation " f ⊠2pi g " := (spifproduct f g)
  (at level 38, left associativity) : cocosym_scope.

Theorem so_productivepI_fproduct {I} {C1 C2 : I -> CTT} {C3 C4 C5 C6 : CTT} :
  forall R0 R1 R2 Q1 Q2 Q
  (F1 : c2FunpI C1 C2 C3 C4)
  (F2 : c2FunpI C1 C2 C5 C6)
  (SPROD1 : so_productivepI R0 R1 Q1 F1)
  (SPROD2 : so_productivepI R0 R2 Q2 F2)
  (Q_cond : forall i, (Q1 i) <,> (Q2 i) =R> (Q i)),
  so_productivepI R0 (R1 <x> R2) Q (spifproduct F1 F2).
Proof.
  unfold sfproduct, fproduct, "<,>", "<x>".
  ii. destruct n; ss.
  destruct c1 as [c11 c12]; destruct c2 as [c21 c22].
  fold (@cttType C3) in *. fold (@cttType C5) in *.
  econs; [fold (@eq_upto C4) | fold (@eq_upto C6)]; ss.
  - eapply SPROD1; i; eauto.
    { apply EQ. apply Q_cond. eauto. }
    unshelve epose proof (EQ0 _ _) as EQ'.
    + apply Some. i. destruct a. exact m. exact level_bot.
    + ss. do 2 eexists. do 2 exists eq_refl. left. split; ss.
    + eapply EQ'.
  - eapply SPROD2; i; eauto.
    { apply EQ. apply Q_cond. eauto. }
    unshelve epose proof (EQ0 _ _) as EQ'.
    + apply Some. i. destruct a. exact level_bot. exact m.
    + ss. do 2 eexists. do 2 exists eq_refl. right. split; ss.
    + eapply EQ'.
Qed.

(* copair *)
Definition spifcopair {I} {C1 C2 : I -> CTT} {C3 C4 C5 : CTT}
    (F1 : c2FunpI C1 C2 C3 C5)
    (F2 : c2FunpI C1 C2 C4 C5) :
    c2FunpI C1 C2 (C3 [+] C4) C5 :=
  fun f => fcopair (F1 f) (F2 f).
Notation " f ⊕2pi g " := (spifcopair f g)
  (at level 38, left associativity) : cocosym_scope.

Theorem so_productivepI_fcopair {I} {C1 C2 : I -> CTT} {C3 C4 C5 : CTT} :
  forall R0 R1 R2 Q1 Q2 Q
  (F1 : c2FunpI C1 C2 C3 C5)
  (F2 : c2FunpI C1 C2 C4 C5)
  (SPROD1 : so_productivepI R0 R1 Q1 F1)
  (SPROD2 : so_productivepI R0 R2 Q2 F2)
  (Q_cond : forall i, (Q1 i) \R/ (Q2 i) =R> (Q i)),
  so_productivepI R0 (R1 <|> R2) Q (spifcopair F1 F2).
Proof.
  ii. unfold spifcopair, fcopair, copairing, ccopair, id, "\R/", productivity_fcopair in *.
  destruct (classic (n <l= level_bot)).
  - eapply eq_upto_mon; eauto. apply eq_upto_level_bot.
  - des_ifs; fold cttType in *.
    + eapply SPROD1; i; eauto.
      { apply EQ. apply Q_cond. eauto. }
      unshelve epose proof (EQ0 (Some (fun a:bool => if a return level (if a then C3 else C4) then m else level_bot)) _); ss.
      split. { apply not_lord_bot_is_effective; auto. ii; apply classic. } eexists. exists eq_refl. left. ss.
    + unshelve epose proof (EQ0 (Some (fun a:bool => if a return level (if a then C3 else C4) then level_bot else level_bot)) _); ss.
      split. { apply not_lord_bot_is_effective; auto. ii; apply classic. } eexists. exists eq_refl. right. right. ss.
    + unshelve epose proof (EQ0 (Some (fun a:bool => if a return level (if a then C3 else C4) then level_bot else level_bot)) _); ss.
      split. { apply not_lord_bot_is_effective; auto. ii; apply classic. } eexists. exists eq_refl. right. right. ss.
    + eapply SPROD2; i; eauto.
      { apply EQ. apply Q_cond. eauto. }
      unshelve epose proof (EQ0 (Some (fun a:bool => if a return level (if a then C3 else C4) then level_bot else m)) _); ss.
      split. { apply not_lord_bot_is_effective; auto. ii; apply classic. } eexists. exists eq_refl. right. left. ss.
Qed.

(* coproduct *)
Definition spifcoproduct {I} {C1 C2 : I -> CTT} {C3 C4 C5 C6 : CTT}
    (F1 : c2FunpI C1 C2 C3 C4)
    (F2 : c2FunpI C1 C2 C5 C6) :
    c2FunpI C1 C2 (C3 [+] C5) (C4 [+] C6):=
  fun f => fcoproduct (F1 f) (F2 f).
Notation " f ⊞2pi g " := (spifcoproduct f g)
  (at level 38, left associativity) : cocosym_scope.

Theorem so_productivepI_fcoproduct {I} {C1 C2 : I -> CTT} {C3 C4 C5 C6 : CTT} :
  forall R0 R1 R2 Q1 Q2 Q
  (F1 : c2FunpI C1 C2 C3 C4)
  (F2 : c2FunpI C1 C2 C5 C6)
  (SPROD1 : so_productivepI R0 R1 Q1 F1)
  (SPROD2 : so_productivepI R0 R2 Q2 F2)
  (Q_cond : forall i, (Q1 i) <,> (Q2 i) =R> (Q i)),
  so_productivepI R0 (R1 <+> R2) Q (spifcoproduct F1 F2).
Proof.
  ii. unfold spifcoproduct, fcoproduct, ccopair, copairing, id, "<+>", "<,>" in *.
  destruct n; ss. des_ifs; fold cttType in *.
  - eapply SPROD1; i; eauto.
    { apply EQ. apply Q_cond. eauto. }
    unshelve epose proof (EQ0 (Some (fun a:bool => if a return level (if a then C3 else C5) then m else level_bot)) _); ss.
    do 2 eexists. do 2 exists eq_refl. left. ss.
  - unshelve epose proof (EQ0 (Some (fun a:bool => if a return level (if a then C3 else C5) then level_bot else level_bot)) _); ss.
    do 2 eexists. do 2 exists eq_refl. right. right. ss.
  - unshelve epose proof (EQ0 (Some (fun a:bool => if a return level (if a then C3 else C5) then level_bot else level_bot)) _); ss.
    do 2 eexists. do 2 exists eq_refl. right. right. ss.
  - eapply SPROD2; i; eauto.
    { apply EQ. apply Q_cond. eauto. }
    unshelve epose proof (EQ0 (Some (fun a:bool => if a return level (if a then C3 else C5) then level_bot else m)) _); ss.
    do 2 eexists. do 2 exists eq_refl. right. left. ss.
Qed.