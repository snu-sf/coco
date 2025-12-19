From Coq Require Import EqdepFacts.
Require Import sflib.
(* Axioms *)
From Coq Require Import FunctionalExtensionality JMeq.

Lemma eq_jmeq {X} (x y : X) : x = y -> JMeq x y.
Proof.
  i. subst. ss.
Qed.
(* SO *)
Polymorphic Theorem jmeq_funext
  A (P : A -> Type) (Q : A -> Type)
  (f : forall a, P a) (g : forall a, Q a)
  (h : forall a, JMeq (f a) (g a)) : JMeq f g.
Proof.
  assert (pq_eq : P = Q).
    apply functional_extensionality.
    exact (fun a => match (h a) with JMeq_refl => eq_refl end).
  induction pq_eq.
  assert (fg_eq : f = g).
    apply functional_extensionality_dep.
    exact (fun a => JMeq_rect (fun ga => f a = ga) eq_refl (h a)).
  induction fg_eq.
  exact JMeq_refl.
Qed.
Polymorphic Definition simple_cast {T1 T2 : Type} (H : T1 = T2) (x : T1) : T2 :=
  eq_rect T1 (fun T3 : Type => T3) x T2 H.
Polymorphic Theorem eq_dep_eq_rect (A : Type) (a b : A) (P : A -> Type) (Pa : P a) (Pb : P b) (eqd : eq_dep _ P _ Pa _ Pb) :
    { eq_ab : a = b & Pb = eq_rect a P Pa b eq_ab}.
  simple refine (let eq_ab : a = b := _ in _); [ destruct eqd; apply eq_refl | ].
  apply (existT _ eq_ab).
  destruct eqd; apply eq_refl.
Qed.
Polymorphic Theorem eq_rect_eq_dep (A : Type) (a b : A) (P : A -> Type) (Pa : P a) (Pb : P b) (eq_ab : a = b)
    (eqr : Pb = eq_rect a P Pa b eq_ab) : eq_dep A P a Pa b Pb.
  destruct eq_ab; rewrite eqr; apply eq_dep_intro.
Qed.

Polymorphic Theorem jmeq_funext2
  A B (EQ : A = B) (P : A -> Type) (Q : B -> Type)
  (f : forall a : A, P a) (g : forall b : B, Q b)
  (h : forall a : A, JMeq (f a) (g (simple_cast EQ a))) : JMeq f g.
Proof.
  destruct EQ.
  apply jmeq_funext.
  i. specialize (h a). inv h. ss.
Qed.
Polymorphic Theorem jmeq_funext3
  A B (EQ : A = B) (P : A -> Type) (Q : B -> Type)
  (f : forall a : A, P a) (g : forall b : B, Q b)
  (h : forall (a : A) (b : B) (JEQ: JMeq a b), JMeq (f a) (g b)) : JMeq f g.
Proof.
  destruct EQ.
  apply jmeq_funext.
  i. apply h. ss.
Qed.

Polymorphic Theorem jmeq_equal_f
  A B (EQ : A = B) (P : A -> Type) (Q : B -> Type)
  (f : forall a : A, P a) (g : forall b : B, Q b)
  (TEQ : forall (a : A) (b : B) (J'EQ: JMeq a b), P a = Q b)
  (JEQ : JMeq f g) :
  forall (a : A) (b : B) (JEQ: JMeq a b), JMeq (f a) (g b).
Proof.
  subst. i.
  unshelve epose (_ : forall a : B, Q a).
  {
    exact (fun a : B => eq_rect (P a) (fun T : Type => T) (f a) (Q a) (TEQ a a JMeq_refl)).
  }
  assert (q = g).
  { unfold q. eapply JMeq_eq. eapply JMeq_trans. 2: apply JEQ.
    apply jmeq_funext. i.
    rewrite <- (TEQ a0 a0 JMeq_refl). ss. }
  subst. unfold q. rewrite <- (TEQ b b JMeq_refl). ss.
Defined. (* Not QED *)
(* This is due to the issue related to :
  https://github.com/coq/coq/blob/v8.17/kernel/term_typing.ml
  https://github.com/coq/coq/issues/13330
*)
#[export] Hint Opaque jmeq_equal_f : core.

Polymorphic Theorem jmeq_equal_f_simple
  A (P Q : A -> Type)
  (f : forall a : A, P a) (g : forall b : A, Q b)
  (TEQ : forall a, P a = Q a)
  (JEQ : JMeq f g) :
  forall (a : A) , JMeq (f a) (g a).
Proof.
  i. eapply jmeq_equal_f; ss.
  i. apply JMeq_eq in J'EQ. subst. auto.
Qed.

Polymorphic Theorem jmeq_equal_f_2
  A1 A2 B1 B2 (EQ1 : A1 = B1) (EQ2 : A2 = B2) (P : A1 -> A2 -> Type) (Q : B1 -> B2 -> Type)
  (f : forall (a1 : A1) (a2 : A2), P a1 a2) (g : forall (b1 : B1) (b2 : B2), Q b1 b2)
  (TEQ : forall (a1 : A1) (a2 : A2) (b1 : B1) (b2 : B2) (J'EQ1: JMeq a1 b1) (J'EQ2: JMeq a2 b2), P a1 a2 = Q b1 b2)
  (JEQ : JMeq f g) :
  forall (a1 : A1) (a2 : A2) (b1 : B1) (b2 : B2) (JEQ1: JMeq a1 b1) (JEQ2: JMeq a2 b2), JMeq (f a1 a2) (g b1 b2).
Proof.
  subst. i.
  assert (P = Q).
  { extensionality s. extensionality t. apply TEQ; auto. }
  subst.
  eapply jmeq_equal_f; auto.
  epose (jmeq_equal_f _ _ (eq_refl) _ _ f g). eapply j; auto.
  i. subst. ss.
Qed.

Polymorphic Theorem jmeq_equal_f_dep2
  A1 (A2 : A1 -> Type) B1 (B2 : B1 -> Type) (EQ1 : A1 = B1) (JEQ2 : JMeq A2 B2) (P : forall (a1 : A1), A2 a1 -> Type) (Q : forall (b1 : B1), B2 b1 -> Type)
  (f : forall (a1 : A1) (a2 : A2 a1), P a1 a2) (g : forall (b1 : B1) (b2 : B2 b1), Q b1 b2)
  (TEQ : forall (a1 : A1) (a2 : A2 a1) (b1 : B1) (b2 : B2 b1) (J'EQ1: JMeq a1 b1) (J'EQ2: JMeq a2 b2), P a1 a2 = Q b1 b2)
  (JEQ : JMeq f g) :
  forall (a1 : A1) (a2 : A2 a1) (b1 : B1) (b2 : B2 b1) (JEQ1: JMeq a1 b1) (JEQ2: JMeq a2 b2), JMeq (f a1 a2) (g b1 b2).
Proof.
  subst.
  assert (A2 = B2).
  { apply JMeq_eq; ss. }
  subst.
  i.
  assert (a1 = b1).
  { apply JMeq_eq; ss. }
  subst.
  eapply jmeq_equal_f; auto.
  epose (jmeq_equal_f _ _ (eq_refl) _ _ f g). eapply j; auto.
  i.
  assert (P = Q).
  { extensionality s. extensionality t. apply TEQ; auto. }
  subst. ss.
Qed.

Polymorphic Theorem jmeq_equal_f_3
  A1 A2 A3 B1 B2 B3 (EQ1 : A1 = B1) (EQ2 : A2 = B2) (EQ3 : A3 = B3) (P : A1 -> A2 -> A3 -> Type) (Q : B1 -> B2 -> B3 -> Type)
  (f : forall (a1 : A1) (a2 : A2) (a3 : A3), P a1 a2 a3) (g : forall (b1 : B1) (b2 : B2) (b3 : B3), Q b1 b2 b3)
  (TEQ : forall (a1 : A1) (a2 : A2) (a3 : A3) (b1 : B1) (b2 : B2) (b3 : B3) (J'EQ1: JMeq a1 b1) (J'EQ2: JMeq a2 b2) (J'EQ3: JMeq a3 b3), P a1 a2 a3 = Q b1 b2 b3)
  (JEQ : JMeq f g) :
  forall (a1 : A1) (a2 : A2) (a3 : A3) (b1 : B1) (b2 : B2) (b3 : B3) (JEQ1: JMeq a1 b1) (JEQ2: JMeq a2 b2) (JEQ3: JMeq a3 b3), JMeq (f a1 a2 a3) (g b1 b2 b3).
Proof.
  subst. i.
  assert (P = Q).
  { extensionality s. extensionality t. extensionality u. apply TEQ; auto. }
  subst.
  eapply jmeq_equal_f; auto.
  epose (jmeq_equal_f _ _ (eq_refl) _ _ (f b1) (g b1)). eapply j; auto; clear j.
  i. subst. ss.
  epose (jmeq_equal_f _ _ (eq_refl) _ _ f g). eapply j; auto.
  i. subst. ss.
Qed.

Polymorphic Theorem jmeq_f_equal X Y (f : X -> Y) a1 a2:
  JMeq a1 a2 -> JMeq (f a1) (f a2).
Proof.
  i. eapply JMeq_eq in H. subst. ss.
Qed.

Polymorphic Theorem jmeq_projT1
  A B (EQ : A = B)
  (f: forall a : A, Type) (g: forall b : B, Type) (JEQ1 : JMeq f g)
  (a : sigT f) (b : sigT g) (JEQ2 : JMeq a b) :
  JMeq (projT1 a) (projT1 b).
Proof.
  subst. assert (f = g). { apply JMeq_eq. ss. } subst. ss.
Qed.

Polymorphic Theorem jmeq_projT2
  A B (EQ : A = B)
  (f: forall a : A, Type) (g: forall b : B, Type) (JEQ1 : JMeq f g)
  (a : sigT f) (b : sigT g) (JEQ2 : JMeq a b) :
  JMeq (projT2 a) (projT2 b).
Proof.
  subst. assert (f = g). { apply JMeq_eq. ss. } subst. ss.
Qed.

Polymorphic Theorem jmeq_fst
  A B C D (EQ1 : A = B) (EQ2 : C = D)
  (a : A * C) (b : B * D) (JEQ : JMeq a b) :
  JMeq (fst a) (fst b).
Proof.
  subst. ss.
Qed.

Polymorphic Theorem jmeq_snd
  A B C D (EQ1 : A = B) (EQ2 : C = D)
  (a : A * C) (b : B * D) (JEQ : JMeq a b) :
  JMeq (snd a) (snd b).
Proof.
  subst. ss.
Qed.

Polymorphic Theorem simple_cast_good : forall
  A B (EQ: A = B) (a : A), JMeq (simple_cast EQ a) a.
Proof.
  i. subst. ss.
Qed.

Polymorphic Theorem eq_rect_JMeq : forall
  U p A a q EQ, JMeq (@eq_rect U p A a q EQ) a.
Proof.
  i. apply eq_dep_JMeq. subst. ss.
Qed.
Polymorphic Theorem eq_rect_JMeq2 : forall
  U U' p p' A A' a a' q q' EQ EQ' (JMEQ : JMeq a a'),
  JMeq (@eq_rect U p A a q EQ) (@eq_rect U' p' A' a' q' EQ').
Proof.
  i. subst. ss.
Qed.

Polymorphic Theorem eq_rect_r_JMeq : forall
  U p A a q EQ, JMeq (@eq_rect_r U p A a q EQ) a.
Proof.
  i. apply eq_dep_JMeq. subst. ss.
Qed.
Polymorphic Theorem eq_rect_r_JMeq2 : forall
  U U' p p' A A' a a' q q' EQ EQ' (JMEQ : JMeq a a'),
  JMeq (@eq_rect_r U p A a q EQ) (@eq_rect_r U' p' A' a' q' EQ').
Proof.
  i. subst. ss.
Qed.

Ltac rectjm :=
  match goal with
  | |- JMeq (@eq_rect_r ?U ?p ?A ?a ?q ?EQ) ?a =>
    apply (eq_rect_r_JMeq U p A a q EQ)
  | |- JMeq (@eq_rect ?U ?p ?A ?a ?q ?EQ) ?a =>
    apply (eq_rect_JMeq U p A a q EQ)
  | |- JMeq ?a (@eq_rect_r ?U ?p ?A ?a ?q ?EQ) =>
    symmetry; apply (eq_rect_r_JMeq U p A a q EQ)
  | |- JMeq ?a (@eq_rect ?U ?p ?A ?a ?q ?EQ) =>
    symmetry; apply (eq_rect_JMeq U p A a q EQ)
  end.

Polymorphic Theorem nested_existT_JMeq : forall
  A1 A2 B1 B2 a1 b1 a2 b2
  (BEQ: forall a1 a2 (AEQ: JMeq a1 a2), (B1 a1) = (B2 a2))
  (JEQ1: @JMeq A1 a1 A2 a2)
  (JEQ2: @JMeq (B1 a1) b1 (B2 a2) b2),
  JMeq (existT _ a1 b1) (existT _ a2 b2).
Proof.
  i. inv JEQ1.
  assert (a1 = a2).
  { apply JMeq_eq.
    apply eq_sigT_eq_dep in H2. apply eq_dep_JMeq in H2. ss. }
  subst. clear H1 H2.
  inv JEQ2.
  assert (B1 = B2).
  { extensionality a. apply BEQ. ss. }
  subst.
  assert (existT B2 a2 b1 = existT B2 a2 b2).
  { f_equal. apply JMeq_eq.
    apply eq_sigT_eq_dep in H2. apply eq_dep_JMeq in H2. ss. }
  rewrite H1. ss.
Qed.

Polymorphic Theorem projT2_existT_simp : forall
  (A:Type) P (a:A) b1 b2
  (EQ: existT P a b1 = existT P a b2),
  b1 = b2.
Proof.
  i. apply JMeq_eq.
  apply eq_sigT_eq_dep in EQ. apply eq_dep_JMeq in EQ. ss.
Qed.

Polymorphic Theorem projT2_existT_simp_JMeq : forall
  (A:Type) P (a1 a2:A) b1 b2
  (EQ: JMeq (existT P a1 b1) (existT P a2 b2)),
  JMeq b1 b2.
Proof.
  i.
  unshelve eapply (jmeq_projT2 _ _ _ _ _ _ (existT P a1 b1) (existT P a2 b2)); auto.
Qed.

Polymorphic Theorem eq_dep_simp : forall
  (U:Type) P p a q b
  (EQ: @eq_dep U P p a q b),
  p = q.
Proof.
  i. inversion EQ. ss.
Qed.

Polymorphic Theorem JMeq_simp: forall
  U (a b : U) (EQ: a = b),
  JMeq a b.
Proof.
  i. subst. ss.
Qed.

Ltac jm2eq :=
  match goal with
  | |- _ = _ =>
    apply JMeq_eq; try solve [auto; ss]
  end.

Ltac eq2jm :=
  match goal with
  | |- JMeq ?a ?b =>
    assert (a = b); try solve [auto; ss]
  end.

Ltac eq2jm_t :=
  match goal with
  | |- JMeq ?a ?b =>
    apply JMeq_simp; try solve [auto; ss]
  end.

Polymorphic Theorem eq_rect_round : forall
  U p A a q EQ EQ',
  @eq_rect U q A (@eq_rect U p A a q EQ) p EQ' = a.
Proof.
  i. jm2eq.
  etransitivity. instantiate (1 := eq_rect p A a q EQ).
  all : rectjm.
Qed.

Polymorphic Theorem eq_rect_fun_1
  K A A' (EQ: A = A')
  (f : A -> K) :
  forall (a : A),
  f a = (eq_rect A (fun T => T -> K) f A' EQ) (eq_rect A (fun T => T) a A' EQ).
Proof.
  i. subst. ss.
Qed.
Polymorphic Theorem eq_rect_fun_2
  K A A' (EQ: A = A')
  (f : A -> A -> K) :
  forall (a b : A),
  f a b = (eq_rect A (fun T => T -> T -> K) f A' EQ) (eq_rect A (fun T => T) a A' EQ) (eq_rect A (fun T => T) b A' EQ).
Proof.
  i. subst. ss.
Qed.
Polymorphic Theorem eq_rect_fun_co1
  K A A' (EQ: A' = A)
  (f : A' -> K) :
  forall (a : A),
  (eq_rect A' (fun T => T -> K) f A EQ) a = f (eq_rect A (fun T => T) a A' (eq_sym EQ)).
Proof.
  i. subst. ss.
Qed.
Polymorphic Theorem eq_rect_fun_co2
  K A A' (EQ: A' = A)
  (f : A' -> A' -> K) :
  forall (a b : A),
  (eq_rect A' (fun T => T -> T -> K) f A EQ) a b = f (eq_rect A (fun T => T) a A' (eq_sym EQ)) (eq_rect A (fun T => T) b A' (eq_sym EQ)).
Proof.
  i. subst. ss.
Qed.
Polymorphic Theorem eq_rect_fun_co1'
  A A' (EQ: A = A')
  (f : A -> A) :
  forall (a : A),
  (eq_rect A (fun T => A -> T) f A' EQ) a = eq_rect A (fun T => T) (f a) A' EQ.
Proof.
  i. subst. ss.
Qed.
Polymorphic Theorem eq_rect_fun_co2'
  A A' (EQ: A = A')
  (f : A -> A -> A) :
  forall (a b : A),
  (eq_rect A (fun T => A -> A -> T) f A' EQ) a b = eq_rect A (fun T => T) (f a b) A' EQ.
Proof.
  i. subst. ss.
Qed.

Polymorphic Lemma jmeq_inl
  A A' B B' (EQ1: A = A') (EQ2 : B = B')
  (a : A) (a' : A')
  (JEQ : JMeq a a') :
  JMeq (@inl A B a) (@inl A' B' a').
Proof.
  subst. ss.
Qed.
Polymorphic Lemma jmeq_inl_inv
  A A' B B' (EQ1: A = A') (EQ2 : B = B')
  (a : A) (a' : A')
  (JEQ : JMeq (@inl A B a) (@inl A' B' a')) :
  JMeq a a'.
Proof.
  subst.
  match type of JEQ with
  | JMeq ?x ?y =>
    assert (x = y) by jm2eq
  end.
  inv H. ss.
Qed.
Polymorphic Lemma jmeq_inlinr_inv
  A A' B B' (EQ1: A = A') (EQ2 : B = B')
  (a : A) (b' : B') :
  ~JMeq (@inl A B a) (@inr A' B' b').
Proof.
  subst.
  ii. depdes H.
Qed.
Polymorphic Lemma jmeq_inr_inv
  A A' B B' (EQ1: A = A') (EQ2 : B = B')
  (b : B) (b' : B')
  (JEQ : JMeq (@inr A B b) (@inr A' B' b')) :
  JMeq b b'.
Proof.
  subst.
  match type of JEQ with
  | JMeq ?x ?y =>
    assert (x = y) by jm2eq
  end.
  inv H. ss.
Qed.

Polymorphic Theorem JMeq_rel2: forall
  A (P : A -> Type) (R : forall a : A, P a -> Prop) (a a' : A) (EQ: a = a')
  (b : P a) (b' : P a') (JEQ : JMeq b b')
  (Rel : R a b),
  R a' b'.
Proof.
  i. subst. ss.
Qed.

Polymorphic Theorem JMeq_eqrefl1: forall
  U (a b : U) (e : a = b),
  JMeq e (@eq_refl U a).
Proof.
  i. subst. ss.
Qed.

Polymorphic Theorem JMeq_eqrefl2: forall
  U (a b : U) (e : a = b),
  JMeq e (@eq_refl U b).
Proof.
  i. subst. ss.
Qed.