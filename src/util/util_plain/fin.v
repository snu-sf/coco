Require Import JMeqfacts.
From Coq Require Import Program.Tactics Lia List.
Require Import sflib.
(* Axioms *)
From Coq Require Import FunctionalExtensionality JMeq Eqdep.

Fixpoint fin (n : nat) : Type :=
  match n with
  | 0 => Empty_set
  | S n' => (unit + fin n')%type
  end.

Program Fixpoint fin_to_nat (n : nat) : fin n -> nat :=
  match n with
  | 0 => _
  | S n' => fun m : fin (S n') =>
    match m with
      | inl _ => 0
      | inr p => S (fin_to_nat n' p)
    end
  end.
Next Obligation.
  destruct H.
Qed.
Arguments fin_to_nat {n}.
Program Fixpoint nat_to_fin (n : nat) (m : nat) (LT : m < n) : fin n :=
  match n with
  | 0 => _
  | S n' => match m with
    | 0 => inl tt
    | S m' => inr (nat_to_fin n' m' _)
    end
  end.
Next Obligation.
  nia.
Qed.
Next Obligation.
  nia.
Qed.
Arguments nat_to_fin {n}.
Lemma fin_to_nat_sound : forall n (m : fin n), fin_to_nat m < n.
Proof.
  induction n; i; ss.
  des_ifs. nia. specialize (IHn f). nia.
Qed.
Lemma f2n2f (n : nat) : forall (m : fin n), (nat_to_fin (fin_to_nat m) (fin_to_nat_sound n m)) = m.
Proof.
  induction n; i; ss.
  destruct m; f_equal.
  - destruct u; ss.
  - rewrite <- IHn. f_equal. apply Peano_dec.le_unique.
Qed.
Definition nth_fin {X} {ln: nat} (l:list X) (default : X) (n : fin ln) : X :=
  List.nth (fin_to_nat n) l default.

Program Fixpoint to_list_from_fun {n N} (f: (fin n) -> N) : list N :=
  match n with
  | 0 => nil
  | S n' => (f _) :: @to_list_from_fun n' N (fun f': (fin n') => f (_))
  end.
Next Obligation. exact (inl tt). Defined.
Next Obligation. exact (inr f'). Defined.
Program Fixpoint to_fun_from_list {N} (l:list N) : (fin (length l)) -> N :=
  match l with
  | nil => fun (x: Empty_set)=> _
  | h::t => fun n:(fin (S (length t))) => match n with
    | inl _ => h
    | inr n' => to_fun_from_list t n'
    end
  end.
Next Obligation. destruct x. Qed.

Lemma len_tlff : forall N n (f:fin n -> N), length (to_list_from_fun f) = n.
Proof.
  i. induction n; ss. f_equal. apply IHn.
Qed.
Lemma l2f2l {N} (l : list N) : to_list_from_fun (to_fun_from_list l) = l.
Proof.
  induction l; ss.
  f_equal. ss.
Qed.
Lemma f2l2f {n N} (f : fin n -> N) : JMeq (to_fun_from_list (to_list_from_fun f)) f.
Proof.
  induction n; ss.
  { apply jmeq_funext. i. destruct a. }
  { eapply jmeq_funext3.
    { repeat f_equal. apply len_tlff. }
    i. destruct a, b.
    { destruct u, u0. ss. }
    { apply JMeq_eq_dep in JEQ. inversion JEQ. f_equal. apply len_tlff. }
    { apply JMeq_eq_dep in JEQ. inversion JEQ. f_equal. apply len_tlff. }
    apply JMeq_eq_dep in JEQ. all : swap 1 2.
    { f_equal. apply len_tlff. }
    inversion JEQ. apply eq_sigT_eq_dep in H2. apply eq_dep_JMeq in H2.
    specialize (IHn (fun f' : fin n => f (inr f'))).
    unshelve epose (_ : fin (length (to_list_from_fun (fun f' : fin n => f (inr f')))) -> N).
    { i. rewrite H in X. exact (f (inr X)). }
    assert (JMeq n0 (fun f' : fin n => f (inr f'))).
    { ss. unfold n0. eapply jmeq_funext3. apply H.
      i.
      assert (b = eq_rect (fin (length (to_list_from_fun (fun f' : fin n => f (inr f')))))
        (fun T : Type => T) a (fin n) H).
      { apply JMeq_eq. eapply JMeq_trans. symmetry. apply JEQ0.
        rewrite <- H. ss. }
      subst. ss.
    }
    assert (n0 = to_fun_from_list (to_list_from_fun (fun f' : fin n => f (inr f')))).
    { apply JMeq_eq. eapply JMeq_trans. apply H1. symmetry. apply IHn. }
    unfold n0 in H3. clear n0 H1.
    eapply equal_f_dep with f0 in H3. rewrite <- H3. clear H3.
    assert (f1 = eq_rect
      (fin (length (to_list_from_fun (fun f' : fin n => f (inr f')))))
      (fun T : Type => T) f0 (fin n) H).
    { apply JMeq_eq. eapply JMeq_trans. symmetry. apply H2.
      rewrite <- H. ss. }
    subst. ss.
  }
Qed.

Lemma forall2_sound1 :
  forall {A} (l : list A) R (fa : Forall2 R l l) (f : fin (length l)),
  R (to_fun_from_list l f) (to_fun_from_list l f).
Proof.
  induction l; i; ss.
  destruct f; depdes fa; ss. apply IHl; ss.
Qed.
Lemma forall2_sound2 :
  forall {A B} (l : list A) (l' : list B) R (fa : Forall2 R l l') (f : fin (length l)) (e : length l = length l'),
  R (to_fun_from_list l f) (to_fun_from_list l' (eq_rect (length l) (fun n : nat => fin n) f (length l') e)).
Proof.
  do 3 intro. induction l; i; ss.
  destruct l'; ss. inversion fa. subst. inversion e.
  des_ifs; symmetry in Heq.
  { destruct u. apply eq_rect_eq_dep in Heq. rewrite H0 in Heq. depdes Heq. }
  { destruct u. apply eq_rect_eq_dep in Heq. rewrite <- H0 in Heq. depdes Heq. }
  assert (JMeq f f0).
  { apply eq_rect_eq_dep in Heq. apply eq_dep_JMeq in Heq. ss. apply JMeq_eq_dep in Heq. inversion Heq. ss. f_equal. apply H0. }
  assert (f = eq_rect (length l) (fun n : nat => fin n) f0 (length l') H0).
  { apply JMeq_eq. eapply JMeq_trans. apply H.
    rewrite <- H0. ss. }
  subst. apply IHl. ss.
Qed.

Lemma map_tffl_commute1 :
  forall {A B} (l : list A) (f : A -> B) (a : fin (length l)) (b : fin (length (map f l))) (EQ : JMeq a b),
  to_fun_from_list (map f l) b = f (to_fun_from_list l a).
Proof.
  i. induction l; ss.
  destruct a, b; ss.
  { apply JMeq_eq_dep in EQ. inversion EQ.
    f_equal. symmetry. apply (length_map f l). }
  { apply JMeq_eq_dep in EQ. inversion EQ.
    f_equal. symmetry. apply (length_map f l). }
  eapply IHl.
  apply JMeq_eq_dep in EQ. inversion EQ. ss.
  f_equal. symmetry. apply (length_map f l).
Qed.
Lemma map_tffl_commute2 :
  forall {A B} (l : list A) (f : A -> B) (a : fin (length l)) (e : length l = length (map f l)),
  to_fun_from_list (map f l) (eq_rect (length l) _ a (length (map f l)) e) = f (to_fun_from_list l a).
Proof.
  i. eapply map_tffl_commute1. rewrite <- e. ss.
Qed.