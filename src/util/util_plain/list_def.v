Require Import options.
From Coq Require Import List Arith.
Require Import sflib.
(* Axioms *)
From Coq Require Import FunctionalExtensionality Eqdep.

Fixpoint list_to_fun {A} (l: list A) (n: nat): option A :=
  match l with
  | nil => None
  | hd::tl => match n with
              | 0 => Some hd
              | S n' => list_to_fun tl n'
              end
  end.

Lemma list_to_fun_injective {A} (l l': list A)
    (EQ: list_to_fun l = list_to_fun l'):
  l = l'.
Proof.
  revert l' EQ. induction l; i.
  - destruct l'; ss. epose proof (equal_f EQ 0) as EQ'. ss.
  - destruct l'.
    + epose proof (equal_f EQ 0) as EQ'. ss.
    + f_equal.
      * epose proof (equal_f EQ 0) as EQ'. ss.
        depdes EQ'. eauto.
      * apply IHl. extensionality n.
        epose proof (equal_f EQ (S n)) as EQ'. ss.
Qed.

Lemma list_to_fun_map {A B} (l : list A) (n : nat) (f : A -> B) :
  list_to_fun (List.map f l) n = option_map f (list_to_fun l n).
Proof.
  depgen n.
  induction l; ss.
  i. des_ifs.
Qed.

Lemma list_to_fun_rel {A B} (l : list A) (l0 : list B) (R : A -> B -> Prop) :
  List.Forall2 R l l0 <-> forall n, option_rel R (list_to_fun l n) (list_to_fun l0 n).
Proof.
  split; depgen l0; depgen l.
  - induction l; i; destruct l0; ss; depdes H.
    des_ifs. auto.
  - induction l; i; destruct l0; ss; pose proof (H 0) as H0; des_ifs.
    ss. econs; auto. apply IHl. i. pose proof (H (S n)) as Hn. des_ifs.
Qed.

Lemma lmap_of_id {A} : List.map (@id A) = id.
Proof.
  extensionality l. induction l; ss. rewrite IHl. ss.
Qed.
Lemma lmap_of_rect_id {A A'}
  (EQ : A = A') (EQ' : list A = list A') :
  List.map (@eq_rect _ _ (fun H => A -> H) (@id A) _ EQ) = @eq_rect _ _ (fun H => list A -> H) (@id (list A)) _ EQ'.
Proof.
  subst. assert (EQ' = eq_refl) by apply UIP. rewrite H. ss. apply lmap_of_id.
Qed.

Definition eqlist {A A'} (EQ : A = A') : list A = list A' :=
  @eq_ind _ _ (fun A0 : Type => list A = list A0) eq_refl _ EQ.

Lemma lmap_of_rect_id' {A A'}
  (EQ : A = A') :
  List.map (@eq_rect _ _ (fun H => A -> H) (@id A) _ EQ) = @eq_rect _ _ (fun H => list A -> H) (@id (list A)) _ (eqlist EQ).
Proof.
  subst. ss. apply lmap_of_id.
Qed.

Lemma list_max_sound :
  forall (l : list nat) (n : nat)
  (IN : In n l), n <= list_max l.
Proof.
  induction l; i; ss. des; subst.
  - apply Nat.le_max_l.
  - specialize (IHl _ IN). etransitivity. apply IHl. apply Nat.le_max_r.
Qed.

Fixpoint findl {A} (f : A -> nat) (l : list A) (n : nat) : option A :=
  match l with
  | nil => None
  | cons a' l' => if (Nat.eqb (f a') n) then Some a' else findl f l' n
  end.
Lemma findl_sound {A} (f : A -> nat) (l : list A) a
  (IN : In a l) :
  exists a', In a' l /\ findl f l (list_max (map f l)) = Some a' /\ f a' = list_max (map f l).
Proof.
  depgen a. depgen l. induction l; ss; i.
  des; subst; des_ifs.
  - apply PeanoNat.Nat.eqb_eq in Heq.
    rewrite <- Heq. eauto.
  - apply PeanoNat.Nat.eqb_neq in Heq.
    assert (Nat.max (f a0) (list_max (map f l)) = list_max (map f l)). {
      pose proof (Nat.max_spec_le (f a0) (list_max (map f l))). des; ss. rewrite <- H0 in Heq at 1. ss. }
    rewrite H. destruct l; ss.
    + exfalso. apply Heq. symmetry. apply Nat.max_l. apply Nat.le_0_l.
    + hexploit (IHl a); eauto.
      i. des; subst; des_ifs; exists a'; eauto.
  - apply PeanoNat.Nat.eqb_eq in Heq.
    rewrite <- Heq. eauto.
  - apply PeanoNat.Nat.eqb_neq in Heq.
    assert (Nat.max (f a) (list_max (map f l)) = list_max (map f l)). {
      pose (Nat.max_spec_le (f a) (list_max (map f l))). des; ss. rewrite <- o0 in Heq at 1. ss. }
    rewrite H. specialize (IHl _ IN). des.
    exists a'. eauto.
Qed.

Definition findl' {A} (f : A -> nat) (l : list A) a
  (IN : In a l) : A :=
  match l with
  | nil => a (* no-no *)
  | cons _ _ => match findl f l (list_max (map f l)) with
    | None => a (* no-no *)
    | Some a' => a'
    end
  end.
Lemma findl'_sound {A} (f : A -> nat) (l : list A) a
  (IN : In a l) :
  In (findl' f l a IN) l /\ f (findl' f l a IN) = list_max (map f l).
Proof.
  unfold findl'.
  pose proof (findl_sound f _ _ IN). des.
  split; des_ifs.
Qed.
Lemma findl'_sound2 {A} (f : A -> nat) (l : list A) a
  (IN : In a l) :
  forall a' (IN' : In a' l), f a' <= f (findl' f l a IN).
Proof.
  pose proof (findl'_sound f _ _ IN). des.
  i. rewrite H0. apply list_max_sound.
  apply in_map; ss.
Qed.

Theorem forall2_length :
  forall {A B} (l : list A) (l' : list B) R (fa : Forall2 R l l'), length l = length l'.
Proof.
  i. depgen l'. induction l; i; ss; depdes fa; ss.
  apply f_equal. apply IHl. ss.
Qed.
Theorem forall2_impl :
  forall {A B} (l : list A) (l' : list B) (R R': A -> B -> Prop) (RIMPLY: forall a b, R a b -> R' a b) (fa : Forall2 R l l'), Forall2 R' l l'.
Proof.
  i. depgen l'. induction l; i; ss; depdes fa; eauto.
Qed.