Require Import auxtactics.
From Coq Require Import Lia PeanoNat Arith.
Require Import sflib.

Lemma div_lemma1 : forall n, (1 <= fst (Nat.divmod n 1 1 1))%nat.
Proof.
  i. epose Nat.divmod_spec.
  specialize (y n 1 1 1). destruct (Nat.divmod n 1 1 1). ss.
  destruct n0; try nia. exfalso. assert (1 <= 1)%nat by nia. specialize (y H).
  ss. des. destruct n1; nia.
Qed.

Lemma div_lemma2 : forall n, (fst (Nat.divmod (n - 1) 1 0 0) + 1 <= fst (Nat.divmod n 1 1 1))%nat.
Proof.
  i. epose Nat.divmod_spec.
  destruct n; ss.
  replace (n-0) with n by nia.
  pose proof (y n 1 0 0).
  pose proof (y n 1 1 0).
  destruct (Nat.divmod n 1 0 0). destruct (Nat.divmod n 1 1 0). ss.
  assert (0 <= 1)%nat by nia. specialize (H H1). specialize (H0 H1).
  des.
  replace (n+0+1) with (S n) in H by nia.
  replace (n+2+1) with (S (S (S n))) in H0 by nia.
  replace (n0+0) with n0 in H by nia.
  replace (n2+0) with n2 in H0 by nia.
  rewrite H in H0.
  destruct n1, n3; nia.
Qed.

Lemma div_lemma3 : forall n, (2 * (S (n - 1) / 2) <= n)%nat.
Proof.
  i. epose Nat.divmod_spec.
  destruct n; ss.
  replace (n-0) with n by nia.
  pose proof (y n 1 0 0). destruct (Nat.divmod n 1 0 0). ss.
  assert (0 <= 1)%nat by nia. specialize (H H0).
  des.
  replace (n+0+1) with (S n) in H by nia.
  replace (n0+0) with n0 in H by nia.
  replace (n0+0) with n0 by nia.
  rewrite H. nia.
Qed.

Lemma div_lemma4 : forall n, (1 <= n)%nat -> (1 <= fst (Nat.divmod n 1 0 0))%nat.
Proof.
  i. epose Nat.divmod_spec.
  specialize (y n 1 0 0). destruct (Nat.divmod n 1 0 0). ss.
  destruct n1; nia.
Qed.

Lemma div_lemma5 : forall n, (1 <= n)%nat -> (S (fst (Nat.divmod (n - 2) 1 0 0)) <= fst (Nat.divmod n 1 0 0))%nat.
Proof.
  i. epose Nat.divmod_spec.
  pose proof (y (n - 2) 1 0 0). destruct (Nat.divmod (n - 2) 1 0 0). ss.
  specialize (y n 1 0 0). destruct (Nat.divmod n 1 0 0). ss.
  des_ifs; nia.
Qed.

Lemma div_lemma6 : forall n, (S n <= fst (Nat.divmod (n * 3) 1 3 0))%nat.
Proof.
  i. epose Nat.divmod_spec.
  specialize (y (n * 3) 1 3 0). destruct (Nat.divmod (n * 3) 1 3 0). ss.
  assert (0 <= 1)%nat by nia. specialize (y H).
  des_ifs; nia.
Qed.

Lemma div_lemma7 : forall n, (fst (Nat.divmod (n - 1 - 1) 1 0 0) * 2 <= n - 1)%nat.
Proof.
  i. epose Nat.divmod_spec.
  specialize (y (n - 1 - 1) 1 0 0). destruct (Nat.divmod (n - 1 - 1) 1 0 0). ss.
  des_ifs; nia.
Qed.

Definition div' (m n : nat) : nat := m / n.
Reserved Notation "x // y" (at level 40, left associativity).
Infix "//" := div' : nat_scope.

Lemma div'_sound1 : forall (m n : nat), (div' m n) * n <= m.
Proof.
  i. unfold div', "/". des_ifs; try nia.
  pose proof (Nat.divmod_spec m n0 0 n0). hexploit H. { ss. } i.
  des_ifs. ss. nia.
Qed.
Lemma div'_sound2 : forall (m n : nat), n = 0 \/ m < (div' m n) * n + n.
Proof.
  i. unfold div', "/". des_ifs; try nia.
  right. pose proof (Nat.divmod_spec m n0 0 n0). hexploit H. { ss. } i.
  des_ifs. ss. nia.
Qed.
Lemma div'_unfold : div' = Nat.div.
Proof.
  ss.
Qed.
Global Opaque div'.

Ltac catchdiv_step := let DIV1 := fresh "DIV1" in let DIV2 := fresh "DIV2" in
  match goal with
  | [ |- context[div' ?m ?n] ] =>
    lazymatch goal with
    | _ : (div' m n * n <= m) |- _ =>
      fail
    | _ =>
      pose proof (div'_sound1 m n) as DIV1;
      pose proof (div'_sound2 m n) as DIV2
    end
  | H : context[div' ?m ?n] |- _ =>
    lazymatch goal with
    | _ : (div' m n * n <= m) |- _ =>
      fail
    | _ =>
      pose proof (div'_sound1 m n) as DIV1;
      pose proof (div'_sound2 m n) as DIV2
    end
  end.
Ltac catchdiv :=
  repeat catchdiv_step.
Ltac dnia :=
  catchdiv; nia.