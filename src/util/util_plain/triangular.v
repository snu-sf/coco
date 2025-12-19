Require Import auxtactics.
From Coq Require Import Lia PeanoNat Arith.
Require Import sflib div_tools.

(* Independent definition of `triangular` function *)
(* triangular n = n*(n+1)/2 *)
Fixpoint triangular n : nat :=
  match n with
  | 0 => 0
  | S m => S m + triangular m
  end.

Lemma triangular_unfold_0 : triangular 0 = 0.
Proof.
  reflexivity.
Qed.
Lemma triangular_unfold n : triangular (S n) = S n + triangular n.
Proof.
  reflexivity.
Qed.
Lemma triangular_lt n (LT : 0 < n) : n <= triangular n.
Proof.
  induction n; simpl; nia.
Qed.
Lemma triangular_mon n m (LT : n <= m) : triangular n <= triangular m.
Proof.
  depgen n. induction m; i; simpl.
  - replace n with 0 by nia. rewrite triangular_unfold_0. nia.
  - destruct n; simpl; try nia.
    specialize (IHm n). nia.
Qed.
Global Opaque triangular.

(* solver for triangular *)
Ltac catchtri0_step := let TRI0 := fresh "TRI0" in
  match goal with
  | H : ?n <= ?m |- _ =>
    lazymatch goal with
    | _ : triangular n <= triangular m |- _ =>
      fail
    | _ =>
      pose proof (triangular_mon _ _ H) as TRI0
    end
  end.
Ltac catchtri0 :=
  do 2 (try catchtri0_step).
Ltac catchtri1_step := let TRI1 := fresh "TRI1" in let TRI2 := fresh "TRI2" in
  match goal with
  | [ |- context[triangular ?n] ] =>
    lazymatch goal with
    | [ |- context[triangular 0] ] =>
      rewrite triangular_unfold_0
    | _ : (0 < n -> n <= triangular n) |- _ =>
      fail
    | _ : (n <= triangular n) |- _ =>
      fail
    | _ =>
      pose proof (triangular_lt n) as TRI1;
      try (assert (0 < n) as TRI2 by nia; specialize (TRI1 TRI2); clear TRI2)
    end
  | H : context[triangular ?n] |- _ =>
    lazymatch goal with
    | H2 : context[triangular 0] |- _ =>
      rewrite triangular_unfold_0 in H2
    | _ : (0 < n -> n <= triangular n) |- _ =>
      fail
    | _ : (n <= triangular n) |- _ =>
      fail
    | _ =>
      pose proof (triangular_lt n) as TRI1;
      try (assert (0 < n) as TRI2 by nia; specialize (TRI1 TRI2); clear TRI2)
    end
  end.
Ltac catchtri1 :=
  repeat catchtri1_step.
Ltac catchtri2_step := let TRI1 := fresh "TRI1" in
  match goal with
  | [ |- context[triangular (S ?n)] ] =>
    lazymatch goal with
    | _ : (triangular (S n) = S n + triangular n) |- _ =>
      fail
    | _ =>
      pose proof (triangular_unfold n) as TRI1
    end
  | H : context[triangular (S ?n)] |- _ =>
    lazymatch goal with
    | _ : (triangular (S n) = S n + triangular n) |- _ =>
      fail
    | _ =>
      pose proof (triangular_unfold n) as TRI1
    end
  end.
Ltac catchtri2 :=
  do 2 (try catchtri2_step).
Ltac triminus0 :=
  repeat match goal with
  | [ |- context[triangular (?n - 0)] ] =>
    replace (triangular (n-0)) with (triangular n) by (f_equal; nia)
  end.
Ltac tnia :=
  triminus0; catchtri0; catchtri1; catchtri2; nia.