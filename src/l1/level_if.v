Require Import l0all ctt.
Require Import sflib.
(* Axioms *)
Require Import utilaxiomall.

Definition level_at {A : Type} {C : A -> CTT}
  (a : A) (n : level (C a)) :
  level (A [|->>] C) :=
  Some (fun a' => match strong_em (a = a') with
    | left EQ => eq_rect _ (fun a => level (C a)) n _ EQ
    | right _ => level_bot
    end).
Definition level_if {A : Type} {C : A -> CTT}
  (Pr : A -> Prop) (n : forall a, level (C a)) :
  level (A [|->>] C) :=
  Some (fun a => match strong_em (Pr a) with
    | left _ => n a
    | right _ => level_bot
    end).
Definition level_ifel {A : Type} {C : A -> CTT}
  (Pr : A -> Prop) (n1 n2 : forall a, level (C a)) :
  level (A [|->>] C) :=
  Some (fun a => match strong_em (Pr a) with
    | left _ => n1 a
    | right _ => n2 a
    end).
Definition level_ifelif {A : Type} {C : A -> CTT}
  (Pr1 Pr2 : A -> Prop) (n1 n2 : forall a, level (C a)) :
  level (A [|->>] C) :=
  Some (fun a => match strong_em (Pr1 a) with
    | left _ => n1 a
    | right _ => match strong_em (Pr2 a) with
      | left _ => n2 a
      | right _ => level_bot
      end
    end).
Definition level_ififel {A : Type} {C : A -> CTT}
  (Pr1 Pr2 : A -> Prop) (n1 n2 : forall a, level (C a)) :
  level (A [|->>] C) :=
  Some (fun a => match strong_em (Pr1 a) with
    | left _ => match strong_em (Pr2 a) with
      | left _ => n1 a
      | right _ => n2 a
      end
    | right _ => level_bot
    end).
Definition level_ifelifel {A : Type} {C : A -> CTT}
  (Pr1 Pr2 : A -> Prop) (n1 n2 n3 : forall a, level (C a)) :
  level (A [|->>] C) :=
  Some (fun a => match strong_em (Pr1 a) with
    | left _ => n1 a
    | right _ => match strong_em (Pr2 a) with
      | left _ => n2 a
      | right _ => n3 a
      end
    end).

Lemma NonDgnFunCTT_dimeq {A : Type} {C : A -> CTT}
  (c c' : <[ A [|->>] C ]>) a
  (FULLEQ : forall (n : nat), eq_upto (level_if (fun a' => a = a') (fun _ => level_each n)) c c') :
  c a = c' a.
Proof.
  eapply full_eq_upto_unif. i.
  specialize (FULLEQ n a). fold @eq_upto in *. ss. des_ifs.
Qed.
Lemma NonDgnFunCTT_dimeq_inv {A : Type} {C : A -> CTT}
  (c c' : <[ A [|->>] C ]>) a
  (EQAT : c a = c' a) :
  forall (n : nat), eq_upto (level_if (fun a' => a = a') (fun _ => level_each n)) c c'.
Proof.
  i. rewrite_eq_upto. ss. i. des_ifs.
  - rewrite EQAT. reflexivity.
  - apply eq_upto_level_bot.
Qed.

Definition propagateP_G {A C D} (K' : A -> Prop) : Rel2 (level (A [|->>] C)) (level D) := fun m n =>
  (forall (UNIF : n <l= level_each 0),
    m <l= level_ifel K' (fun _ => level_each 0) (fun _ => level_bot)) /\
  (forall fl (UNIF : n <l= level_each (S fl)),
    m <l= level_ifel K' (fun _ => level_each (S fl)) (fun _ => level_each fl)).