Require Import Eqdep_dec.

Lemma bool_eq_uip : forall (x y : bool) (p1 p2 : x = y),
  p1 = p2.
Proof.
  apply eq_proofs_unicity. intros x y.
  destruct x, y; eauto; right; intro; inversion H.
Qed.
Lemma bool_eq_uip' : forall (x : bool) (p1 : x = x),
  p1 = eq_refl.
Proof.
  intros. apply bool_eq_uip.
Qed.