Require Import strong_em decidable_equality.

Definition all_eq_dec {A : Type}
  (a1 a2 : A) : decidable_eq a1 a2.
Proof.
  apply strong_em.
Qed.