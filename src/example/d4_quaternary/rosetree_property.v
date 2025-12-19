Require Import cocopre rosetree.
Import RosetreeAll.

Theorem map_is_id {T : Type} : @map T T id = id.
Proof.
  extensionality x.
  eapply rosetree_bisim_eq. depgen x.
  pcofix CIH. i. pfold. econs.
  rewrite <- map_fix. unfold mapF.
  cosimpl_rosetree.
  split; ss.
  unfold id at 2.
  remember (tail x). clear Heql.
  induction l; econs; ss.
  right. auto.
Qed.