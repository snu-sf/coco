Require Import cocopre bintreep.
Import BintreepAll.

Theorem map_is_id {T : Type} : @map T T id = id.
Proof.
  extensionality x.
  eapply bintreep_bisim_eq. depgen x.
  pcofix CIH. i. pfold. econs.
  rewrite <- map_fix. unfold mapF.
  cosimpl_bintreep.
  des_ifs.
  - destruct u. unfold id. rewrite Heq. econs.
  - unfold id at 4. rewrite Heq.
    destruct p, p. econs.
    splits; ss.
    + right. auto.
    + right. auto.
Qed.