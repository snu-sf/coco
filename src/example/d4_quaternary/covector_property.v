Require Import cocopre covector.
Import CovectorAll.

Theorem map_is_id {T : Type} : forall h, @map T T id h = id.
Proof.
  i. extensionality x.
  eapply covector_bisim_eq. depgen h.
  pcofix CIH. i. pfold.
  destruct h; [destruct n|]; try econs.
  - specialize (CIH (fnt n) (tail (fnt n) x)).
    rewrite <- map_fix. unfold mapF. unfold id in *.
    eapply (_covector_bisim_gen1 _ (fnt n)). cosimpl_covector.
    split; ss.
    right. eauto.
  - specialize (CIH infinity (tail infinity x)).
    rewrite <- map_fix. unfold mapF. unfold id in *.
    eapply (_covector_bisim_gen1 _ infinity). cosimpl_covector.
    split; ss.
    right. eauto.
Qed.