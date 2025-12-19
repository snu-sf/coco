Require Import cocopre conat.
Import ConatAll.

Theorem cnadd_identitiy_right : forall c, cnadd (c, cnO tt) = c.
Proof.
  i. rewrite <- cnadd_fix. unfold cnaddF. ss. cosimpl_conat. ss.
Qed.

Theorem cnadd_identitiy_left : forall c, cnadd (cnO tt, c) = c.
Proof.
  i. eapply conat_bisim_eq. depgen c. pcofix CIH; i.
  pfold. econs. rewrite <- cnadd_fix. unfold cnaddF. ss.
  remember (cnunfold c). destruct s.
  - destruct u. cosimpl_conat. econs.
  - cosimpl_conat. econs. right. auto.
Qed.

Lemma cnunfold_inl : forall c (EQ : cnunfold c = inl tt), c = cnO tt.
Proof.
  i. pose proof (cnfoldcnOcnS_simpl c). rewrite EQ in H. ss.
Qed.
Lemma cnunfold_inr : forall c c' (EQ : cnunfold c = inr c'), c = cnS c'.
Proof.
  i. pose proof (cnfoldcnOcnS_simpl c). rewrite EQ in H. ss.
Qed.

Variant cnadd_clos (r: conat -> conat -> Prop) : conat -> conat -> Prop :=
| _r_clos a b (RAB : r a b) : cnadd_clos r a b
| _refl_clos a : cnadd_clos r a a
| _sym_clos a b (RAB : r a b) : cnadd_clos r b a
| _trans_clos a b c (RAB : r a b) (RBC : r b c) : cnadd_clos r a c
| _cnS_clos a b (RAB : r a b) : cnadd_clos r (cnS a) (cnS b)
| _cnadd_clos a b : cnadd_clos r (cnadd (a, b)) (cnadd (b, a))
.

Lemma cnadd_clos_monotone : monotone2 (cnadd_clos).
Proof.
  ii. inv IN.
  - econs; eauto.
  - apply _refl_clos.
  - apply _sym_clos; eauto.
  - eapply _trans_clos; eauto.
  - apply _cnS_clos. auto.
  - apply _cnadd_clos.
Qed.
#[local] Hint Extern 0 (monotone2 cnadd_clos) =>
  apply cnadd_clos_monotone : paco.
(* Hint Resolve cnadd_clos_monotone: paco. *)

Lemma cnadd_clos_spec :
  cnadd_clos <3= gupaco2 (conat_bisim_gen) (cpn2 conat_bisim_gen).
Proof.
  eapply wrespect2_uclo.
  - auto with paco.
  - econs.
    * auto with paco.
    * i. depdes PR.
      + apply GF in RAB.
        depdes RAB. des.
        econs.
        depdes conat_bisim_Gen0.
        -- rewrite <- x0, <- x. econs.
        -- rewrite <- x0, <- x. econs. apply rclo2_base. auto.
      + econs.
        remember (cnunfold a). destruct s.
        -- destruct u. econs.
        -- econs. eapply rclo2_clo.
           eapply _refl_clos.
      + apply GF in RAB.
        depdes RAB. des.
        econs.
        depdes conat_bisim_Gen0.
        -- rewrite <- x0, <- x. econs.
        -- rewrite <- x0, <- x. econs. apply rclo2_clo.
           eapply _sym_clos. left. ss.
      + apply GF in RAB, RBC.
        depdes RAB. depdes RBC. des.
        econs.
        depdes conat_bisim_Gen0 conat_bisim_Gen1.
        -- rewrite <- x0, <- x. econs.
        -- rewrite <- x1 in x2. inv x2.
        -- rewrite <- x1 in x2. inv x2.
        -- rewrite <- x1 in x2. inv x2. rewrite <- x0, <- x.
           econs. apply rclo2_clo.
           eapply _trans_clos. left. eauto. left. ss.
      + econs.
        cosimpl_conat. econs. eapply rclo2_base. auto.
      + econs.
        rewrite <- cnadd_fix. unfold cnaddF.
        ss. des_ifs.
        -- destruct u, u0. rewrite Heq. econs.
        -- destruct u. cosimpl_conat. econs.
           apply cnunfold_inl in Heq. rewrite Heq. rewrite cnadd_identitiy_left.
           apply rclo2_clo. eapply _refl_clos.
        -- destruct u. cosimpl_conat. rewrite Heq. econs.
           apply cnunfold_inl in Heq0. rewrite Heq0. rewrite cnadd_identitiy_left.
           apply rclo2_clo. eapply _refl_clos.
        -- cosimpl_conat. econs.
           apply cnunfold_inr in Heq, Heq0. rewrite Heq, Heq0.
           eapply rclo2_clo. eapply _trans_clos.
           ** eapply rclo2_clo. eapply _cnadd_clos.
           ** eapply rclo2_clo. eapply _sym_clos.
              eapply rclo2_clo. eapply _trans_clos.
              ++ eapply rclo2_clo. apply _cnadd_clos.
              ++ rewrite <- cnadd_fix. unfold cnaddF. ss. cosimpl_conat.
                  eapply rclo2_clo. apply _cnS_clos.
                  eapply rclo2_clo. apply _cnadd_clos.
Qed.
#[local] Hint Resolve cpn2_wcompat : paco.

Theorem cnadd_comm : forall c1 c2, cnadd (c1, c2) = cnadd (c2, c1).
Proof.
  i. eapply conat_bisim_eq. depgen c2. depgen c1.
  ginit. gcofix CIH. i.
  rewrite <- cnadd_fix. unfold cnaddF. ss.
  des_ifs.
  - destruct u, u0. gstep. econs. rewrite Heq, Heq0. econs.
  - destruct u. gstep. econs. cosimpl_conat. rewrite Heq0. econs.
    apply cnunfold_inl in Heq. rewrite Heq. rewrite cnadd_identitiy_left.
    guclo (cnadd_clos_spec). apply _refl_clos.
  - destruct u. gstep. econs. cosimpl_conat. rewrite Heq. econs.
    apply cnunfold_inl in Heq0. rewrite Heq0. rewrite cnadd_identitiy_left.
    guclo (cnadd_clos_spec). apply _refl_clos.
  - gstep. econs. cosimpl_conat. econs.
    apply cnunfold_inr in Heq, Heq0. rewrite Heq, Heq0.
    guclo (cnadd_clos_spec).
    eapply _trans_clos.
    + eapply cnadd_clos_spec. apply _cnadd_clos.
    + guclo (cnadd_clos_spec). apply _sym_clos.
      guclo (cnadd_clos_spec). eapply _trans_clos.
      * eapply cnadd_clos_spec. apply _cnadd_clos.
      * rewrite <- cnadd_fix. unfold cnaddF. ss. cosimpl_conat.
        guclo (cnadd_clos_spec). apply _cnS_clos.
        eapply cnadd_clos_spec. apply _cnadd_clos.
Qed.

Theorem cnadd_cnS_right : forall c1 c2, cnadd (c1, cnS c2) = cnS (cnadd (c1, c2)).
Proof.
  i. rewrite <- cnadd_fix. unfold cnaddF at 1. rewrite cnadd_fix. ss. cosimpl_conat. ss.
Qed.
Theorem cnadd_cnS_left : forall c1 c2, cnadd (cnS c1, c2) = cnS (cnadd (c1, c2)).
Proof.
  i. rewrite cnadd_comm. rewrite cnadd_cnS_right. rewrite cnadd_comm. ss.
Qed.

Theorem cnadd_assoc : forall c1 c2 c3, cnadd (cnadd (c1, c2), c3) = cnadd (c1, cnadd (c2, c3)).
Proof.
  i. eapply conat_bisim_eq. depgen c3. depgen c2. depgen c1.
  ginit. gcofix CIH. i.
  rewrite <- cnadd_fix. unfold cnaddF. ss. cosimpl_conat.
  des_ifs.
  - guclo (cnadd_clos_spec). apply _refl_clos.
  - guclo (cnadd_clos_spec). apply _cnS_clos. guclo (cnadd_clos_spec). apply _refl_clos.
  - cosimpl_conat in Heq1. inv Heq1.
  - cosimpl_conat in Heq1. inv Heq1. guclo (cnadd_clos_spec). apply _cnS_clos.
    destruct u. apply cnunfold_inl in Heq0. rewrite Heq0. rewrite cnadd_identitiy_left.
    guclo (cnadd_clos_spec). apply _refl_clos.
  - cosimpl_conat in Heq1. inv Heq1.
  - cosimpl_conat in Heq1. inv Heq1.
    gstep. econs. cosimpl_conat. econs.
    apply cnunfold_inr in Heq, Heq0. rewrite Heq0.
    do 2 rewrite cnadd_cnS_left. rewrite cnadd_cnS_right.
    guclo (cnadd_clos_spec). apply _cnS_clos.
    gbase. auto.
Qed.

Theorem cnadd_cinfinity_right : forall c, cnadd (c, cinfinity) = cinfinity.
Proof.
  i. eapply conat_bisim_eq. depgen c. pcofix CIH; i.
  pfold. econs. rewrite <- cinfinity_fix. rewrite cnadd_cnS_right. cosimpl_conat. econs.
  right. auto.
Qed.
Theorem cnadd_cinfinity_left : forall c, cnadd (cinfinity, c) = cinfinity.
Proof.
  i. rewrite cnadd_comm. apply cnadd_cinfinity_right.
Qed.