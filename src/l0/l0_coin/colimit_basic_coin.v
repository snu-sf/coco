Require Import l0catall.
Require Import eq_upto_coin.
From Coq Require Import RelationClasses Lia.
From Paco Require Import paco.
Require Import sflib.
(* Axioms *)
From Coq Require Import FunctionalExtensionality Eqdep.

Section Colimit_basic.

Variable C: SPE.

Definition shaper {X} {i : C.(speI)}
  (c : Ctn C X i) : (C.(speSPF) i).(shape) :=
  match c with
  | node a chl => a
  end.

Lemma eqseries_coin_conveyance
  (i : C.(speI))
  (f : nat -> <[ C | i ]>)
  (EQSERIES: is_eqseries_coin f)
  (a : (speSPF C i).(shape))
  (chl : forall j : C.(speI), degree a j -> <[ C | j ]>)
  (Heqc : @node C _ _ a chl = cdes (f 1))
  (H0 : forall n : nat, shaper (cdes (f 1)) = shaper (cdes (f (S n))))
  (j : C.(speI))
  (X : degree a j)
  : is_eqseries_coin
  (fun n : nat =>
   let c := cdes (f (S n)) in
   let Heqc0 : c = cdes (f (S n)) := eq_refl in
   match c as c0 return (c0 = cdes (f (S n)) -> <[ C | j ]>) with
   | node a0 chl0 =>
       (fun (a1 : shape)
          (chl1 : forall j0 : speI C, degree a1 j0 -> <[ C | j0 ]>)
          (Heqc1 : node a1 chl1 = cdes (f (S n))) =>
        let H1 : a = a1 :=
          let H1 : shaper (cdes (f 1)) = shaper (cdes (f (S n))) := H0 n in
          let H2 : shaper (node a chl) = shaper (cdes (f (S n))) :=
            eq_ind_r
              (fun c0 : Ctn C (coin C) i =>
               shaper c0 = shaper (cdes (f (S n)))) H1 Heqc in
          let H3 : shaper (node a chl) = shaper (node a1 chl1) :=
            eq_ind_r
              (fun c0 : Ctn C (coin C) i => shaper (node a chl) = shaper c0)
              H2 Heqc1 in
          (H3 : a = a1) : a = a1 in
        eq_rect_r
          (fun a2 : shape =>
           forall chl2 : forall j0 : speI C, degree a2 j0 -> <[ C | j0 ]>,
           node a2 chl2 = cdes (f 1) -> degree a2 j -> <[ C | j ]>)
          (fun (chl2 : forall j0 : speI C, degree a1 j0 -> <[ C | j0 ]>)
             (_ : node a1 chl2 = cdes (f 1)) (X0 : degree a1 j) =>
           chl1 j X0) H1 chl Heqc X) a0 chl0
   end Heqc0).
Proof.
  pose True as H.
  ii. ss.
  specialize (EQSERIES (S n)).
  ss.
  pose (cdes (f (S n))) as cSn. fold cSn.
  pose (cdes (f (S (S n)))) as cSSn. fold cSSn.
  unfold coin_unfold in EQSERIES.
  pose (cdes (f (S n))). assert (cSn = c) by ss.
  pose (cdes (f (S (S n)))). assert (cSSn = c0) by ss.
  destruct c, c0.
  fold cSn cSSn in EQSERIES.
  rewrite H1 in EQSERIES. rewrite H2 in EQSERIES.
  unfold Ctn_to_F in EQSERIES. rj2 EQSERIES. inversion EQSERIES. subst.
  assert (f0 = chl0). { depdes H5. ss. }
  assert (f3 = chl1). { depdes H7. ss. }
  subst. clear H5 H7.
  assert (a = a1).
  { specialize (H0 n). fold cSn in H0. rewrite H1 in H0. rewrite <- Heqc in H0. ss. }
  subst.
  specialize (H4 j X).
  match goal with
  | |- eq_upto_coin _ ?x ?y =>
    replace x with (chl0 j X)
  end.
  2 : {
    match goal with
    | |- _ = ?x =>
      replace x with
      (match cSn as c return (c = cSn -> <[ C | j ]>) with
      | node a chl2 =>
          fun Heqc0 : node a chl2 = cSn =>
          eq_rect_r
            (fun a0 : shape =>
             forall chl3 : forall j0 : speI C, degree a0 j0 -> <[ C | j0 ]>,
             node a0 chl3 = cdes (f 1) -> degree a0 j -> <[ C | j ]>)
            (fun (chl3 : forall j0 : speI C, degree a1 j0 -> <[ C | j0 ]>)
               (_ : node a1 chl3 = cdes (f 1)) (X0 : degree a1 j) =>
             chl0 j X0)
            (eq_refl) chl Heqc X
      end eq_refl)
      end.
    * unfold eq_rect_r. des_ifs.
    * remember (
        fun a chl2 =>
        (fun _ : node a chl2 = cSn =>
          eq_rect_r
          (fun a0 : shape => forall chl3 : forall j0 : speI C, degree a0 j0 -> <[ C | j0 ]>, node a0 chl3 = cdes (f 1) -> degree a0 j -> <[ C | j ]>)
          (fun (chl3 : forall j0 : speI C, degree a1 j0 -> <[ C | j0 ]>) (_ : node a1 chl3 = cdes (f 1)) (X0 : degree a1 j) => chl0 j X0) eq_refl chl Heqc X)
      ) as f1.
      remember (
        fun a chl2 =>
        (fun Heqc0 : node a chl2 = cSn =>
          eq_rect_r
            (fun a0 : shape => forall chl3 : forall j0 : speI C, degree a0 j0 -> <[ C | j0 ]>, node a0 chl3 = cdes (f 1) -> degree a0 j -> <[ C | j ]>)
            (fun (chl3 : forall j0 : speI C, degree a j0 -> <[ C | j0 ]>) (_ : node a chl3 = cdes (f 1)) (X0 : degree a j) => chl2 j X0)
            (eq_ind_r (fun c : Ctn C (coin C) i => a1 = shaper c) (eq_ind_r (fun c : Ctn C (coin C) i => shaper c = shaper cSn) (H0 n) Heqc) Heqc0) chl
            Heqc X)
      ) as f2.
      assert (f1 = f2).
      { extensionality a. extensionality chl2. rewrite Heqf1. rewrite Heqf2.
        i. extensionality Heq. unfold eq_rect_r. ss.
        assert (a = a1). { rewrite H1 in Heq. depdes Heq. ss. }
        subst.
        match goal with
        | |- _ = eq_rect _ _ _ _ ?EQ _ _ _ =>
          remember EQ
        end.
        assert (e = eq_refl) by apply UIP. rewrite H3. ss. clear dependent e. rewrite H1 in Heq. depdes Heq. ss.
      }
      eapply equal_f.
      match goal with
      | |- ?x = ?y =>
        replace x with
        (match cSn as c return (c = cSn -> <[ C | j ]>) with
          | node a chl2 => f2 a chl2
        end)
      end.
      { rewrite Heqf2. ss. }
      match goal with
      | |- ?x = ?y =>
        replace y with
        (match cSn as c return (c = cSn -> <[ C | j ]>) with
          | node a chl2 => f1 a chl2
        end)
      end.
      { rewrite H3. ss. }
      { rewrite Heqf1. ss. }
  }
  match goal with
  | |- eq_upto_coin _ ?x ?y =>
    replace y with (chl1 j X)
  end.
  2 : { match goal with
    | |- _ = ?x =>
      replace x with
      (match cSSn as c return (c = cSSn -> <[ C | j ]>) with
      | node a chl2 =>
          fun Heqc0 : node a chl2 = cSSn =>
          eq_rect_r
            (fun a0 : shape =>
             forall chl3 : forall j0 : speI C, degree a0 j0 -> <[ C | j0 ]>,
             node a0 chl3 = cdes (f 1) -> degree a0 j -> <[ C | j ]>)
            (fun (chl3 : forall j0 : speI C, degree a1 j0 -> <[ C | j0 ]>)
               (_ : node a1 chl3 = cdes (f 1)) (X0 : degree a1 j) =>
             chl1 j X0)
            (eq_refl) chl Heqc X
      end eq_refl)
      end.
    * unfold eq_rect_r. des_ifs.
    * remember (
        fun a chl2 =>
        (fun _ : node a chl2 = cSSn =>
          eq_rect_r
          (fun a0 : shape => forall chl3 : forall j0 : speI C, degree a0 j0 -> <[ C | j0 ]>, node a0 chl3 = cdes (f 1) -> degree a0 j -> <[ C | j ]>)
          (fun (chl3 : forall j0 : speI C, degree a1 j0 -> <[ C | j0 ]>) (_ : node a1 chl3 = cdes (f 1)) (X0 : degree a1 j) => chl1 j X0) eq_refl chl Heqc X)
      ) as f1.
      remember (
        fun a chl2 =>
        (fun Heqc0 : node a chl2 = cSSn =>
          eq_rect_r
            (fun a0 : shape => forall chl3 : forall j0 : speI C, degree a0 j0 -> <[ C | j0 ]>, node a0 chl3 = cdes (f 1) -> degree a0 j -> <[ C | j ]>)
            (fun (chl3 : forall j0 : speI C, degree a j0 -> <[ C | j0 ]>) (_ : node a chl3 = cdes (f 1)) (X0 : degree a j) => chl2 j X0)
            (eq_ind_r (fun c : Ctn C (coin C) i => a1 = shaper c) (eq_ind_r (fun c : Ctn C (coin C) i => shaper c = shaper cSSn) (H0 (S n)) Heqc) Heqc0) chl
            Heqc X)
      ) as f2.
      assert (f1 = f2).
      { extensionality a. extensionality chl2. rewrite Heqf1. rewrite Heqf2.
        i. extensionality Heq. unfold eq_rect_r. ss.
        assert (a = a1). { rewrite H2 in Heq. depdes Heq. ss. }
        subst.
        match goal with
        | |- _ = eq_rect _ _ _ _ ?EQ _ _ _ =>
          remember EQ
        end.
        assert (e = eq_refl) by apply UIP. rewrite H3. ss. clear dependent e. rewrite H2 in Heq. depdes Heq. ss.
      }
      eapply equal_f.
      match goal with
      | |- ?x = ?y =>
        replace x with
        (match cSSn as c return (c = cSSn -> <[ C | j ]>) with
          | node a chl2 => f2 a chl2
        end)
      end.
      { rewrite Heqf2. ss. }
      match goal with
      | |- ?x = ?y =>
        replace y with
        (match cSSn as c return (c = cSSn -> <[ C | j ]>) with
          | node a chl2 => f1 a chl2
        end)
      end.
      { rewrite H3. ss. }
      { rewrite Heqf1. ss. }
  }
  assumption.
Qed.

Lemma shaper_eq1 {i : C.(speI)}
  (f : nat -> <[ C | i ]>)
  (c : <[ C | i ]>)
  (H : forall n : nat, eq_upto_coin 1 c (f (S n))) :
  forall n, shaper (cdes c) = shaper (cdes (f (S n))).
Proof.
  i. specialize (H n). ss. unfold coin_unfold, Ctn_to_F in H.
  remember (cdes c).
  remember (cdes (f (S n))).
  destruct c0, c1. ss. rj2 H.
  inversion H. reflexivity.
Qed.

Program Definition colimit_coin_basic_pre : forall i, ({ ds : nat -> <[ C | i ]> | is_eqseries_coin ds }) -> <[ C | i ]> :=
  coalg_morphism C (fun i => { ds : nat -> <[ C | i ]> | is_eqseries_coin ds })
    (fun i dses => _).
Next Obligation.
  rename dses into f. rename H into EQSERIES.
  apply Ctn_to_F.
  remember (cdes (f 1)). destruct c.
  assert (forall n, eq_upto_coin 1 (f 1) (f (S n))).
  { apply eqseries_coin_converges1; ss. }
  assert (forall n, shaper (cdes (f 1)) = shaper (cdes (f (S n)))).
  { apply shaper_eq1; ss. }
  unshelve econs. { exact a. }
  i. unshelve econs.
  { intro n.
    remember (cdes (f (S n))). destruct c.
    assert (a = a0).
    { specialize (H0 n). rewrite <- Heqc in H0. rewrite <- Heqc0 in H0. ss. }
    subst.
    exact (chl0 j X). }
  exact (eqseries_coin_conveyance i f EQSERIES a chl Heqc H0 j X).
Defined.
Definition colimit_coin_basic_pre_c_diag_commute : c_diag_commute C (fun i => { ds : nat -> <[ C | i ]> | is_eqseries_coin ds }) _ colimit_coin_basic_pre :=
  coalg_morhpism_c_diag_commutes _ _ _.

Definition colimit_coin_basic {i: C.(speI)}
  (ds : nat -> <[ C | i ]>)
  (EQSERIES : is_eqseries_coin ds) : <[ C | i ]> :=
  colimit_coin_basic_pre i (exist _ ds EQSERIES).

Theorem colimit_coin_basic_pre_is_ub_eq_upto_coin {i : C.(speI)} : forall
  (ds : nat -> <[ C | i ]>)
  (EQSERIES : is_eqseries_coin ds)
  (c : <[ C | i ]>)
  (n : nat)
  (EX : exists (n0 : nat), forall (m : nat) (LE : n0 <= m), eq_upto_coin n c (ds m)),
  eq_upto_coin n c (colimit_coin_basic_pre i (exist _ ds EQSERIES)).
Proof.
  i. depgen i. induction n; ss.
  i. des.
  epose proof (colimit_coin_basic_pre_c_diag_commute).
  unfold c_diag_commute in H. rewrite <- H. clear H.
  ss. unfold spemap.
  unfold Ctn_to_F. rewrite <- MAP_COMMUTE_R.
  rj2.
  match goal with
  | |- container_rel _ ?x _ =>
    remember x
  end.
  destruct c0. unfold sigTimply, node_to_ex. des_ifs. ss.
  pose (cdes (ds 1)). remember c1. fold c1 in Heq. destruct c2. assert (c1 = cdes (ds 1)) by ss.
  rename a0 into a'. rename chl0 into chl'.
  match type of Heq with
  | ?x eq_refl = _ =>
    replace x with
    (match c1 as c return (c = c1 -> Ctn C (fun i : speI C => {ds : nat -> <[ C | i ]> | is_eqseries_coin ds}) i) with
    | node a chl =>
    fun Heqc : node a chl = c1 =>
    node a'
    (fun (j : speI C) (H : degree a' j) =>
    exist (fun ds : nat -> <[ C | j ]> => is_eqseries_coin ds)
    (fun n : nat =>
    match cdes (ds (S n)) as c return (c = cdes (ds (S n)) -> <[ C | j ]>) with
    | node a0 chl0 =>
    fun Heqc0 : node a0 chl0 = cdes (ds (S n)) =>
    eq_rect_r
    (fun a1 : shape =>
    forall chl1 : forall j0 : speI C, degree a1 j0 -> <[ C | j0 ]>, node a1 chl1 = c1 -> degree a1 j -> <[ C | j ]>)
    (fun (chl1 : forall j0 : speI C, degree a0 j0 -> <[ C | j0 ]>) (_ : node a0 chl1 = c1) (X : degree a0 j) => chl0 j X)
    (eq_ind_r (fun c : Ctn C (coin C) i => a' = shaper c)
    (eq_ind_r (fun c : Ctn C (coin C) i => shaper c = shaper (cdes (ds (S n))))
    (shaper_eq1 ds (ds 1) (eqseries_coin_converges1 ds EQSERIES) n) Heqc2) Heqc0) chl' Heqc2 H
    end eq_refl)
    (eqseries_coin_conveyance i ds EQSERIES a' chl' Heqc2 (shaper_eq1 ds (ds 1) (eqseries_coin_converges1 ds EQSERIES)) j H))
    end) in Heq
  end.
  2 : {
    remember (fun a0 chl0 =>
      fun _ : node a0 chl0 = c1 =>
        node a'
        (fun (j : speI C) (H0 : degree a' j) =>
        exist (fun ds0 : nat -> <[ C | j ]> => is_eqseries_coin ds0)
        (fun n1 : nat =>
        match cdes (ds (S n1)) as c2 return (c2 = cdes (ds (S n1)) -> <[ C | j ]>) with
        | node a1 chl1 =>
        fun Heqc1 : node a1 chl1 = cdes (ds (S n1)) =>
        eq_rect_r
        (fun a2 : shape =>
        forall chl2 : forall j0 : speI C, degree a2 j0 -> <[ C | j0 ]>,
        node a2 chl2 = c1 -> degree a2 j -> <[ C | j ]>)
        (fun (chl2 : forall j0 : speI C, degree a1 j0 -> <[ C | j0 ]>)
        (_ : node a1 chl2 = c1) (X : degree a1 j) => chl1 j X)
        (eq_ind_r (fun c2 : Ctn C (coin C) i => a' = shaper c2)
        (eq_ind_r
        (fun c2 : Ctn C (coin C) i => shaper c2 = shaper (cdes (ds (S n1))))
        (shaper_eq1 ds (ds 1)
        (eqseries_coin_converges1 ds EQSERIES) n1) Heqc2)
        Heqc1) chl' Heqc2 H0
        end eq_refl)
        (eqseries_coin_conveyance i ds EQSERIES a' chl' Heqc2
        (shaper_eq1 ds (ds 1) (eqseries_coin_converges1 ds EQSERIES)) j
        H0))
    ) as f1.
    remember (fun a0 chl0 =>
      fun Heqc : node a0 chl0 = c1 =>
        node a0
        (fun (j : speI C) (H0 : degree a0 j) =>
        exist (fun ds0 : nat -> <[ C | j ]> => is_eqseries_coin ds0)
        (fun n1 : nat =>
        match cdes (ds (S n1)) as c2 return (c2 = cdes (ds (S n1)) -> <[ C | j ]>) with
        | node a1 chl1 =>
        fun Heqc1 : node a1 chl1 = cdes (ds (S n1)) =>
        eq_rect_r
        (fun a2 : shape =>
        forall chl2 : forall j0 : speI C, degree a2 j0 -> <[ C | j0 ]>,
        node a2 chl2 = c1 -> degree a2 j -> <[ C | j ]>)
        (fun (chl2 : forall j0 : speI C, degree a1 j0 -> <[ C | j0 ]>)
        (_ : node a1 chl2 = c1) (X : degree a1 j) => chl1 j X)
        (eq_ind_r (fun c2 : Ctn C (coin C) i => a0 = shaper c2)
        (eq_ind_r
        (fun c2 : Ctn C (coin C) i =>
        shaper c2 = shaper (cdes (ds (S n1))))
        (shaper_eq1 ds (ds 1)
        (eqseries_coin_converges1 ds EQSERIES) n1) Heqc)
        Heqc1) chl0 Heqc H0
        end eq_refl)
        (eqseries_coin_conveyance i ds EQSERIES a0 chl0 Heqc
        (shaper_eq1 ds (ds 1) (eqseries_coin_converges1 ds EQSERIES)) j
        H0))
    ) as f2.
    assert (f1 = f2).
    { extensionality a0. extensionality chl0. rewrite Heqf1. rewrite Heqf2.
      extensionality Heq'.
      assert (a' = a0). { rewrite <- Heqc2 in Heq'. depdes Heq'. ss. }
      subst. f_equal.
      extensionality j. extensionality d.
      assert (chl' = chl0). { rewrite <- Heqc2 in Heq'. depdes Heq'. ss. }
      subst.
      assert (Heqc2 = Heq') by apply UIP. rewrite H0. ss. }
    match goal with
    | |- ?x = ?y =>
      replace x with
      (match c1 as c2 return (c2 = c1 -> Ctn C (fun i0 : speI C => {ds0 : nat -> <[ C | i0 ]> | is_eqseries_coin ds0}) i) with
      | node a0 chl0 => f2 a0 chl0
      end)
    end.
    { rewrite Heqf2. ss. }
    match goal with
    | |- ?x = ?y =>
      replace y with
      (match c1 as c2 return (c2 = c1 -> Ctn C (fun i0 : speI C => {ds0 : nat -> <[ C | i0 ]> | is_eqseries_coin ds0}) i) with
      | node a0 chl0 => f1 a0 chl0
      end)
    end.
    { rewrite H0. ss. }
    { rewrite Heqf1. ss. }
  }
  assert (a' = x).
  { specialize (EX (S n0)). hexploit EX. { nia. } i.
    rj2 H0. rewrite <- Heqc0 in H0. inv H0. depdes H3.
    pose proof (eqseries_coin_converges1 _ EQSERIES n0). simpl in H0.
    rj2 H0. rewrite <- H4 in H0. unfold coin_unfold in H0. rewrite <- H in H0.
    unfold Ctn_to_F in H0. bj2 H0.
    rewrite <- Heqc2 in H0. simpl in H0. inv H0. ss.
  }
  subst.
  assert (a = x).
  { remember (
    (fun (j : speI C) (H : degree x j) =>
      exist (fun ds : nat -> <[ C | j ]> => is_eqseries_coin ds)
      (fun n : nat =>
      match cdes (ds (S n)) as c return (c = cdes (ds (S n)) -> <[ C | j ]>) with
      | node a0 chl0 =>
      fun Heqc0 : node a0 chl0 = cdes (ds (S n)) =>
      eq_rect_r
      (fun a1 : shape =>
      forall chl1 : forall j0 : speI C, degree a1 j0 -> <[ C | j0 ]>,
      node a1 chl1 = c1 -> degree a1 j -> <[ C | j ]>)
      (fun (chl1 : forall j0 : speI C, degree a0 j0 -> <[ C | j0 ]>)
      (_ : node a0 chl1 = c1) (X : degree a0 j) => chl0 j X)
      (eq_ind_r (fun c : Ctn C (coin C) i => x = shaper c)
      (eq_ind_r (fun c : Ctn C (coin C) i => shaper c = shaper (cdes (ds (S n))))
      (shaper_eq1 ds (ds 1) (eqseries_coin_converges1 ds EQSERIES) n) Heqc2)
      Heqc0) chl' Heqc2 H
      end eq_refl)
      (eqseries_coin_conveyance i ds EQSERIES x chl' Heqc2
      (shaper_eq1 ds (ds 1) (eqseries_coin_converges1 ds EQSERIES)) j H))
    ).
    clear Heqs. des_ifs.
  }
  subst. econs. i.
  remember (
    (fun (j : speI C) (H : degree x j) =>
    exist (fun ds : nat -> <[ C | j ]> => is_eqseries_coin ds)
    (fun n : nat => match cdes (ds (S n)) as c return (c = cdes (ds (S n)) -> <[ C | j ]>) with
    | node a0 chl0 =>
    fun Heqc0 : node a0 chl0 = cdes (ds (S n)) =>
    eq_rect_r
    (fun a1 : shape =>
    forall chl1 : forall j0 : speI C, degree a1 j0 -> <[ C | j0 ]>,
    node a1 chl1 = c1 -> degree a1 j -> <[ C | j ]>)
    (fun (chl1 : forall j0 : speI C, degree a0 j0 -> <[ C | j0 ]>)
    (_ : node a0 chl1 = c1) (X : degree a0 j) => chl0 j X)
    (eq_ind_r (fun c : Ctn C (coin C) i => x = shaper c)
    (eq_ind_r
    (fun c : Ctn C (coin C) i => shaper c = shaper (cdes (ds (S n))))
    (shaper_eq1 ds (ds 1) (eqseries_coin_converges1 ds EQSERIES) n) Heqc2) Heqc0) chl' Heqc2 H
    end eq_refl)
    (eqseries_coin_conveyance i ds EQSERIES x chl' Heqc2
    (shaper_eq1 ds (ds 1) (eqseries_coin_converges1 ds EQSERIES)) j H))
  ).
  assert (s = chl).
  { clear Heqs. des_ifs. depdes H1. ss. }
  clear Heq. subst.
  eapply IHn. exists (S n0).
  i. specialize (EX (S m)). hexploit EX. { nia. } i.
  rj2 H0. rewrite <- Heqc0 in H0. unfold coin_unfold, Ctn_to_F in H0. bj2 H0.
  inv H0. depdes H3.
  pose (cdes (ds (S m))). assert (c2 = cdes (ds (S m))) by ss.
  destruct c2. rewrite <- H0 in H4. ss. depdes H4.
  match goal with
  | |- eq_upto_coin _ _ ?RHS =>
    replace RHS with (chl i0 p)
  end.
  { apply H2. }
  clear H2. clear EX LE.
  match goal with
  | |- ?LHS = _ =>
    replace LHS with
    (match cdes (ds (S m)) as c2 return (c2 = cdes (ds (S m)) -> <[ C | i0 ]>) with
    | node a0 chl0 =>
    fun _ : node a0 chl0 = cdes (ds (S m)) =>
      chl i0 p
    end eq_refl)
  end.
  2 : { des_ifs. }
  eapply equal_f.
  remember (fun a0 chl0 => fun Heqc1 : node a0 chl0 = cdes (ds (S m)) =>
    eq_rect_r
    (fun a1 : shape =>
    forall chl1 : forall j0 : speI C, degree a1 j0 -> <[ C | j0 ]>,
    node a1 chl1 = cdes (ds 1) -> degree a1 i0 -> <[ C | i0 ]>)
    (fun (chl1 : forall j0 : speI C, degree a0 j0 -> <[ C | j0 ]>)
    (_ : node a0 chl1 = cdes (ds 1)) (X : degree a0 i0) => chl0 i0 X)
    (eq_ind_r (fun c2 : Ctn C (coin C) i => a = shaper c2)
    (eq_ind_r (fun c2 : Ctn C (coin C) i =>
    shaper c2 = shaper (cdes (ds (S m))))
    (shaper_eq1 ds (ds 1) (eqseries_coin_converges1 ds EQSERIES) m)
    Heqc2) Heqc1) chl' Heqc2 p) as f2.
  match goal with
  | |- _ = ?RHS =>
    replace RHS with
    (match cdes (ds (S m)) as c2 return (c2 = cdes (ds (S m)) -> <[ C | i0 ]>) with
    | node a0 chl0 => f2 a0 chl0
    end)
  end.
  2 : { rewrite Heqf2. ss. }
  remember (fun a0 chl0 => fun _ : node a0 chl0 = cdes (ds (S m)) => chl i0 p) as f1.
  match goal with
  | |- ?LHS = _ =>
    replace LHS with
    (match cdes (ds (S m)) as c2 return (c2 = cdes (ds (S m)) -> <[ C | i0 ]>) with
    | node a0 chl0 => f1 a0 chl0
    end)
  end.
  2 : { rewrite Heqf1. ss. }
  enough (f1 = f2). { rewrite H. ss. }
  rewrite Heqf1. rewrite Heqf2. extensionality a0. extensionality chl0. extensionality Heqc1.
  unfold eq_rect_r.
  rewrite <- Heqc1 in H0. depdes H0.
  match goal with
  | |- _ = eq_rect _ _ _ _ ?EQ _ _ _ =>
    remember EQ
  end.
  assert (e = eq_refl) by apply UIP. rewrite H. ss.
Qed.

Theorem colimit_coin_basic_is_ub_eq_upto_coin {i : C.(speI)} : forall
  (ds : nat -> <[ C | i ]>)
  (EQSERIES : is_eqseries_coin ds)
  (c : <[ C | i ]>)
  (n : nat)
  (EX : exists (n0 : nat), forall (m : nat) (LE : n0 <= m), eq_upto_coin n c (ds m)),
  eq_upto_coin n c (colimit_coin_basic ds EQSERIES).
Proof.
  i. unfold colimit_coin_basic.
  apply colimit_coin_basic_pre_is_ub_eq_upto_coin; ss.
Qed.

End Colimit_basic.
