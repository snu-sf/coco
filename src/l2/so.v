Require Import l1all.
From Coq Require Import RelationClasses Arith Lia Basics FunctionalExtensionality.
Require Import sflib.
(* Axioms *)
Require Import Classical.

(* so theorems *)
Definition eq_productive_at {C D} (p : Rel2 (level C) (level D))
    (n : level D) (f1 f2 : cFun C D) :=
  forall (c1 c2 : <[ C ]>)
  (EQ : forall (m : level C) (Rel : p m n), eq_upto m c1 c2),
  eq_upto n (f1 c1) (f2 c2).

Lemma eq_productive_equiv_simple {C1 C2 : CTT}
  (R : Rel2 (level C1) (level C2)) n
  (f : cFun C1 C2) :
  productive_at R n f <-> eq_productive_at R n f f.
Proof.
  ss.
Qed.

Lemma eq_productive_equiv_pre1 {C1 C2 : CTT}
  (R : Rel2 (level C1) (level C2)) n
  (f1 f2 : cFun C1 C2) :
  forall (PROD_AREQ : (productive_at R n f1 /\ (forall x, eq_upto n (f1 x) (f2 x)))),
  eq_productive_at R n f1 f2.
Proof.
  i. des. unfold eq_productive_at, productive_at in *. i. specialize (PROD_AREQ c1 c2 EQ).
  etransitivity. eapply PROD_AREQ. etransitivity. eapply PROD_AREQ0. reflexivity.
Qed.

Lemma eq_upto_eq_productive_at {C1 C2 : CTT}
  (R : Rel2 (level C1) (level C2)) n
  (f1 f2 : cFun C1 C2) :
  forall (EQ_PROD: eq_productive_at R n f1 f2),
  forall x, eq_upto n (f1 x) (f2 x).
Proof.
  i. eapply EQ_PROD. i. reflexivity.
Qed.

Lemma eq_productive_equiv_pre2 {C1 C2 : CTT}
  (R : Rel2 (level C1) (level C2)) n
  (f1 f2 : cFun C1 C2) :
  forall (EQ_PROD: eq_productive_at R n f1 f2),
  productive_at R n f1.
Proof.
  ii. etransitivity. eapply EQ_PROD. exact EQ.
  symmetry. eapply EQ_PROD. i. reflexivity.
Qed.

Lemma eq_productive_equiv {C1 C2 : CTT}
  (R : Rel2 (level C1) (level C2)) n
  (f1 f2 : cFun C1 C2) :
  eq_productive_at R n f1 f2 <->
  (productive_at R n f1 /\ (forall x, eq_upto n (f1 x) (f2 x))).
Proof.
  i. split; i.
  - split. eapply eq_productive_equiv_pre2. eauto.
    i. eapply eq_upto_eq_productive_at. eauto.
  - eapply eq_productive_equiv_pre1. ss.
Qed.

Lemma Rsat_eq_productive_at {C1 C2 : CTT}
  (R1 R2 : Rel2 (level C1) (level C2))
  (RSAT : R1 =Rsat> R2) :
  forall (f f' : cFun C1 C2) n
  (PROD : eq_productive_at R1 n f f'),
  eq_productive_at R2 n f f'.
Proof.
  i. apply eq_productive_equiv in PROD. apply eq_productive_equiv.
  des. split; ss. apply RSAT; ss.
Qed.

#[export] Program Instance eq_productive_at_Transitive {C1 C2 : CTT}
  R n :
  Transitive (@eq_productive_at C1 C2 R n).
Next Obligation.
  ii. etransitivity; eauto. apply H0. i; reflexivity.
Qed.

#[export] Program Instance eq_productive_at_Symmetric {C1 C2 : CTT}
  R n :
  Symmetric (@eq_productive_at C1 C2 R n).
Next Obligation.
  ii. symmetry. apply H. i. symmetry; auto.
Qed.

Definition so_productive {C1 C2 D1 D2}
  (p1 : Rel2 (level C1) (level D1)) (p2 : Rel2 (level C2) (level D2))
  (q : Rel2 (level D1) (level D2))
  (F : c2Fun C1 D1 C2 D2) :=
    forall (n : level D2) (f1 f2 : cFun C1 D1)
    (EQ : forall (m : level D1), q m n -> eq_productive_at p1 m f1 f2),
  eq_productive_at p2 n (F f1) (F f2).

Definition so_productive_inclusion {C1 C2 D1 D2}
  (p1 p1' : Rel2 (level C1) (level D1)) (p2 p2' : Rel2 (level C2) (level D2))
  (q q' : Rel2 (level D1) (level D2))
  (INC_p1 : p1' =R> p1) (INC_p2 : p2 =R> p2') (INC_q : q =R> q')
  (F : c2Fun C1 D1 C2 D2) (SOPROD : so_productive p1 p2 q F) :
  so_productive p1' p2' q' F.
Proof.
  ii. eapply SOPROD; i.
  - ii. eapply EQ; eauto.
  - eauto.
Qed.

Lemma so_productive_inclusion' {C1 C2 D1 D2}
  (p1 : Rel2 (level C1) (level D1)) (p2 p2' : Rel2 (level C2) (level D2))
  (q q' : Rel2 (level D1) (level D2))
  (F : c2Fun C1 D1 C2 D2) (SOPROD : so_productive p1 p2 q F)
  (INC_p2 : p2 /R\ (fun _ n => ~ n <l= level_bot) =R> p2') (INC_q : q =R> q') :
  so_productive p1 p2' q' F.
Proof.
  ii. destruct (classic (n <l= level_bot)).
  - eapply eq_upto_mon; eauto. eapply eq_upto_level_bot.
  - eapply SOPROD; ii.
    + eapply EQ; [eapply INC_q|]; eauto.
    + eapply EQ0. eapply INC_p2. split; eauto.
Qed.

Lemma so_productive_inclusion_at {C1 C2 D1 D2}
  (p1 p1' : Rel2 (level C1) (level D1)) (p2 p2' : Rel2 (level C2) (level D2))
  (q : Rel2 (level D1) (level D2))
  (F : c2Fun C1 D1 C2 D2) (SOPROD : so_productive p1 p2 q F)
  (INC_p1 : p1' =Rsat> p1) (INC_p2 : p2 =Rsat> p2') :
  so_productive p1' p2' q F.
Proof.
  intros n f1 f2 EQ. eapply Rsat_eq_productive_at; eauto.
  eapply SOPROD. i. eapply Rsat_eq_productive_at; eauto.
Qed.

Definition so_one_productive {C D}
  (p : Rel2 (level C) (level D)) (F: c2Fun C D C D) :=
  so_productive p p (uniformP_G (produce1)) F.

(* so combinators *)
Definition sfself {C D} : c2Fun C D C D :=
  fun f => f.

Theorem so_productive_self {C D} p :
  so_productive p p eq (@sfself C D).
Proof.
  ii. eapply EQ; eauto.
Qed.

Definition sfindep {C1 C2 D1 D2} (f : cFun C2 D2) : c2Fun C1 D1 C2 D2 :=
  fun _ => f.
Notation " λ- f " := (sfindep f)
  (at level 41, left associativity) : cocosym_scope.

Theorem so_productive_independent {C1 C2 D1 D2} R0 R1 Q f
  (PROD : productive R1 f) :
  so_productive R0 R1 Q (@sfindep C1 C2 D1 D2 f).
Proof.
  ii. eapply PROD. i. eapply EQ0. ss.
Qed.

Theorem so_productive_independent_false {C1 C2 D1 D2} p1 p2 f
    (PROD : productive p2 f) :
  so_productive p1 p2 (fun _ _ => False) (@sfindep C1 C2 D1 D2 f).
Proof.
  ii. eapply PROD. ss.
Qed.

Definition sfcompose {C1 C2 C3 C4 C5}
    (F2 : c2Fun C1 C2 C4 C5)
    (F1 : c2Fun C1 C2 C3 C4) :
    c2Fun C1 C2 C3 C5 :=
  fun f x => F2 f (F1 f x).
Notation " f ⊚2 g " := (sfcompose f g)
  (at level 38, left associativity) : cocosym_scope.

Theorem so_productive_composition {C1 C2 C3 C4 C5}
    p0 p1 p2 q1 q2
    (F1 : c2Fun C1 C2 C3 C4)
    (F2 : c2Fun C1 C2 C4 C5)
    (SPROD12 : so_productive p0 p1 q1 F1)
    (SPROD23 : so_productive p0 p2 q2 F2) :
  so_productive p0 (p1 <.> p2) (q1 <.> p2 \R/ q2) (sfcompose F2 F1).
Proof.
  unfold sfcompose, "<.>", "\R/". ii. eapply SPROD23; i.
  - eapply EQ. right. auto.
  - eapply SPROD12; i.
    + eapply EQ. left. eexists. split; eauto.
    + eapply EQ0. eexists. split; eauto.
Qed.

Definition sfmap {C1 C2 C3 C4}
    (ASPF : ASPFunctor unit)
    (F1 : c2Fun C1 C2 C3 C4) :
    c2Fun C1 C2 (cttNode unit (build_CTTOp ASPF) (fun _ => C3)) (cttNode unit (build_CTTOp ASPF) (fun _ => C4)) :=
  fun f => fmap ASPF (F1 f).

Theorem so_productive_fmap {C1 C2 C3 C4}
  (ASPF : ASPFunctor unit)
  p0 p1 q
  (F1 : c2Fun C1 C2 C3 C4)
  (SPROD1 : so_productive p0 p1 q F1) :
  so_productive p0 (productivity_fmap ASPF p1) (productivity_sfmap ASPF q) (sfmap ASPF F1).
Proof.
  unfold sfmap, fmap, productivity_fmap, productivity_sfmap in *.
  ii. destruct n; ss. apply REL_EQUIV. fold (@eq_upto C4). mcom.
  unshelve epose proof (EQ0 (Some (fun _ => level_bot)) _) as EQ0'; ss.
  { do 2 eexists. do 2 exists eq_refl. right. ss. }
  unfold sigTimply. apply REL_EQUIV in EQ0'. fold (@eq_upto C3) in EQ0'.
  ss. depdes EQ0'. rewrite <-x, <-x0. ss.
  econs. i. eapply SPROD1; i.
  - destruct i. eauto.
  - unshelve epose proof (EQ0 (Some (fun _ => m)) _) as EQ0; ss.
    { do 2 eexists. do 2 exists eq_refl. left. destruct i. ss. }
    eapply REL_EQUIV in EQ0. fold (@eq_upto C3) in EQ0.
    ss. depdes EQ0. rewrite <-x1 in x0. rewrite <-x2 in x.
    depdes x0. depdes x. eauto.
Qed.

Definition sfite {C1 C2 C3 C4 : CTT}
    (P : cFun C3 bool)
    (F1 F2 : c2Fun C1 C2 C3 C4) : c2Fun C1 C2 C3 C4 :=
  fun f x => if (P x) then F1 f x else F2 f x.

Theorem so_productive_sfite {C1 C2 C3 C4 : CTT} :
  forall p0 p p1 p2 q1 q2
  (P : cFun C3 bool)
  (F1 : c2Fun C1 C2 C3 C4)
  (F2 : c2Fun C1 C2 C3 C4)
  (SPROD : productive p P)
  (SPROD1 : so_productive p0 p1 q1 F1)
  (SPROD2 : so_productive p0 p2 q2 F2),
  so_productive p0 (fun m n => (exists n', p m (Some n')) \/ p1 m n \/ p2 m n) (fun m n => q1 m n \/ q2 m n) (sfite P F1 F2).
Proof.
  ii. unfold sfite. destruct (P c1) eqn: Pc1; destruct (P c2) eqn: Pc2.
  - eapply SPROD1; eauto.
  - unfold productive in SPROD. unshelve hexploit SPROD. { apply Some. intro a; destruct a. }
    i. specialize (H c1 c2). rewrite Pc1, Pc2 in H. ss.
    hexploit H. { i. apply EQ0. left. eexists; ss. apply H0. }
    i. ss.
  - unfold productive in SPROD. unshelve hexploit SPROD. { apply Some. intro a; destruct a. }
    i. specialize (H c1 c2). rewrite Pc1, Pc2 in H. ss.
    hexploit H. { i. apply EQ0. left. eexists; ss. apply H0. }
    i. ss.
  - eapply SPROD2; eauto.
Qed.

Definition sflmap {C1 C2 C3 C4: CTT}
    (F1 : c2Fun C1 C2 C3 C4) :
    c2Fun C1 C2 ([list] C3) ([list] C4) :=
  fun f => flmap (F1 f).

Theorem so_productive_flmap {C1 C2 C3 C4: CTT}
    p0 p1 q
    (F : c2Fun C1 C2 C3 C4)
    (SPROD : so_productive p0 p1 q F) :
  so_productive p0 (productivity_flmap p1) (productivity_sfmap (build_ASPFunctor _ Unlist_SPF dummy_hint) q) (sflmap F).
Proof.
  eapply (so_productive_fmap (build_ASPFunctor _ Unlist_SPF dummy_hint)); eauto.
Qed.

Definition sfemap (E : Type) {C1 C2 C3 C4: CTT}
    (F1 : c2Fun C1 C2 C3 C4) :
    c2Fun C1 C2 (E [->] C3) (E [->] C4) :=
  fun f => femap E (F1 f).

Theorem so_productive_femap (E : Type) {C1 C2 C3 C4: CTT}
    p0 p1 q
    (F : c2Fun C1 C2 C3 C4)
    (SPROD : so_productive p0 p1 q F) :
  so_productive p0 (productivity_femap E p1) (productivity_sfmap (build_ASPFunctor _ (Unexpn_SPF E) singleton_expnunit_hint) q) (sfemap E F).
Proof.
  unfold sfemap, femap, productivity_femap, productivity_sfmap in *.
  ii. rewrite_eq_upto. ss. des_ifs. i.
  apply SPROD.
  { i. apply EQ. eexists. exists eq_refl. apply H. }
  i. specialize (EQ0 (Some (fun _ => m))). apply EQ0. do 2 eexists. do 2 exists eq_refl. auto.
Qed.

Definition sfpair {C1 C2 C3 C4 C5}
    (F1 : c2Fun C1 C2 C3 C4)
    (F2 : c2Fun C1 C2 C3 C5) :
    c2Fun C1 C2 C3 (C4 [*] C5) :=
  fun f => fpair (F1 f) (F2 f).
Notation " f ⊗2 g " := (sfpair f g)
  (at level 38, left associativity) : cocosym_scope.

Theorem so_productive_fpair {C1 C2 C3 C4 C5}
    p0 p1 p2 q1 q2
    (F1 : c2Fun C1 C2 C3 C4)
    (F2 : c2Fun C1 C2 C3 C5)
    (SPROD1 : so_productive p0 p1 q1 F1)
    (SPROD2 : so_productive p0 p2 q2 F2) :
  so_productive p0 (p1 <,> p2) (q1 <,> q2) (sfpair F1 F2).
Proof.
  unfold sfpair, fpair, "<,>".
  ii. destruct n; ss.
  econs; [fold (@eq_upto C4) | fold (@eq_upto C5)]; ss.
  - eapply SPROD1; i; eauto.
  - eapply SPROD2; i; eauto.
Qed.

Definition sfproduct {C1 C2 C3 C4 C5 C6}
    (F1 : c2Fun C1 C2 C3 C4)
    (F2 : c2Fun C1 C2 C5 C6) :
    c2Fun C1 C2 (C3 [*] C5) (C4 [*] C6) :=
  fun f => fproduct (F1 f) (F2 f).
Notation " f ⊠2 g " := (sfproduct f g)
  (at level 38, left associativity) : cocosym_scope.

Theorem so_productive_fproduct {C1 C2 C3 C4 C5 C6} :
  forall R0 R1 R2 Q1 Q2
  (F1 : c2Fun C1 C2 C3 C4)
  (F2 : c2Fun C1 C2 C5 C6)
  (SPROD1 : so_productive R0 R1 Q1 F1)
  (SPROD2 : so_productive R0 R2 Q2 F2),
  so_productive R0 (R1 <x> R2) (Q1 <,> Q2) (sfproduct F1 F2).
Proof.
  unfold sfproduct, fproduct, "<,>", "<x>".
  ii. destruct n; ss.
  destruct c1 as [c11 c12]; destruct c2 as [c21 c22].
  fold (@cttType C3) in *. fold (@cttType C5) in *.
  econs; [fold (@eq_upto C4) | fold (@eq_upto C6)]; ss.
  - eapply SPROD1; i; eauto.
    unshelve epose proof (EQ0 _ _) as EQ'.
    + apply Some. i. destruct a. exact m. exact level_bot.
    + ss. do 2 eexists. do 2 exists eq_refl. left. split; ss.
    + eapply EQ'.
  - eapply SPROD2; i; eauto.
    unshelve epose proof (EQ0 _ _) as EQ'.
    + apply Some. i. destruct a. exact level_bot. exact m.
    + ss. do 2 eexists. do 2 exists eq_refl. right. split; ss.
    + eapply EQ'.
Qed.

Definition sfcopair {C1 C2 C3 C4 C5 : CTT}
    (F1 : c2Fun C1 C2 C3 C5)
    (F2 : c2Fun C1 C2 C4 C5) :
    c2Fun C1 C2 (C3 [+] C4) C5 :=
  fun f => fcopair (F1 f) (F2 f).
Notation " f ⊕2 g " := (sfcopair f g)
  (at level 38, left associativity) : cocosym_scope.

Theorem so_productive_fcopair {C1 C2 C3 C4 C5 : CTT} :
  forall p0 p1 p2 q1 q2
  (F1 : c2Fun C1 C2 C3 C5)
  (F2 : c2Fun C1 C2 C4 C5)
  (SPROD1 : so_productive p0 p1 q1 F1)
  (SPROD2 : so_productive p0 p2 q2 F2),
  so_productive p0 (p1 <|> p2) (q1 \R/ q2) (sfcopair F1 F2).
Proof.
  ii. unfold sfcopair, fcopair, copairing, ccopair, id, "\R/", productivity_fcopair in *.
  destruct (classic (n <l= level_bot)).
  - eapply eq_upto_mon; eauto. apply eq_upto_level_bot.
  - des_ifs; fold cttType in *.
    + eapply SPROD1; i; eauto.
      unshelve epose proof (EQ0 (Some (fun a:bool => if a return level (if a then C3 else C4) then m else level_bot)) _); ss.
      split. { apply not_lord_bot_is_effective; auto. ii; apply classic. } eexists. exists eq_refl. left. ss.
    + unshelve epose proof (EQ0 (Some (fun a:bool => if a return level (if a then C3 else C4) then level_bot else level_bot)) _); ss.
      split. { apply not_lord_bot_is_effective; auto. ii; apply classic. } eexists. exists eq_refl. right. right. ss.
    + unshelve epose proof (EQ0 (Some (fun a:bool => if a return level (if a then C3 else C4) then level_bot else level_bot)) _); ss.
      split. { apply not_lord_bot_is_effective; auto. ii; apply classic. } eexists. exists eq_refl. right. right. ss.
    + eapply SPROD2; i; eauto.
      unshelve epose proof (EQ0 (Some (fun a:bool => if a return level (if a then C3 else C4) then level_bot else m)) _); ss.
      split. { apply not_lord_bot_is_effective; auto. ii; apply classic. } eexists. exists eq_refl. right. left. ss.
Qed.

Definition sfcoproduct {C1 C2 C3 C4 C5 C6 : CTT}
    (F1 : c2Fun C1 C2 C3 C4)
    (F2 : c2Fun C1 C2 C5 C6) :
    c2Fun C1 C2 (C3 [+] C5) (C4 [+] C6) :=
  fun f => fcoproduct (F1 f) (F2 f).
Notation " f ⊞2 g " := (sfcoproduct f g)
  (at level 38, left associativity) : cocosym_scope.

Theorem so_productive_fcoproduct {C1 C2 C3 C4 C5 C6 : CTT} :
  forall p0 p1 p2 q1 q2
  (F1 : c2Fun C1 C2 C3 C4)
  (F2 : c2Fun C1 C2 C5 C6)
  (SPROD1 : so_productive p0 p1 q1 F1)
  (SPROD2 : so_productive p0 p2 q2 F2),
  so_productive p0 (p1 <+> p2) (q1 <,> q2) (sfcoproduct F1 F2).
Proof.
  ii. unfold sfcoproduct, fcoproduct, ccopair, copairing, id, "<+>" in *.
  destruct n; ss. des_ifs; fold cttType in *.
  - eapply SPROD1; i. { apply EQ. eexists. exists eq_refl. eauto. }
    unshelve epose proof (EQ0 (Some (fun a:bool => if a return level (if a then C3 else C5) then m else level_bot)) _); ss.
    do 2 eexists. do 2 exists eq_refl. left. ss.
  - unshelve epose proof (EQ0 (Some (fun a:bool => if a return level (if a then C3 else C5) then level_bot else level_bot)) _); ss.
    do 2 eexists. do 2 exists eq_refl. right. right. ss.
  - unshelve epose proof (EQ0 (Some (fun a:bool => if a return level (if a then C3 else C5) then level_bot else level_bot)) _); ss.
    do 2 eexists. do 2 exists eq_refl. right. right. ss.
  - eapply SPROD2; i. { apply EQ. eexists. exists eq_refl. eauto. }
    unshelve epose proof (EQ0 (Some (fun a:bool => if a return level (if a then C3 else C5) then level_bot else m)) _); ss.
    do 2 eexists. do 2 exists eq_refl. right. left. ss.
Qed.

Definition sfecurry {A : Type} {C1 C2 C3 C4 : CTT} (F : c2Fun C3 C4 (C1 [*] A) C2) : c2Fun C3 C4 C1 (A [->] C2) :=
  fun self => cecurry (F self).

Definition productivity_sfecurry {C1 C2 : CTT} {E : Type}
  (q : Rel2 (level C1) (level C2)) : Rel2 (level C1) (level (E [->] C2)) :=
  productivity_sfmap (build_ASPFunctor _ (Unexpn_SPF E) singleton_expnunit_hint) q.

Theorem so_productive_fecurry {A : Type} {C1 C2 C3 C4 : CTT} :
  forall p0 p q
  (F : c2Fun C3 C4 (C1 [*] A) C2)
  (SPROD : so_productive p0 p q F),
  so_productive p0 (productivity_ecurry p) (productivity_sfecurry q) (sfecurry F).
Proof.
  ii. unfold sfecurry, cecurry, productivity_ecurry, productivity_sfecurry, productivity_sfmap in *. fold @level in *.
  destruct n; ss. rewrite_eq_upto. ss. i. eapply SPROD; i.
  - apply EQ. eexists. exists eq_refl. auto.
  - destruct m; ss. rewrite_eq_upto. ss. split; try reflexivity.
    unshelve epose proof (EQ0 (l0 true) _); ss.
    eexists. exists eq_refl. eexists. ss.
    match goal with |- p (Some ?x) _ => replace x with l0; eauto end.
    extensionality b. des_ifs.
Qed.

Definition sfgecurry {A : Type} {C1 C2 C3 C4 : CTT} (F : c2Fun C3 C4 (A [*] (C1 [*] A)) C2) : c2Fun C3 C4 C1 (A [->] C2) :=
  fun self => cgecurry (F self).

Theorem so_productive_fgecurry {A : Type} {C1 C2 C3 C4 : CTT} :
  forall p0 p q
  (F : c2Fun C3 C4 (A [*] (C1 [*] A)) C2)
  (SPROD : so_productive p0 p q F),
  so_productive p0 (productivity_cgecurry p) (productivity_sfecurry q) (sfgecurry F).
Proof.
  ii. unfold sfgecurry, cgecurry, productivity_cgecurry, productivity_sfecurry, productivity_sfmap in *. fold @level in *.
  destruct n; ss. rewrite_eq_upto. ss. i. eapply SPROD; i.
  - apply EQ. eexists. exists eq_refl. auto.
  - destruct m; ss. rewrite_eq_upto. ss. split; try reflexivity.
    destruct (l0 false) eqn:l0fEQ; ss. rewrite_eq_upto. ss. split; try reflexivity.
    unshelve epose proof (EQ0 (l1 true) _); ss.
    eexists. exists eq_refl. do 2 eexists. ss.
    match goal with |- p (Some ?x) _ => replace x with l0; eauto end.
    extensionality b. des_ifs. rewrite l0fEQ. f_equal.
    extensionality b. des_ifs.
Qed.

Definition sfnswap {A : Type} {C1 C2 C3 : CTT} {C4 : A -> CTT}
  (F : forall a : A, c2Fun C1 C2 C3 (C4 a)) : c2Fun C1 C2 C3 (A [|->>] C4) :=
  fun self => cnswap (fun a => F a self).

Definition productivity_sfnswap {A : Type} {C1 : CTT} {C2 : A -> CTT}
  (q : forall a, Rel2 (level C1) (level (C2 a))) :
    Rel2 (level C1) (level (A [|->>] C2)) :=
  fun m n => exists n' (EQn : n = Some n') a, q a m (n' a).

Theorem so_productive_fnswap {A : Type} {C1 C2 C3 : CTT} {C4 : A -> CTT} :
  forall p0 p q
  (F : forall a : A, c2Fun C1 C2 C3 (C4 a))
  (SPROD : forall a, so_productive p0 (p a) (q a) (F a)),
  so_productive p0 (productivity_cnswap p) (productivity_sfnswap q) (sfnswap F).
Proof.
  ii. unfold sfnswap, cnswap, productivity_cnswap, productivity_sfnswap in *. fold level in *.
  destruct n; ss. rewrite_eq_upto; ss. i.
  destruct (classic (l a <l= level_bot)). { eapply eq_upto_mon; eauto. apply eq_upto_level_bot. }
  eapply SPROD; i.
  - apply EQ. eexists. exists eq_refl. eauto.
  - eapply EQ0. eexists. exists eq_refl. eauto.
Qed.

Definition sfnif {C1 C2 C3 C4 : CTT} {A : Type}
  (Cond : A -> bool)
  (f1 f2 : c2Fun C1 C2 C3 C4) : c2Fun C1 C2 (A [*] C3) C4 :=
  fun self => cnif Cond (f1 self) (f2 self).

Lemma so_productive_fnif {C1 C2 C3 C4 : CTT} {A : Type} (Cond : A -> bool)
  (F1 F2 : c2Fun C1 C2 C3 C4)
  p0 p1 p2 q1 q2
  (PROD1 : so_productive p0 p1 q1 F1)
  (PROD2 : so_productive p0 p2 q2 F2) :
  so_productive p0 (productivity_cnif p1 p2) (q1 \R/ q2) (sfnif Cond F1 F2).
Proof.
  unfold sfnif, cnif, productivity_cnif. fold level. ii.
  destruct c1 as [a1 c1]; destruct c2 as [a2 c2]. fold cttType in *. ss.
  des_ifs.
  - eapply PROD1; i.
    + eapply EQ. left. auto.
    + unshelve hexploit EQ0.
      * apply Some. i. destruct a. exact (level_each 0). exact m.
      * do 2 eexists. do 2 exists eq_refl. left. auto.
      * i. rewrite_eq_upto in H. ss. des; auto.
  - unshelve hexploit EQ0.
    + apply Some. i. destruct a. exact (level_each 0). exact level_bot.
    + do 2 eexists. do 2 exists eq_refl. do 2 right. reflexivity.
    + i. rewrite_eq_upto in H. ss. des.
      enough (EQa : a1 = a2). {subst. clarify. }
      eapply full_eq_upto. i. destruct l; ss.
  - unshelve hexploit EQ0.
    + apply Some. i. destruct a. exact (level_each 0). exact level_bot.
    + do 2 eexists. do 2 exists eq_refl. do 2 right. reflexivity.
    + i. rewrite_eq_upto in H. ss. des.
      enough (EQa : a1 = a2). {subst. clarify. }
      eapply full_eq_upto. i. destruct l; ss.
  - eapply PROD2; i.
    + eapply EQ. right. auto.
    + unshelve hexploit EQ0.
      * apply Some. i. destruct a. exact (level_each 0). exact m.
      * do 2 eexists. do 2 exists eq_refl. right. left. auto.
      * i. rewrite_eq_upto in H. ss. des; auto.
Qed.