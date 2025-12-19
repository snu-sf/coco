Require Import l0all ctt productivity.
From Coq Require Import Arith Lia Basics.
Require Import sflib.
(* Axioms *)
From Coq Require Import Classical FunctionalExtensionality ClassicalUniqueChoice.

(* fold and unfold *)
Theorem productive_ctt_fold {spe i} :
  productive (uniformP (produce 1)) (@ctt_fold spe i).
Proof.
  eapply uniformP_GH; try eapply produce_monotone.
  eapply productive_inclusion.
  2: eapply uniformP_G'G_R; try eapply produce_monotone.
  ii. ss. destruct n; ss.
  unshelve epose proof (EQ (Some (fun _ => n)) _) as EQ'; ss. {
    unfold uniformP_G', produce. unfold lord. ss.
    splits; i; des_ifs; try nia.
    - specialize (H 1). ss.
    - eapply (H (S n) n). ss. f_equal. nia. }
  rewrite_eq_upto. ss. apply REL_EQUIV.
  rewrite <- rewrite_ctt_fold.
  do 2 rewrite coin_unfold_fold.
  rewrite <-REL_EQUIV.
  eapply EQ'.
Qed.

Theorem productive_ctt_unfold {spe i} :
  productive (uniformP (consume 1)) (@ctt_unfold spe i).
Proof.
  eapply uniformP_GH; try eapply consume_monotone.
  eapply productive_inclusion.
  2: eapply uniformP_G'G_R; try eapply consume_monotone.
  ii. ss. destruct n; ss.
  rewrite_eq_upto. ss.
  unshelve eapply (@rel_union spe.(speI)).
  - exact (fun X j => @eq_upto_coin spe j (n X)).
  - econs. exact i.
  - i. rewrite_eq_upto. ss.
  - i. ss. unshelve epose proof (EQ (S (n n0)) _) as EQ'; [| rewrite <- rewrite_ctt_unfold; ss].
    unfold uniformP_G', consume. unfold lord in *. ss. splits; i; ss.
    + specialize (H n0). nia.
    + specialize (H 0). clarify.
    + eapply (H (n n0) (S (n n0))). f_equal. nia.
Qed.

Theorem productive_ctt_foldU {speu} :
  productive (uniformP (produce 1)) (@ctt_foldU speu).
Proof.
  eapply (@productive_ctt_fold speu tt).
Qed.
Theorem productive_ctt_unfoldU {speu} :
  productive (uniformP (consume 1)) (@ctt_unfoldU speu).
Proof.
  eapply (@productive_ctt_unfold speu tt).
Qed.

(* fo combinators *)
Definition fcompose {C1 C2 C3}
  (f2 : cFun C2 C3) (f1 : cFun C1 C2) :
    cFun C1 C3 :=
  fun x => f2 (f1 x).
(* \circledcirc *)
Notation "f ⊚ g" := (fcompose f g) (at level 40, left associativity) : cocosym_scope.

Definition productivity_composition {C1 C2 C3}
    (p1 : Rel2 (level C1) (level C2))
    (p2 : Rel2 (level C2) (level C3)) :
    Rel2 (level C1) (level C3) :=
  fun l1 l3 => exists l2, p1 l1 l2 /\ p2 l2 l3.
Notation "p1 <.> p2" := (productivity_composition p1 p2) (at level 52, right associativity) : coco_scope.

Theorem productive_at_composition {C1 C2 C3}
  n (f1 : cFun C1 C2) (f2 : cFun C2 C3)
  p1 p2
  (PROD12 : forall m, (p2 m n) -> productive_at p1 m f1)
  (PROD23 : productive_at p2 n f2) :
  productive_at (p1 <.> p2) n (f2 ⊚ f1).
Proof.
  unfold fcompose, "<.>". ii.
  eapply PROD23. i. eapply PROD12; ss. i.
  eapply EQ. eexists. split; eauto.
Qed.

Theorem productive_composition {C1 C2 C3}
  (f1 : cFun C1 C2) (f2 : cFun C2 C3)
  p1 p2
  (PROD12 : productive p1 f1)
  (PROD23 : productive p2 f2) :
  productive (p1 <.> p2) (f2 ⊚ f1).
Proof.
  intro n. eapply productive_at_composition; i; eauto.
Qed.

Definition fmap {C1 C2} (ASPF : ASPFunctor unit)
  (f : cFun C1 C2) :
  cFun (cttNode unit (build_CTTOp ASPF) (fun _ => C1)) (cttNode unit (build_CTTOp ASPF) (fun _ => C2)) :=
  ASPF.(aSPF).(Fn).(Fnt).(map) (fun _ => f).

Definition productivity_fmap {C1 C2} (ASPF : ASPFunctor unit)
    (p : Rel2 (level C1) (level C2)) :
    Rel2 (level (cttNode unit (build_CTTOp ASPF) (fun _ => C1))) (level (cttNode unit (build_CTTOp ASPF) (fun _ => C2))) :=
  fun m n => exists m' n' (EQm : m = Some m') (EQn : n = Some n'), p (m' tt) (n' tt) \/ m' tt = level_bot.

Theorem productive_at_fmap {C1 C2} (ASPF : ASPFunctor unit)
  (f : cFun C1 C2) (p : Rel2 (level C1) (level C2)) n
  (PROD : productive_at p (n tt) f) :
  productive_at (productivity_fmap ASPF p) (Some n) (fmap ASPF f).
Proof.
  unfold fmap, productivity_fmap. ii.
  unshelve epose proof (EQ (Some (fun _ => level_bot)) _) as EQ'.
  { do 2 eexists. do 2 exists eq_refl. right; ss. }
  rewrite_eq_upto. apply REL_EQUIV.
  rewrite_eq_upto in EQ'. eapply REL_EQUIV in EQ'.
  mcom. ss. unfold sigTimply. depdes EQ'. rewrite <-x, <-x0. ss.
  econs. i. destruct i. eapply PROD. i.
  unshelve epose proof (EQ (Some (fun _ => m)) _) as EQ'.
  { do 2 eexists. do 2 exists eq_refl. left. auto. }
  rewrite_eq_upto in EQ'. apply REL_EQUIV in EQ'. ss.
  depdes EQ'. rewrite <-x0 in x2. rewrite <-x1 in x. depdes x2. depdes x.
  eapply H1.
Qed.

Theorem productive_fmap {C1 C2} (ASPF : ASPFunctor unit)
  (f : cFun C1 C2) (p : Rel2 (level C1) (level C2))
  (PROD : productive p f) :
  productive (productivity_fmap ASPF p) (fmap ASPF f).
Proof.
  intro n. destruct n; try econs.
  eapply productive_at_fmap. ss.
Qed.

(* \nearrow *)
Notation " SA ↗ f " := (fmap SA dummy_hint f)
  (at level 37, left associativity) : cocosym_scope.

Definition productivity_sfmap {C1 C2} (ASPF : ASPFunctor unit)
    (p : Rel2 (level C1) (level C2)) :
    Rel2 (level C1) (level (cttNode unit (build_CTTOp ASPF) (fun _ => C2))) :=
  fun m n => exists n' (EQn : n = Some n'), p m (n' tt).

Lemma level_one_point {A Ch}
  (a : A) (n : level (Ch a)) :
  exists m : (forall a, level (Ch a)),
  m a = n /\ forall b (NEQ : b <> a), m b = level_bot.
Proof.
  hexploit (dependent_unique_choice A
    (fun a => level (Ch a))
    (fun a' n' => (exists (EQ : a = a'), n' = eq_rect a (fun a => level (Ch a)) n a' EQ)
      \/ (a' <> a /\ n' = level_bot))
  ).
  - i. destruct (classic (x = a)).
    + subst. exists n. unfold unique. split.
      * left. exists eq_refl. ss.
      * i. des; ss. replace EQ with (@eq_refl _ a) in H by apply UIP. ss.
    + exists level_bot. unfold unique. split; auto.
      i. des; subst; ss.
  - i. des. exists f. split.
    + specialize (H a). des; ss.
      replace EQ with (@eq_refl _ a) in H by apply UIP. ss.
    + i. specialize (H b). des; subst; ss.
Qed.

Definition fmap' {A C1 C2} (ASPF : ASPFunctor A)
  (f : forall (a : A), cFun (C1 a) (C2 a)) :
  cFun (cttNode A (build_CTTOp ASPF) C1) (cttNode A (build_CTTOp ASPF) C2) :=
  ASPF.(aSPF).(Fn).(Fnt).(map) f.

Lemma productive_at_fmap' {A C1 C2} (ASPF : ASPFunctor A)
  (f : forall (a : A), cFun (C1 a) (C2 a)) n
  (PROD : forall a, productive_at (uniformP produce0) (n a) (f a)) :
  productive_at (uniformP produce0)
    (Some n : level (cttNode A (build_CTTOp ASPF) C2))
    (fmap' ASPF f).
Proof.
  eapply uniformP_G'H_at. eapply produce0_monotone.
  assert (PROD' : forall a, productive_at (uniformP_G' produce0) (n a) (f a)). {
    i. eapply uniformP_HG'_at. eapply produce0_monotone. ss. }
  clear PROD. rename PROD' into PROD.
  unfold fmap'. ii.
  destruct (classic ((Some n : level (cttNode A (build_CTTOp ASPF) C2)) <l= level_bot)) as [|LNL]. {
    eapply eq_upto_mon; eauto. ss. }
  unshelve epose proof (EQ (Some (fun _ => level_bot)) _) as EQ'.
  { unfold uniformP_G'. splits; ss; i.
    - apply lord_monotone. i. apply level_bot_min.
    - specialize (H 0). clarify.
    - hexploit (H (S max) (S max)); ss. i. nia. }
  rewrite_eq_upto. apply REL_EQUIV.
  rewrite_eq_upto in EQ'. eapply REL_EQUIV in EQ'.
  mcom.
  match type of EQ' with
  | rel _ ?x ?y =>
    destruct x eqn:EQx; destruct y eqn:EQy
  end.
  ss. depdes EQ'. unfold sigTimply. ss. econs.
  i. eapply PROD. intros m H_G'. clear H.
  destruct (level_one_point i m) as [level_one [HH level_one_EQ] ]. subst.
  unshelve epose proof (EQ (Some level_one) _) as EQ'.
  { unfold uniformP_G' in *. des. splits; i; ss.
    - assert (forall a, n a <l= level_each l) as H'. {
        unfold lord in H. ss. des_ifs. }
      specialize (H_G' l (H' i)). ss.
      rewrite_lord. des_ifs; i; destruct (classic (i = a)); subst; auto.
        + rewrite level_one_EQ; auto. apply level_bot_min.
        + rewrite level_one_EQ; auto. apply level_bot_min.
    - specialize (H 0); clarify.
    - specialize (H (S max) (S max) eq_refl). nia.
  }
  rewrite_eq_upto in EQ'. apply REL_EQUIV in EQ'.
  match type of EQ' with
  | rel _ ?x ?y =>
    match type of EQx with
    | ?x' = _ => replace x with x' in EQ' by reflexivity
    end;
    match type of EQy with
    | ?y' = _ => replace y with y' in EQ' by reflexivity
    end
  end.
  rewrite EQx in EQ'. rewrite EQy in EQ'. ss. depdes EQ'. eauto.
Qed.

(* used to prove productivity of conv *)
Lemma productive_fmap' {A C1 C2} (ASPF : ASPFunctor A)
  (f : forall (a : A), cFun (C1 a) (C2 a))
  (PROD : forall a, productive (uniformP produce0) (f a)) :
  productive (uniformP produce0) (fmap' ASPF f).
Proof.
  intro n. destruct n; try econs. eapply productive_at_fmap'; i; eauto.
  eapply (PROD a (l a)).
Qed.

(* constant *)
Definition cconst {C1 C2 : CTT}
  (c : <[ C2 ]>) : cFun C1 C2 :=
  fun _ => c.

Notation "Ⓒ c" := (cconst c)
  (at level 0) : cocosym_scope.

Lemma productive_at_cconst {C1 C2 : CTT}
(c : <[ C2 ]>) n :
productive_at (fun n m => False) n (@cconst C1 C2 c).
Proof.
  ii. unfold cconst. reflexivity.
Qed.

Lemma productive_cconst {C1 C2 : CTT}
  (c : <[ C2 ]>) :
  productive (fun n m => False) (@cconst C1 C2 c).
Proof.
  ii. unfold cconst. reflexivity.
Qed.

(* cany (casting) *)
Definition cany (C1 C2 : CTT)
  (f : cFun C1 C2) : cFun C1 C2 :=
  f.

Lemma productive_at_cany {C1 C2 : CTT}
  (f : cFun C1 C2) n :
  productive_at (fun n m => is_effective m) n (cany C1 C2 f).
Proof.
  ii. destruct (classic (n <l= level_bot)).
  { eapply eq_upto_mon; eauto. apply eq_upto_level_bot. }
  enough (c1 = c2). {
    subst. reflexivity. }
  eapply full_eq_upto. i. apply EQ.
  apply (not_lord_bot_is_effective classic); auto.
Qed.

Lemma productive_cany {C1 C2 : CTT}
  (f : cFun C1 C2) :
  productive (fun n m => is_effective m) (cany C1 C2 f).
Proof.
  ii. apply productive_at_cany; auto.
Qed.

Definition cany2 (C1 C2 C3 : CTT)
  (f : cFun (C1 [*] C2) C3) : cFun (C1 [*] C2) C3 :=
  f.

Lemma productive_at_cany2 {C1 C2 C3 : CTT}
  (f : cFun (C1 [*] C2) C3) n :
  productive_at (fun n m => is_effective m) n (cany2 C1 C2 C3 f).
Proof.
  ii. destruct (classic (n <l= level_bot)).
  { eapply eq_upto_mon; eauto. apply eq_upto_level_bot. }
  enough (c1 = c2). {
    subst. reflexivity. }
  eapply full_eq_upto. i. apply EQ.
  apply (not_lord_bot_is_effective classic); auto.
Qed.

Lemma productive_cany2 {C1 C2 C3 : CTT}
  (f : cFun (C1 [*] C2) C3) :
  productive (fun n m => is_effective m) (cany2 C1 C2 C3 f).
Proof.
  ii. apply productive_at_cany2; auto.
Qed.

Definition cflat {C1 C2 : CTT} (* only for convenience: you can use cany instead *)
  (f : cFun C1 C2) : cFun <[ C1 ]> <[ C2 ]> :=
  cany <[ C1 ]> <[ C2 ]> f.
Notation "↯ f" := (cflat f) (at level 0) : cocosym_scope.
Definition cflat2 {C1 C2 C3 : CTT} (* only for convenience: you can use cany instead *)
  (f : cFun (C1 [*] C2) C3) : cFun <[ C1 [*] C2 ]> <[ C3 ]> :=
  cany2 <[ C1 ]> <[ C2 ]> <[ C3 ]> f.
Notation "↯2 f" := (cflat2 f) (at level 0) : cocosym_scope.

Definition cid {C : CTT} : cFun C C := id.
(* \blacktriangle *)
Notation "▲" := (cid)
  (at level 0) : cocosym_scope.

Definition productivity_cid {C} :
    Rel2 (level C) (level C) :=
  eq.

Lemma productive_at_cid {C} n :
  productive_at productivity_cid n (@cid C).
Proof.
  ii. eapply EQ. reflexivity.
Qed.
Lemma productive_cid {C} :
  productive productivity_cid (@cid C).
Proof.
  ii. eapply EQ. reflexivity.
Qed.

Lemma cid_prod_at {C1 : CTT} n : productive_at (uniformP produce0) n (@cid C1).
Proof.
  eapply uniformP_G'H_at. eapply produce0_monotone.
  ii. unfold cid. destruct (classic (n <l= level_bot)). {
    eapply eq_upto_mon; eauto. apply eq_upto_level_bot. }
  apply EQ. unfold uniformP_G'. splits; ss; i.
  - specialize (H0 0). clarify.
  - hexploit (H0 (S max) (S max)); ss. i. nia.
Qed.

Lemma cid_prod {C1 : CTT} : productive (uniformP produce0) (@cid C1).
Proof.
  intro n. eapply cid_prod_at; eauto.
Qed.

Theorem productive_applyn {C : CTT}
  R n
  (f : cFun C C)
  (PROD : productive R f) :
  productive (nat_rect _ (fun m n => m = n) (fun _ IHn => IHn <.> R) n) (applyn f n).
Proof.
  induction n; ss.
  - ii. eauto.
  - apply productive_composition; eauto.
Qed.

Definition cif {C1 C2 : CTT}
  (Cond : bool)
  (f1 f2 : cFun C1 C2) : cFun C1 C2 :=
  if Cond then f1 else f2.

Lemma productive_at_cif {C1 C2 : CTT} (Cond : bool)
  n
  (f1 f2 : cFun C1 C2)
  p1 p2
  (PROD1 : productive_at p1 n f1)
  (PROD2 : productive_at p2 n f2) :
  productive_at (rel_cond Cond p1 p2) n (cif Cond f1 f2).
Proof.
  ii. unfold cif. des_ifs; eauto.
Qed.

Lemma productive_cif {C1 C2 : CTT} (Cond : bool)
  (f1 f2 : cFun C1 C2)
  p1 p2
  (PROD1 : productive p1 f1)
  (PROD2 : productive p2 f2) :
  productive (rel_cond Cond p1 p2) (cif Cond f1 f2).
Proof.
  intro n. eapply productive_at_cif; eauto.
Qed.

(* nondegenerated version of cif *)
Definition cnif {C1 C2 : CTT} {A : Type}
  (Cond : A -> bool)
  (f1 f2 : cFun C1 C2) : cFun (A [*] C1) C2 :=
  fun ax => if (Cond (fst ax)) then f1 (snd ax) else f2 (snd ax).

Definition productivity_cnif {C1 C2 : CTT} {A : Type}
  (p1 p2 : Rel2 (level C1) (level C2)) :
    Rel2 (level (A [*] C1)) (level C2) :=
  fun n1 n2 => exists n1' na' (EQn1 : n1 = Some n1') (EQna : n1' true = Some na'),
    p1 (n1' false) n2 \/ p2 (n1' false) n2 \/ n1' false = level_bot.

Lemma productive_at_cnif {C1 C2 : CTT} {A : Type} (Cond : A -> bool)
  n
  (f1 f2 : cFun C1 C2)
  p1 p2
  (PROD1 : productive_at p1 n f1)
  (PROD2 : productive_at p2 n f2) :
  productive_at (productivity_cnif p1 p2) n (cnif Cond f1 f2).
Proof.
  ii. unfold cnif, productivity_cnif in *. destruct c1,c2.
  fold cttType in *. fold @level in *. ss.
  unshelve epose proof (fun m => EQ (Some (fun b:bool => if b return (level (if b then [[A]] else C1)) then level_each 0 else m))) as EQ'.
  des_ifs; eauto.
  - eapply PROD1. i. hexploit (EQ' m).
    + do 3 eexists; ss. eexists; ss. left. auto.
    + i. rewrite_eq_upto in H0. ss. des. auto.
  - hexploit (EQ' level_bot).
    + do 3 eexists; ss. eexists; ss. right. right. reflexivity.
    + i. rewrite_eq_upto in H. ss. des. rewrite_eq_upto in H. ss. subst. clarify.
  - hexploit (EQ' level_bot).
    + do 3 eexists; ss. eexists; ss. right. right. reflexivity.
    + i. rewrite_eq_upto in H. ss. des. rewrite_eq_upto in H. ss. subst. clarify.
  - eapply PROD2. i. hexploit (EQ' m).
    + do 3 eexists. reflexivity. ss. eexists. reflexivity. right. left. auto.
    + i. rewrite_eq_upto in H0. ss. des. auto.
Qed.

Lemma productive_cnif {C1 C2 : CTT} {A : Type} (Cond : A -> bool)
  (f1 f2 : cFun C1 C2)
  p1 p2
  (PROD1 : productive p1 f1)
  (PROD2 : productive p2 f2) :
  productive (productivity_cnif p1 p2) (cnif Cond f1 f2).
Proof.
  intros n. eapply productive_at_cnif; eauto.
Qed.

Definition cnif' {C1 C2 C : CTT}
  (Cond : cFun C bool)
  (f1 f2 : cFun C1 C2) : cFun (C [*] C1) C2 :=
  fun ax => if (Cond (fst ax)) then f1 (snd ax) else f2 (snd ax).

Definition productivity_cnif' {C1 C2 C : CTT}
  (p1 p2 : Rel2 (level C1) (level C2))
  (p : Rel2 (level C) (level bool)) :
    Rel2 (level (C [*] C1)) (level C2) :=
  fun n1 n2 => exists n1' na' (EQn1 : n1 = Some n1'),
    p (n1' true) (Some na') \/ p1 (n1' false) n2 \/ p2 (n1' false) n2 \/ n1' false = level_bot.

Lemma productive_at_cnif' {C1 C2 C : CTT} (Cond : cFun C bool)
  n
  (f1 f2 : cFun C1 C2)
  p1 p2 p
  (PROD : productive p Cond)
  (PROD1 : productive_at p1 n f1)
  (PROD2 : productive_at p2 n f2) :
  productive_at (productivity_cnif' p1 p2 p) n (cnif' Cond f1 f2).
Proof.
  ii. unfold cnif', productivity_cnif' in *. destruct c1,c2.
  fold cttType in *. fold @level in *. ss.
  unshelve epose proof (fun m => EQ (Some (fun b:bool => if b return (level (if b then C else C1)) then level_each 0 else m))) as EQ'.
  des_ifs; eauto.
  - eapply PROD1. i. hexploit (EQ' m).
    + do 3 eexists; ss. right. left. auto. Unshelve. intro a; destruct a.
    + i. rewrite_eq_upto in H0. ss. des. auto.
  - unfold productive, productive_at in PROD.
    unshelve hexploit PROD. { apply Some. intro a; destruct a. } { exact c. } { exact c1. }
    { intro mc. i. unshelve epose proof (EQ (Some (fun b:bool => if b return (level (if b then C else C1)) then mc else level_bot))) as EQ''.
      hexploit EQ''. { do 3 eexists; ss. left. apply H. }
      i. unfold eq_upto in H0. destruct H0. ss. }
    i. rewrite Heq, Heq0 in H. ss.
  - unfold productive, productive_at in PROD.
    unshelve hexploit PROD. { apply Some. intro a; destruct a. } { exact c. } { exact c1. }
    { intro mc. i. unshelve epose proof (EQ (Some (fun b:bool => if b return (level (if b then C else C1)) then mc else level_bot))) as EQ''.
      hexploit EQ''. { do 3 eexists; ss. left. apply H. }
      i. unfold eq_upto in H0. destruct H0. ss. }
    i. rewrite Heq, Heq0 in H. ss.
  - eapply PROD2. i. hexploit (EQ' m).
    + do 3 eexists. reflexivity. ss. right. right. left. auto. Unshelve. intro a; destruct a.
    + i. rewrite_eq_upto in H0. ss. des. auto.
Qed.

Lemma productive_cnif' {C1 C2 C : CTT} (Cond : cFun C bool)
  (f1 f2 : cFun C1 C2)
  p1 p2 p
  (PROD : productive p Cond)
  (PROD1 : productive p1 f1)
  (PROD2 : productive p2 f2) :
  productive (productivity_cnif' p1 p2 p) (cnif' Cond f1 f2).
Proof.
  intros n. eapply productive_at_cnif'; eauto.
Qed.

(* cnite will be using sacc *)
Definition cnite {A} {C : A -> CTT}
  (P : A -> bool)
  (f1 f2 : cFun (A [|->>] C) (A [|->>] C)) : cFun (A [|->>] C) (A [|->>] C) :=
  fun f a => if (P a) then f1 f a else f2 f a.

(* To be moved to the combinator file. *)
Definition cmatch {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A) (k : forall a, L a + R a)
  (F1 : cFun (A [|->>] C) ({ a' : A' & L a' } [|->>] (fun a' => C (pi (projT1 a')))))
  (F2 : cFun (A [|->>] C) ({ a' : A' & R a' } [|->>] (fun a' => C (pi (projT1 a'))))) :
  cFun (A [|->>] C) (A' [|->>] (fun a' => C (pi a'))) :=
  fun self a' => match (k a') with
    | inl l => F1 self (existT _ a' l)
    | inr r => F2 self (existT _ a' r)
  end.

Definition level_lefter_rel {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A) (k : forall a, L a + R a)
  (n : level (A' [|->>] (fun a' => C (pi a'))))
  (n' : level ({ a' : A' & L a' } [|->>] (fun a' => C (pi (projT1 a'))))) : Prop :=
  n = None /\ n' = None \/
  exists f f', n = Some f /\ n' = Some f' /\
    forall a' l, k a' = inl l /\ f' (existT _ a' l) = f a' \/ ~k a' = inl l /\ f' (existT _ a' l) = level_bot.
Definition level_righter_rel {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A) (k : forall a, L a + R a)
  (n : level (A' [|->>] (fun a' => C (pi a'))))
  (n' : level ({ a' : A' & R a' } [|->>] (fun a' => C (pi (projT1 a'))))) : Prop :=
  n = None /\ n' = None \/
  exists f f', n = Some f /\ n' = Some f' /\
    forall a' r, k a' = inr r /\ f' (existT _ a' r) = f a' \/ ~k a' = inr r /\ f' (existT _ a' r) = level_bot.
Lemma level_lefter_rel_ex {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A) (k : forall a, L a + R a)
  (n : level (A' [|->>] (fun a' => C (pi a')))) :
  exists n', level_lefter_rel pi k n n'.
Proof.
  destruct n.
  2 : exists None; unfold level_lefter_rel; eauto.
  epose proof (dependent_unique_choice {a' : A' & L a'} (fun a => level (C (pi (projT1 a))))
    (fun a'l ll => match a'l with | existT _ a' l0 => k a' = inl l0 /\ ll = l (projT1 a'l) \/ ~k a' = inl l0 /\ ll = level_bot end)
  ).
  ss.
  hexploit H.
  { i. destruct x; ss. destruct (classic (k x = inl l0)).
    { exists (l x). split. { left; auto. } { i. des; ss. } }
    { exists level_bot. split. { right; auto. } { i. des; ss. } }
  }
  i. des. exists (Some f). right. do 2 eexists. splits; try reflexivity.
  i. specialize (H0 (existT _ a' l0)). ss.
Qed.
Lemma level_righter_rel_ex {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A) (k : forall a, L a + R a)
  (n : level (A' [|->>] (fun a' => C (pi a')))) :
  exists n', level_righter_rel pi k n n'.
Proof.
  destruct n.
  2 : exists None; unfold level_righter_rel; eauto.
  epose proof (dependent_unique_choice {a' : A' & R a'} (fun a => level (C (pi (projT1 a))))
    (fun a'r lr => match a'r with | existT _ a' r => k a' = inr r /\ lr = l (projT1 a'r) \/ ~k a' = inr r /\ lr = level_bot end)
  ).
  ss.
  hexploit H.
  { i. destruct x; ss. destruct (classic (k x = inr r)).
    { exists (l x). split. { left; auto. } { i. des; ss. } }
    { exists level_bot. split. { right; auto. } { i. des; ss. } }
  }
  i. des. exists (Some f). right. do 2 eexists. splits; try reflexivity.
  i. specialize (H0 (existT _ a' r)). ss.
Qed.

(* The users do not want to directly unfold productivity_cmatch. *)
Definition productivity_cmatch {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A) (k : forall a, L a + R a)
  (p1 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & L a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  (p2 : Rel2 (level (A [|->>] C)) (level ({ a' : A' & R a' } [|->>] (fun a' => C (pi (projT1 a'))))))
  : Rel2 (level (A [|->>] C)) (level (A' [|->>] (fun a' => C (pi a')))) :=
  fun m n =>
    exists n' (EQ : n = Some n'),
      (exists ll, p1 m ll /\ ~ll <l= level_bot /\ level_lefter_rel pi k n ll) \/ (exists lr, p2 m lr /\ ~lr <l= level_bot /\ level_righter_rel pi k n lr).

Lemma productive_cmatch {A A' : Type} {C : A -> CTT} {L R : A' -> Type}
  (pi : A' -> A) (k : forall a, L a + R a)
  (F1 : cFun (A [|->>] C) ({ a' : A' & L a' } [|->>] (fun a' => C (pi (projT1 a')))))
  (F2 : cFun (A [|->>] C) ({ a' : A' & R a' } [|->>] (fun a' => C (pi (projT1 a')))))
  p1 p2
  (PROD1 : productive p1 F1) (PROD2 : productive p2 F2) :
  productive (productivity_cmatch pi k p1 p2) (cmatch pi k F1 F2).
Proof.
  unfold productive, productive_at in *.
  i. unfold cmatch. rewrite_eq_upto. ss. des_ifs.
  i. unfold productivity_cmatch in EQ. des_ifs.
  - pose proof (level_lefter_rel_ex pi k (Some l)) as HL.
    destruct HL as [ll HL].
    specialize (PROD1 ll c1 c2).
    assert (eq_upto ll (F1 c1) (F1 c2)).
    { destruct (classic (ll <l= level_bot)).
      { eapply eq_upto_mon; eauto. apply eq_upto_level_bot. }
      { apply PROD1. i. apply EQ. eexists. exists eq_refl. left. eauto. }
    }
    unfold level_lefter_rel in HL. rewrite_eq_upto in H. ss. des; ss.
    des_ifs. specialize (HL1 a l0). des; ss. specialize (H (existT _ a l0)). rewrite HL0 in H. ss.
  - pose proof (level_righter_rel_ex pi k (Some l)) as HR.
    destruct HR as [lr HR].
    specialize (PROD2 lr c1 c2).
    assert (eq_upto lr (F2 c1) (F2 c2)).
    { destruct (classic (lr <l= level_bot)).
      { eapply eq_upto_mon; eauto. apply eq_upto_level_bot. }
      { apply PROD2. i. apply EQ. eexists. exists eq_refl. right. eauto. }
    }
    unfold level_righter_rel in HR. rewrite_eq_upto in H. ss. des; ss.
    des_ifs. specialize (HR1 a r). des; ss. specialize (H (existT _ a r)). rewrite HR0 in H. ss.
Qed.

Definition flmap {C1 C2 : CTT}
  (f1 : cFun C1 C2) :
  cFun ([list] C1) ([list] C2) :=
  List.map f1.
(* U+29C6 *)
Notation " ⧆ f " := (flmap f)
  (at level 0) : cocosym_scope.

(* we need m' tt = level_bot condition since we cannot ensure that shape is same (i.e. length is same) *)
Definition productivity_flmap {C1 C2}
  (p : Rel2 (level C1) (level C2)) :
    Rel2 (level ([list] C1)) (level ([list] C2)) :=
  productivity_fmap (build_ASPFunctor _ Unlist_SPF dummy_hint) p.

Lemma productive_at_flmap {C1 C2 : CTT}
  (f : cFun C1 C2) p n
  (PROD : productive_at p (n tt) f) :
  productive_at (productivity_flmap p) (Some n) (flmap f).
Proof.
  ii. eapply (productive_at_fmap (build_ASPFunctor _ Unlist_SPF dummy_hint)); eauto.
Qed.

Lemma productive_flmap {C1 C2 : CTT}
  (f : cFun C1 C2) p
  (PROD : productive p f) :
  productive (productivity_flmap p) (flmap f).
Proof.
  eapply (productive_fmap (build_ASPFunctor _ Unlist_SPF dummy_hint)). auto.
Qed.

Definition femap (E : Type) {C1 C2 : CTT}
  (f1 : cFun C1 C2) :
  cFun (E [->] C1) (E [->] C2) :=
  (fun f fx a => f (fx a)) f1.
(* U+29C4 *)
Notation " E ⧄ f " := (femap E f)
  (at level 37, left associativity) : cocosym_scope.

(* Here we don't need m' tt = level_bot condition since the shape is unique. *)
Definition productivity_femap (E : Type) {C1 C2 : CTT}
  (p : Rel2 (level C1) (level C2)) :
    Rel2 (level (E [->] C1)) (level (E [->] C2)) :=
  fun n1 n2 => exists m' n' (EQm : n1 = Some m') (EQn : n2 = Some n'), p (m' tt) (n' tt).

Lemma productive_at_femap (E : Type) {C1 C2 : CTT}
  (f : cFun C1 C2) p n
  (PROD : productive_at p (n tt) f) :
  productive_at (productivity_femap E p) (Some n) (femap E f).
Proof.
  ii. rewrite_eq_upto. ss.
  i. apply PROD. i. hexploit (EQ (Some (fun _ => m))). {
    do 2 eexists. do 2 exists eq_refl. auto. }
  i. rewrite_eq_upto in H0. ss.
Qed.

Lemma productive_femap (E : Type) {C1 C2 : CTT}
  (f : cFun C1 C2) p
  (PROD : productive p f) :
  productive (productivity_femap E p) (femap E f).
Proof.
  intro n. destruct n; ss. eapply productive_at_femap; eauto.
Qed.

Definition ceproj {A : Type} {C : CTT} : A -> cFun (A [->] C) C :=
  fun a fx => fx a.

Definition productivity_ceproj {A : Type} {C : CTT} :
    Rel2 (level (A [->] C)) (level C) :=
  fun m n => exists m' (EQm : m = Some m'), m' tt = n.

Lemma productive_ceproj {A : Type} {C : CTT} :
  forall a, productive (productivity_ceproj) (@ceproj A C a).
Proof.
  unfold ceproj, productivity_ceproj.
  ii. hexploit (EQ (Some (fun _ => n))).
  - do 2 eexists. reflexivity. ss.
  - i. rewrite_eq_upto in H. ss.
Qed.

Definition ceswap {A1 : Type} {C1 C2 : CTT}
  (f : A1 -> cFun C1 C2) :
  cFun C1 (A1 [->] C2) :=
  fun c a => f a c.
Notation "⤩ x" := (ceswap x) (at level 0) : cocosym_scope.

Definition productivity_ceswap {A1 : Type} {C1 C2 : CTT}
  (p : A1 -> Rel2 (level C1) (level C2)) :
  Rel2 (level C1) (level (A1 [->] C2)) :=
  productivity_sfmap (build_ASPFunctor _ (Unexpn_SPF A1) singleton_expnunit_hint) (\Rs/ p).

Lemma productive_at_ceswap {A1 : Type} {C1 C2 : CTT} p n
  (f : A1 -> cFun C1 C2)
  (PROD : forall a, productive_at (p a) (n tt) (f a)) :
  productive_at (productivity_ceswap p) (Some n) (ceswap f).
Proof.
  unfold ceswap, productivity_ceswap, productivity_sfmap, "\Rs/". ii.
  rewrite_eq_upto. ss. i.
  eapply PROD. i. eauto.
Qed.

Lemma productive_ceswap {A1 : Type} {C1 C2 : CTT} p
  (f : A1 -> cFun C1 C2)
  (PROD : forall a, productive (p a) (f a)) :
  productive (productivity_ceswap p) (ceswap f).
Proof.
  intro n. destruct n; ss. eapply productive_at_ceswap.
  i. eapply PROD.
Qed.

Definition cepair {A1 : Type} {C1 C2 : CTT} :
  cFun ((A1 [->] C1) [*] (A1 [->] C2)) (A1 [->] C1 [*] C2) :=
  fun f x => (fst f x, snd f x).

Definition productivity_cepair {A1 : Type} {C1 C2 : CTT} :
  Rel2 (level ((A1 [->] C1) [*] (A1 [->] C2))) (level (A1 [->] C1 [*] C2)) :=
  fun m n => exists m' n' mt mf n''
    (EQm : m = Some m') (EQn : n = Some n')
    (EQmt : m' true = Some mt) (EQmf : m' false = Some mf)
    (EQn' : n' tt = Some n''),
    mt tt = n'' true /\ mf tt = n'' false.

Lemma productive_at_cepair {A1 : Type} {C1 C2 : CTT} n :
  productive_at productivity_cepair n (@cepair A1 C1 C2).
Proof.
  unfold cepair, productivity_cepair. ii.
  destruct n; ss. rewrite_eq_upto. ss. i.
  rewrite_eq_upto. ss. des_ifs.
  hexploit (EQ (Some (fun b:bool => if b
    return (level (if b then A1 [->] C1 else A1 [->] C2))
    then Some (fun _ => l0 true) else Some (fun _ => l0 false)))). {
    do 5 eexists. do 4 exists eq_refl. exists Heq. ss.
  }
  intro EQ'. rewrite_eq_upto in EQ'. ss. destruct EQ' as [EQ1 EQ2].
  rewrite_eq_upto in EQ1. rewrite_eq_upto in EQ2. ss.
Qed.

Lemma productive_cepair {A1 : Type} {C1 C2 : CTT} :
  productive productivity_cepair (@cepair A1 C1 C2).
Proof.
  intro n. eapply productive_at_cepair; eauto.
Qed.

(* old expn *)

Definition ceself_old {A1 A2 : Type} {C1 : CTT} (* e for expn *)
  (alpha : A2 -> A1) :
  cFun (A1 [->] C1) (A2 [->] C1) :=
  fun x a => x (alpha a).

Definition productivity_ceself_old {A1 A2 : Type} {C1 : CTT} :
  Rel2 (level (A1 [->] C1)) (level (A2 [->] C1)) :=
  eq.

Lemma productive_at_ceself_old {A1 A2 : Type} {C1 : CTT}
  n (alpha : A2 -> A1) :
  productive_at productivity_ceself_old n (@ceself_old A1 A2 C1 alpha).
Proof.
  ii. unfold ceself_old, productivity_ceself_old in *. ss.
  rewrite_eq_upto. simpl. des_ifs. i.
  epose proof (EQ (Some l) eq_refl) as EQ'.
  rewrite_eq_upto in EQ'. ss.
Qed.

Lemma productive_ceself_old {A1 A2 : Type} {C1 : CTT}
  (alpha : A2 -> A1) :
  productive productivity_ceself_old (@ceself_old A1 A2 C1 alpha).
Proof.
  intro n. eapply productive_at_ceself_old.
Qed.

Definition celift {A1 A2 : Type} {C1 C2 : CTT}
    (beta : A1 -> A2)
    (g : cFun ([[A2]] [*] C1) C2) :
    cFun (A1 [->] C1) (A1 [->] C2) :=
  fun x a => g (beta a, x a).

Definition productivity_celift {A1 A2 : Type} {C1 C2 : CTT}
    (p : Rel2 (level ([[A2]] [*] C1)) (level C2)) :
    Rel2 (level (A1 [->] C1)) (level (A1 [->] C2)) :=
  fun m n => exists m' n' (EQm : m = Some m') (EQn : n = Some n'),
    exists cl, p (Some (fun a:bool => if a
        return (level (if a then [[A2]] else C1))
        then cl else m' tt))
      (n' tt).

Lemma productive_at_celift {A1 A2 : Type} {C1 C2 : CTT} p n
  (beta : A1 -> A2)
  (g : cFun ([[A2]] [*] C1) C2)
  (PROD : productive_at p (n tt) g) :
  productive_at (productivity_celift p) (Some n) (celift beta g).
Proof.
  unfold celift, productivity_celift. fold @level.
  ii. ss.
  rewrite_eq_upto. ss. i.
  unshelve eapply (PROD (beta a, c1 a) (beta a, c2 a) _).
  i. rewrite_eq_upto. ss. des_ifs. ss. split; try reflexivity.
  unshelve eapply (EQ (Some (fun _ => l false)) _ a).
  do 2 eexists. do 2 exists eq_refl. eexists.
  match goal with |- p (Some ?l') _ => replace l' with l; eauto end.
  extensionality b. des_ifs.
Qed.

Lemma productive_celift {A1 A2 : Type} {C1 C2 : CTT} p
  (beta : A1 -> A2)
  (g : cFun ([[A2]] [*] C1) C2)
  (PROD : productive p g) :
  productive (productivity_celift p) (celift beta g).
Proof.
  intro n. destruct n; ss. eapply productive_at_celift. eauto.
Qed.

Definition cgecurry_old {A2 A3 : Type} {C1 C2 C3 : CTT}
  (beta : A2 -> A3)
  (g : cFun ([[A3]] [*] C2) C3)
  (f : cFun C1 (A2 [->] C2)) :
    cFun C1 (A2 [->] C3) :=
  (celift beta g) ⊚ f.

(* \ltcc, \multimap *)
Notation " g ⪦ beta ⊸ f " := (cgecurry_old beta g f)
  (at level 39, left associativity) : cocosym_scope.

Definition productivity_cgecurry_old {A2 A3 : Type} {C1 C2 C3 : CTT}
  (p1 : Rel2 (level C1) (level (A2 [->] C2)))
  (p2 : Rel2 (level ([[A3]] [*] C2)) (level C3)) :
  Rel2 (level C1) (level (A2 [->] C3)) :=
  p1 <.> (productivity_celift p2).
Notation "R1 <^> R2" := (productivity_cgecurry_old R1 R2) (at level 52, right associativity) : coco_scope.

Lemma productive_at_cgecurry_old {A2 A3 : Type} {C1 C2 C3 : CTT} p1 p2 n
    (beta : A2 -> A3)
    (g : cFun ([[A3]] [*] C2) C3)
    (f : cFun C1 (A2 [->] C2))
    (PRODf : forall m, productivity_celift p2 m (Some n) -> productive_at p1 m f)
    (PRODg : productive_at p2 (n tt) g) :
  productive_at (p1 <^> p2) (Some n) (cgecurry_old beta g f).
Proof.
  eapply productive_at_composition; ss.
  eapply productive_at_celift; ss.
Qed.

Lemma productive_cgecurry_old {A2 A3 : Type} {C1 C2 C3 : CTT} p1 p2
    (beta : A2 -> A3)
    (g : cFun ([[A3]] [*] C2) C3)
    (f : cFun C1 (A2 [->] C2))
    (PRODf : productive p1 f)
    (PRODg : productive p2 g) :
  productive (p1 <^> p2) (cgecurry_old beta g f).
Proof.
  intros n. destruct n; ss. eapply productive_at_cgecurry_old; eauto.
Qed.

(* In the D-zone (D for depexpn), automation cannot help you much. *)
Definition cnself {A1 A2 : Type} {C1 : A1 -> CTT} (* d for depexpn *)
  (alpha : A2 -> A1) :
  cFun (A1 [|->>] C1) (A2 [|->>] (fun x2 => C1 (alpha x2))) :=
  fun x a => x (alpha a).

Program Definition productivity_cnself {A1 A2 : Type} {C1 : A1 -> CTT}
  (alpha : A2 -> A1) :
  Rel2 (level (A1 [|->>] C1)) (level (A2 [|->>] (fun x2 => C1 (alpha x2)))) :=
  fun m n => exists m' n' (EQm : m = Some m') (EQn : n = Some n'),
    forall a1 : A1,
    (m' a1 = level_bot) \/
    (exists a2, alpha a2 = a1 /\ (m' (alpha a2)) = (n' a2)).

Lemma productive_cnself {A1 A2 : Type} {C1 : A1 -> CTT}
  (alpha : A2 -> A1) :
  productive (productivity_cnself alpha) (@cnself A1 A2 C1 alpha).
Proof.
  unfold cnself, productivity_cnself in *. fold @level. ii. destruct n; ss.
  rewrite_eq_upto. ss. i.
  destruct (@level_one_point A1 C1 (alpha a) (l a)) as [m [mEQ mH] ].
  unshelve epose proof (EQ (Some m) _) as EQ.
  - do 2 eexists. do 2 exists eq_refl. i. destruct (classic (a1 = alpha a)).
    + right. eexists a. split; ss.
    + left. rewrite mH; eauto.
  - rewrite_eq_upto in EQ. ss. specialize (EQ (alpha a)). rewrite mEQ in EQ. auto.
Qed.

Definition cnlift {A1 A2 A3 : Type} {C1 : A1 -> CTT} {C2 : A2 -> CTT}
    (beta1 : A3 -> A1)
    (beta2 : A3 -> A2)
    (g : forall (x3 : A3), cFun (C1 (beta1 x3)) (C2 (beta2 x3))) :
    cFun (A3 [|->>] (fun x3 : A3 => C1 (beta1 x3))) (A3 [|->>] (fun x3 : A3 => C2 (beta2 x3))) :=
  fun f x => g x (f x).

Definition productivity_cnlift {A1 A2 A3} {C1 : A1 -> CTT} {C2 : A2 -> CTT}
  (beta1 : A3 -> A1)
  (beta2 : A3 -> A2)
  (p : forall (x3 : A3), Rel2 (level (C1 (beta1 x3))) (level (C2 (beta2 x3)))) :
    Rel2 (level (A3 [|->>] (fun x3 : A3 => C1 (beta1 x3)))) (level (A3 [|->>] (fun x3 : A3 => C2 (beta2 x3)))) :=
  fun m n => exists m' n' (EQm : m = Some m') (EQn : n = Some n'), forall a3,
    (m' a3 = level_bot) \/
    (p a3 (m' a3) (n' a3)).

Lemma productive_at_cnlift {A1 A2 A3 : Type} {C1 : A1 -> CTT} {C2 : A2 -> CTT}
  (beta1 : A3 -> A1)
  (beta2 : A3 -> A2) n
  (p : forall a3, Rel2 (level (C1 (beta1 a3))) (level (C2 (beta2 a3))))
  (g : forall (a3 : A3), cFun (C1 (beta1 a3)) (C2 (beta2 a3)))
  (PROD : forall a3, productive_at (p a3) (n a3) (g a3)) :
  productive_at (productivity_cnlift beta1 beta2 p) (Some n) (cnlift beta1 beta2 g).
Proof.
  unfold cnlift, productivity_cnlift. fold @level.
  ii. rewrite_eq_upto. ss. i.
  eapply (PROD a (c1 a) (c2 a)). i.
  destruct (@level_one_point A3 (fun a => C1 (beta1 a)) a m) as [m' [m'EQ m'H] ].
  unshelve epose proof (EQ (Some m') _) as EQ.
  - do 2 eexists. do 2 exists eq_refl. i.
    destruct (classic (a = a3)); [right|left]; subst; ss.
    rewrite m'H; eauto.
  - subst. rewrite_eq_upto in EQ. ss.
Qed.

Lemma productive_cnlift {A1 A2 A3 : Type} {C1 : A1 -> CTT} {C2 : A2 -> CTT}
  (beta1 : A3 -> A1)
  (beta2 : A3 -> A2)
  (p : forall a3, Rel2 (level (C1 (beta1 a3))) (level (C2 (beta2 a3))))
  (g : forall (a3 : A3), cFun (C1 (beta1 a3)) (C2 (beta2 a3)))
  (PROD : forall a3, productive (p a3) (g a3)) :
  productive (productivity_cnlift beta1 beta2 p) (cnlift beta1 beta2 g).
Proof.
  intro n; destruct n; ss.
  eapply productive_at_cnlift. i. eapply (PROD a3 (l a3)).
Qed.

Definition cncomposition {A0 A1 A2 : Type} {A3 : Type}
    {C0 : A0 -> CTT} {C1 : A1 -> CTT} {C2 : A2 -> CTT}
    (beta0 : A3 -> A0)
    (beta1 : A3 -> A1)
    (beta2 : A3 -> A2)
    (g : forall (x3 : A3), cFun (C1 (beta1 x3)) (C2 (beta2 x3)))
    (F : cFun (A3 [|->>] (fun x3 : A3 => C0 (beta0 x3))) (A3 [|->>] (fun x3 : A3 => C1 (beta1 x3)))) :
    cFun (A3 [|->>] (fun x3 : A3 => C0 (beta0 x3))) (A3 [|->>] (fun x3 : A3 => C2 (beta2 x3))) :=
  (cnlift beta1 beta2 g) ⊚ F.

Definition productivity_cncomposition {A0 A1 A2 A3 : Type}
  {C0 : A0 -> CTT} {C1 : A1 -> CTT} {C2 : A2 -> CTT}
  (beta0 : A3 -> A0)
  (beta1 : A3 -> A1)
  (beta2 : A3 -> A2)
  (p1 : Rel2 (level (A3 [|->>] (fun x3 : A3 => C0 (beta0 x3)))) (level (A3 [|->>] (fun x3 : A3 => C1 (beta1 x3)))))
  (p2 : forall (x3 : A3), Rel2 (level (C1 (beta1 x3))) (level (C2 (beta2 x3)))) :
  Rel2 (level (A3 [|->>] (fun x3 : A3 => C0 (beta0 x3)))) (level (A3 [|->>] (fun x3 : A3 => C2 (beta2 x3)))) :=
  p1 <.> (productivity_cnlift beta1 beta2 p2).
(* Notation "R1 <^^> R2" := (productivity_cncomposition R1 R2) (at level 52, right associativity) : coco_scope. *)

Definition productive_at_cncomposition {A0 A1 A2 A3 : Type}
  {C0 : A0 -> CTT} {C1 : A1 -> CTT} {C2 : A2 -> CTT}
  (beta0 : A3 -> A0)
  (beta1 : A3 -> A1)
  (beta2 : A3 -> A2) n
  (p1 : Rel2 (level (A3 [|->>] (fun x3 : A3 => C0 (beta0 x3)))) (level (A3 [|->>] (fun x3 : A3 => C1 (beta1 x3)))))
  (p2 : forall (x3 : A3), Rel2 (level (C1 (beta1 x3))) (level (C2 (beta2 x3))))
  (g : forall (x3 : A3), cFun (C1 (beta1 x3)) (C2 (beta2 x3)))
  (F : cFun (A3 [|->>] (fun x3 : A3 => C0 (beta0 x3))) (A3 [|->>] (fun x3 : A3 => C1 (beta1 x3))))
  (PRD1 : forall m, (productivity_cnlift beta1 beta2 p2 m (Some n)) -> productive_at p1 m F)
  (PRD2 : forall (x3 : A3), productive_at (p2 x3) (n x3) (g x3)) :
  productive_at (productivity_cncomposition beta0 beta1 beta2 p1 p2) (Some n)
    (cncomposition beta0 beta1 beta2 g F).
Proof.
  eapply productive_at_composition; ss.
  eapply productive_at_cnlift; eauto.
Qed.

Definition productive_cncomposition {A0 A1 A2 A3 : Type}
  {C0 : A0 -> CTT} {C1 : A1 -> CTT} {C2 : A2 -> CTT}
  (beta0 : A3 -> A0)
  (beta1 : A3 -> A1)
  (beta2 : A3 -> A2)
  (p1 : Rel2 (level (A3 [|->>] (fun x3 : A3 => C0 (beta0 x3)))) (level (A3 [|->>] (fun x3 : A3 => C1 (beta1 x3)))))
  (p2 : forall (x3 : A3), Rel2 (level (C1 (beta1 x3))) (level (C2 (beta2 x3))))
  (g : forall (x3 : A3), cFun (C1 (beta1 x3)) (C2 (beta2 x3)))
  (F : cFun (A3 [|->>] (fun x3 : A3 => C0 (beta0 x3))) (A3 [|->>] (fun x3 : A3 => C1 (beta1 x3))))
  (PRD1 : productive p1 F)
  (PRD2 : forall (x3 : A3), productive (p2 x3) (g x3)) :
  productive (productivity_cncomposition beta0 beta1 beta2 p1 p2)
    (cncomposition beta0 beta1 beta2 g F).
Proof.
  intro n. destruct n; ss.
  eapply productive_at_cncomposition; i; eauto.
  eapply (PRD2 x3 (l x3)).
Qed.

Definition cncond {A3 : Type} {C1 : CTT} {C2 : A3 -> CTT}
    (COND : A3 -> bool)
    (G1 : cFun C1 (A3 [|->>] (fun x3 : A3 => C2 x3)))
    (G2 : cFun C1 (A3 [|->>] (fun x3 : A3 => C2 x3))) :
    cFun C1 (A3 [|->>] (fun x3 : A3 => C2 x3)) :=
  fun f x => if (COND x) then (G1 f x) else (G2 f x).

Definition productivity_cncond {A3 : Type}
  {C1 : CTT} {C2 : A3 -> CTT}
  (COND : A3 -> bool)
  (p1 : Rel2 (level C1) (level (A3 [|->>] (fun x3 : A3 => C2 x3))))
  (p2 : Rel2 (level C1) (level (A3 [|->>] (fun x3 : A3 => C2 x3)))) :
    Rel2 (level C1) (level (A3 [|->>] (fun x3 : A3 => C2 x3))) :=
  fun m n => exists n' (EQn : n = Some n'),
    p1 m (Some (fun a => if (COND a) then n' a else level_bot)) \/
    p2 m (Some (fun a => if (COND a) then level_bot else n' a)).

Definition productive_at_cncond {A3 : Type}
  {C1 : CTT} {C2 : A3 -> CTT}
  (COND : A3 -> bool) n
  (p1 : Rel2 (level C1) (level (A3 [|->>] (fun x3 : A3 => C2 x3))))
  (p2 : Rel2 (level C1) (level (A3 [|->>] (fun x3 : A3 => C2 x3))))
  (G1 : cFun C1 (A3 [|->>] (fun x3 : A3 => C2 x3)))
  (G2 : cFun C1 (A3 [|->>] (fun x3 : A3 => C2 x3)))
  (PROD1 : productive_at p1 (Some (fun a : A3 => if COND a then n a else level_bot)) G1)
  (PROD2 : productive_at p2 (Some (fun a0 : A3 => if COND a0 then level_bot else n a0)) G2) :
  productive_at (productivity_cncond COND p1 p2) (Some n)
    (cncond COND G1 G2).
Proof.
  unfold cncond, productivity_cncond. fold @level. ii.
  rewrite_eq_upto. ss. i. des_ifs; ss.
  - eapply eq_upto_mon; cycle 1.
    + eapply PROD1. i. apply EQ; eauto.
    + des_ifs. reflexivity.
  - eapply eq_upto_mon; cycle 1.
    + eapply PROD2. i. apply EQ; eauto.
    + des_ifs. reflexivity.
Qed.

Definition productive_cncond {A3 : Type}
  {C1 : CTT} {C2 : A3 -> CTT}
  (COND : A3 -> bool)
  (p1 : Rel2 (level C1) (level (A3 [|->>] (fun x3 : A3 => C2 x3))))
  (p2 : Rel2 (level C1) (level (A3 [|->>] (fun x3 : A3 => C2 x3))))
  (G1 : cFun C1 (A3 [|->>] (fun x3 : A3 => C2 x3)))
  (G2 : cFun C1 (A3 [|->>] (fun x3 : A3 => C2 x3)))
  (PROD1 : productive p1 G1)
  (PROD2 : productive p2 G2) :
  productive (productivity_cncond COND p1 p2)
    (cncond COND G1 G2).
Proof.
  intro n. destruct n; ss.
  eapply productive_at_cncond; eauto.
Qed.

Definition cnproj {A : Type} {C : A -> CTT} (a : A) : cFun (A [|->>] C) (C a) :=
  fun fx => fx a.
Notation "|⦿ x" := (cnproj x) (at level 0) : cocosym_scope.

Definition productivity_cnproj {A : Type} {C : A -> CTT} (a : A) :
    Rel2 (level (A [|->>] C)) (level (C a)) :=
  fun m n => exists m' (EQm : m = Some m'),
    m' a = n /\ (forall a', a' = a \/ m' a' = level_bot).

Lemma productive_cnproj {A : Type} {C : A -> CTT} (a : A) :
  productive (productivity_cnproj a) (@cnproj A C a).
Proof.
  unfold cnproj, productivity_cnproj. fold level.
  ii. destruct (@level_one_point A C a n) as [m [mEQ mH] ].
  hexploit (EQ (Some m)).
  - eexists. exists eq_refl. split; ss. i. destruct (classic (a = a')); eauto.
  - i. rewrite_eq_upto in H. ss. specialize (H a). subst; ss.
Qed.

Definition cnswap {A : Type} {C1 : CTT} {C2 : A -> CTT} (f : forall a : A, cFun C1 (C2 a)) :
    cFun C1 (A [|->>] C2) :=
  fun x a => f a x.
Notation "|⤩ x" := (cnswap x) (at level 0) : cocosym_scope.

Definition productivity_cnswap {A : Type} {C1 : CTT} {C2 : A -> CTT} (p : forall a : A, Rel2 (level C1) (level (C2 a))) :
  Rel2 (level C1) (level (A [|->>] C2)) :=
  fun m n => exists n' (EQn : n = Some n'), exists a, ~n' a <l= level_bot /\ p a m (n' a).

Lemma productive_at_cnswap {A : Type} {C1 : CTT} {C2 : A -> CTT} (f : forall a : A, cFun C1 (C2 a)) p n
  (PROD : forall a, productive_at (p a) (n a) (f a)) :
  productive_at (productivity_cnswap p) (Some n) (cnswap f).
Proof.
  unfold cnswap, productivity_cnswap. fold @level. ii.
  rewrite_eq_upto. ss. i.
  destruct (classic (n a <l= level_bot)). { eapply eq_upto_mon; eauto. apply eq_upto_level_bot. }
  apply PROD. i. apply EQ. eauto.
Qed.

Lemma productive_cnswap {A : Type} {C1 : CTT} {C2 : A -> CTT} (f : forall a : A, cFun C1 (C2 a)) p
  (PROD : forall a, productive (p a) (f a)) :
  productive (productivity_cnswap p) (cnswap f).
Proof.
  intro n. destruct n; ss.
  apply productive_at_cnswap; ss.
  i. apply (PROD a (l a)).
Qed.

Definition cneconv {A : Type} {C : CTT} : (A [|->] C) --> (A [->] C) := id.

Definition productivity_cneconv {A : Type} {C : CTT} : (A [|->] C) -P-> (A [->] C) :=
  fun m n => match (m, n) with
  | (Some m', Some n') => forall a, n' tt = m' a
  | (_,_) => False
  end.

Lemma productive_cneconv {A : Type} {C : CTT} :
  productive productivity_cneconv (@cneconv A C).
Proof.
  unfold cneconv, id, productivity_cneconv. ii. destruct n; ss. rewrite_eq_upto. ss. i.
  specialize (EQ (Some (fun _ => l tt))).
  rewrite_eq_upto in EQ; ss; i; reflexivity.
Qed.

Definition cenconv {A : Type} {C : CTT} : (A [->] C) --> (A [|->] C) := id.

Definition productivity_cenconv {A : Type} {C : CTT} : (A [->] C) -P-> (A [|->] C) :=
  fun m n => match (m, n) with
  | (Some m', Some n') => exists a, n' a = m' tt
  | (_,_) => False
  end.

Lemma productive_cenconv {A : Type} {C : CTT} :
  productive productivity_cenconv (@cenconv A C).
Proof.
  unfold cenconv, id, productivity_cenconv. ii. destruct n; ss. rewrite_eq_upto. ss. i.
  specialize (EQ (Some (fun _ => l a))).
  rewrite_eq_upto in EQ; ss; i. eexists. reflexivity.
Qed.

Goal forall A C, (@productivity_cneconv A C) <.> productivity_cenconv =R> eq.
unfold "<.>", "=R>", productivity_cneconv, productivity_cenconv. i.
des. des_ifs. des. f_equal. extensionality a'. rewrite <-R1ab, <-R1ab0.
Abort.
Goal forall A C, (@productivity_cenconv A C) <.> productivity_cneconv =R> eq.
unfold "<.>", "=R>", productivity_cneconv, productivity_cenconv. i.
des. des_ifs. des. f_equal. extensionality a'. destruct a'.
rewrite <-R1ab, <-R1ab0. ss.
Qed.

Definition cfst {C1 C2} : cFun (C1 [*] C2) C1 := fst.
Definition csnd {C1 C2} : cFun (C1 [*] C2) C2 := snd.

Definition productivity_cfst {C1 C2} : Rel2 (level (C1 [*] C2)) (level C1) :=
  fun m n => exists m' (EQm : m = Some m'), m' true = n /\ m' false = level_bot.
Definition productivity_csnd {C1 C2} : Rel2 (level (C1 [*] C2)) (level C2) :=
  fun m n => exists m' (EQm : m = Some m'), m' false = n /\ m' true = level_bot.

Theorem productive_cfst {C1 C2} :
  productive productivity_cfst (@cfst C1 C2).
Proof.
  ii. destruct c1, c2. fold @cttType in *. ss.
  unfold productivity_cfst in *. fold @level in EQ.
  unshelve epose proof (EQ (Some (fun a : bool =>
    if a return (level (if a then C1 else C2)) then n else level_bot)) _) as EQ.
  { eexists. exists eq_refl. ss. }
  rewrite_eq_upto in EQ. ss. des. eauto.
Qed.

Theorem productive_csnd {C1 C2} :
  productive productivity_csnd (@csnd C1 C2).
Proof.
  ii. destruct c1, c2. fold @cttType in *. ss.
  unfold productivity_csnd in *. fold @level in EQ.
  unshelve epose proof (EQ (Some (fun a : bool =>
    if a return (level (if a then C1 else C2)) then level_bot else n)) _) as EQ.
  { eexists. exists eq_refl. ss. }
  rewrite_eq_upto in EQ. ss. des. eauto.
Qed.

Definition cpair {C1 C2} : <[ C1 ]> -> cFun C2 (C1 [*] C2) := fun x y => (x,y).
Notation "⦅ x , y , .. , z ⦆" := (cpair .. (cpair x y) .. z) : cocosym_scope.

Arguments cpair : simpl never.
Arguments cfst : simpl never.
Arguments csnd : simpl never.
Lemma cpair_simpl {C1 C2 : CTT}
  (c : <[ C1 [*] C2 ]>) :
  cpair (cfst c) (csnd c) = c.
Proof.
  unfold cpair, cfst, csnd. destruct c. ss.
Qed.
Hint Rewrite @cpair_simpl : cocorewrite.
Lemma cfst_simpl {C1 C2 : CTT}
  (c1 : <[ C1 ]>) (c2 : <[ C2 ]>) :
  cfst (cpair c1 c2) = c1.
Proof.
  unfold cpair, cfst, csnd. ss.
Qed.
Hint Rewrite @cfst_simpl : cocorewrite.
Lemma csnd_simpl {C1 C2 : CTT}
  (c1 : <[ C1 ]>) (c2 : <[ C2 ]>) :
  csnd (cpair c1 c2) = c2.
Proof.
  unfold cpair, cfst, csnd. ss.
Qed.
Hint Rewrite @csnd_simpl : cocorewrite.

Definition productivity_cpair_arg1 {C1 C2} : Rel2 (level C2) (level (C1 [*] C2)) :=
  fun m n => exists n' (EQ : n = Some n'), m = n' false.
Definition productivity_cpair_arg2 {C1 C2} : Rel2 (level C1) (level (C1 [*] C2)) :=
  fun m n => exists n' (EQ : n = Some n'), m = n' true.

Theorem productive_cpair_arg1 {C1 C2} (x : <[ C1 ]>) :
  productive productivity_cpair_arg1 (@cpair C1 C2 x).
Proof.
  ii. destruct n; ss. unfold cpair. rewrite_eq_upto. ss. split.
  - reflexivity.
  - eapply EQ. eexists. exists eq_refl. ss.
Qed.

Theorem productive_cpair_arg2 {C1 C2} (x : <[ C2 ]>) :
  productive productivity_cpair_arg2 (fun y => @cpair C1 C2 y x).
Proof.
  ii. destruct n; ss. unfold cpair. rewrite_eq_upto. ss. split.
  - eapply EQ. eexists. exists eq_refl. ss.
  - reflexivity.
Qed.

Definition fpair {C1 C2 C3}
  (f1 : cFun C1 C2) (f2 : cFun C1 C3) :
    cFun C1 (C2 [*] C3) :=
  fun x => cpair (f1 x) (f2 x).
Notation " f ⊗ g " := (fpair f g)
  (at level 38, left associativity) : cocosym_scope.

Definition productivity_fpair {C1 C2 C3}
  (p1 : Rel2 (level C1) (level C2)) (p2 : Rel2 (level C1) (level C3)) :
    Rel2 (level C1) (level (C2 [*] C3)) :=
  fun m n => exists n' (EQ : n = Some n'), p1 m (n' true) \/ p2 m (n' false).
Notation "R1 <,> R2" := (productivity_fpair R1 R2) (at level 53, left associativity) : coco_scope.

Theorem productive_at_fpair {C1 C2 C3}
  (f1 : cFun C1 C2) (f2 : cFun C1 C3) p1 p2
  (n : forall b:bool, level (if b then C2 else C3))
  (PROD1 : productive_at p1 (n true) f1)
  (PROD2 : productive_at p2 (n false) f2) :
  productive_at (p1 <,> p2) (Some n) (fpair f1 f2).
Proof.
  unfold productivity_fpair, fpair. fold @level. ii.
  rewrite_eq_upto; ss. split.
  - eapply PROD1. i. eapply EQ. eexists. exists eq_refl. left. ss.
  - eapply PROD2. i. eapply EQ. eexists. exists eq_refl. right. ss.
Qed.

Theorem productive_fpair {C1 C2 C3}
  (f1 : cFun C1 C2) (f2 : cFun C1 C3) p1 p2
  (PROD1 : productive p1 f1) (PROD2 : productive p2 f2) :
  productive (p1 <,> p2) (fpair f1 f2).
Proof.
  intro n. destruct n; ss.
  eapply productive_at_fpair; ss.
Qed.

Definition fproduct {C1 C2 D1 D2}
  (f1 : cFun C1 D1) (f2 : cFun C2 D2) :
    cFun (C1 [*] C2) (D1 [*] D2) :=
  fun x => cpair (f1 (fst x)) (f2 (snd x)).
(* \boxtimes *)
Notation " f ⊠ g " := (fproduct f g)
  (at level 38, left associativity) : cocosym_scope.

Definition productivity_fproduct {C1 C2 D1 D2}
  (p1 : Rel2 (level C1) (level D1)) (p2 : Rel2 (level C2) (level D2)) :
    Rel2 (level (C1 [*] C2)) (level (D1 [*] D2)) :=
  fun m n => exists m' n' (EQm : m = Some m') (EQn : n = Some n'),
        (p1 (m' true) (n' true) /\ m' false = level_bot) \/
        (p2 (m' false) (n' false) /\ m' true = level_bot).
Notation "R1 <x> R2" := (productivity_fproduct R1 R2) (at level 53, left associativity) : coco_scope.

Theorem productive_at_fproduct {C1 C2 D1 D2}
  (f1 : cFun C1 D1) (f2 : cFun C2 D2) p1 p2
  (n : forall b:bool, level (if b then D1 else D2))
  (PROD1 : productive_at p1 (n true) f1)
  (PROD2 : productive_at p2 (n false) f2) :
  productive_at (p1 <x> p2) (Some n) (fproduct f1 f2).
Proof.
  unfold productivity_fproduct, fproduct. fold @level.
  ii. destruct c1 as [c11 c12]; destruct c2 as [c21 c22]. fold @cttType in *.
  epose proof (fun (m1 : level C1) (m2 : level C2) =>
    EQ (Some (fun b:bool => if b return (level (if b then C1 else C2)) then m1 else m2))) as EQ.
  rewrite_eq_upto. ss. split.
  - eapply PROD1. i. eapply (EQ m level_bot).
    do 2 eexists. do 2 exists eq_refl. left. ss.
  - eapply PROD2. i.  eapply (EQ level_bot m).
    do 2 eexists. do 2 exists eq_refl. right. ss.
Qed.

Theorem productive_fproduct {C1 C2 D1 D2}
  (f1 : cFun C1 D1) (f2 : cFun C2 D2) p1 p2
  (PROD1 : productive p1 f1) (PROD2 : productive p2 f2) :
  productive (p1 <x> p2) (fproduct f1 f2).
Proof.
  intro n; destruct n; ss.
  eapply productive_at_fproduct; ss.
Qed.

Lemma fpairP_weakly_asymptotically_stabilizes {C1 D1 D2} (p1 : Rel2 (level C1) (level D1)) (p2 : Rel2 (level C1) (level D2))
  (AS1 : weakly_asymptotically_stabilizes p1) (AS2 : weakly_asymptotically_stabilizes p2)
  (MONp1 : forall n m1 m2 (LE : m2<l=m1), p1 n m1 -> p1 n m2)
  (MONp2 : forall n m1 m2 (LE : m2<l=m1), p2 n m1 -> p2 n m2) :
  weakly_asymptotically_stabilizes (p1 <,> p2).
Proof.
  unfold weakly_asymptotically_stabilizes in *. i.
  destruct l. 2:{
    left. exists 0. ss. }
  specialize (AS1 (l true)). specialize (AS2 (l false)).
  unfold "<,>" in *. fold level. des.
  - left. exists (max m m0).
    rewrite_lord. ss. intro b. destruct b; ss;
    etransitivity; eauto; eapply each_lord_mon; nia.
  - right. i.
    specialize (AS1 n0). des.
    exists (max m n0').
    split; try nia. i. des;
    inv EQ; exists l; exists eq_refl.
    + left. eapply AS0. eapply MONp1; eauto.
      eapply each_lord_mon. nia.
    + right. eapply MONp2; [|eauto]. etransitivity; eauto.
      eapply each_lord_mon. nia.
  - right. i. specialize (AS2 n0). des.
    exists (max m n0').
    split; try nia. i. des;
    inv EQ; exists l; exists eq_refl.
    + left. eapply MONp1; [|eauto]. etransitivity; eauto.
      eapply each_lord_mon. nia.
    + right. eapply AS0. eapply MONp2; eauto.
      eapply each_lord_mon. nia.
  - right. i. specialize (AS1 n0). specialize (AS2 n0). des.
    exists (max n0' n0'0).
    split; try nia. i. des;
    inv EQ; exists l; exists eq_refl.
    + left. eapply AS3. eapply MONp1; eauto. eapply each_lord_mon. nia.
    + right. eapply AS0. eapply MONp2; eauto. eapply each_lord_mon. nia.
Qed.

(* Lemma fpairP_strongly_asymptotically_stabilizes {C1 D1 D2} (p1 : Rel2 (level C1) (level D1)) (p2 : Rel2 (level C1) (level D2))
  (AS1 : strongly_asymptotically_stabilizes p1) (AS2 : strongly_asymptotically_stabilizes p2) :
  strongly_asymptotically_stabilizes (p1 <,> p2).
Proof.
  unfold strongly_asymptotically_stabilizes in *. i.
  destruct l. 2:{ ss. nia. }
  specialize (AS1 (l true)) as AS1'. specialize (AS2 (l false)) as AS2'.
  unfold "<,>" in *. fold @level in *. des.
  - exists l. exists eq_refl.
    destruct a. ss. inv EQ.
    destruct x.
    + left. eauto.
    + right. eapply AS2'; eauto.
Abort. *)

Definition ccurry {C1 C2 C3 : CTT}
  (f : cFun (C1 [*] C2) C3) : <[ C1 ]> -> cFun C2 C3 :=
  fun c1 c2 => f (cpair c1 c2).
Definition cuncurry {C1 C2 C3 : CTT}
  (f : <[ C1 ]> -> cFun C2 C3) : cFun (C1 [*] C2) C3 :=
  fun c => f (cfst c) (csnd c).
Tactic Notation "uf_cur" :=
  unfold ccurry, cuncurry in *.

Definition productivity_ccurry_arg1 {C1 C2 C3}
  (p1 : Rel2 (level (C1 [*] C2)) (level C3)) :
    Rel2 (level C2) (level C3) :=
  fun m n => exists m1,
    p1 (Some (fun a: bool =>
      if a return (level (if a then C1 else C2)) then m1 else m
      )) n.

Theorem productive_at_ccurry_arg1 {C1 C2 C3}
    (f : cFun (C1 [*] C2) C3) p n
    (PROD : productive_at p n f) :
  forall x, productive_at (productivity_ccurry_arg1 p) n (ccurry f x).
Proof.
  ii. unfold ccurry, cpair, productivity_ccurry_arg1 in *.
  eapply PROD. i. destruct m; ss. rewrite_eq_upto. ss. split; try reflexivity.
  unshelve eapply (EQ (l false)).
  exists (l true).
  match goal with |- p (Some ?ll) _ => replace ll with l; ss end.
  extensionality a. des_ifs.
Qed.

Theorem productive_ccurry_arg1 {C1 C2 C3}
    (f : cFun (C1 [*] C2) C3) p
    (PROD : productive p f) :
  forall x, productive (productivity_ccurry_arg1 p) (ccurry f x).
Proof.
  intros x n. eapply productive_at_ccurry_arg1. ss.
Qed.

Definition productivity_cuncurry_arg1 {C1 C2 C3}
  (p : Rel2 (level C2) (level C3)) :
    Rel2 (level (C1 [*] C2)) (level C3) :=
  fun m n => exists m' (EQm : m = Some m'), p (m' false) n /\ m' true = level_bot.

Theorem productive_at_cuncurry_arg1 {C1 C2 C3}
    (f : cFun C2 C3) p n
    (PROD : productive_at p n f) :
  productive_at (productivity_cuncurry_arg1 p) n (cuncurry (fun _ : <[ C1 ]> => f)).
Proof.
  ii. unfold cuncurry, cfst, csnd, productivity_cuncurry_arg1 in *.
  eapply PROD. i.
  destruct c1, c2. fold cttType in *. ss.
  unshelve epose proof (EQ (Some (fun a:bool => if a return (level (if a then C1 else C2)) then level_bot else m)) _).
  { eexists. exists eq_refl. eauto. }
  rewrite_eq_upto in H0. ss. des. auto.
Qed.

Theorem productive_cuncurry_arg1 {C1 C2 C3}
    (f : cFun C2 C3) p
    (PROD : productive p f) :
  productive (productivity_cuncurry_arg1 p) (cuncurry (fun _ : <[ C1 ]> => f)).
Proof.
  intro n. eapply productive_at_cuncurry_arg1. ss.
Qed.

Definition productivity_cuncurry {C1 C2 C3}
  (p : Rel2 (level C2) (level C3)) :
    Rel2 (level (C1 [*] C2)) (level C3) :=
  fun m n => exists m' (EQm : m = Some m'),
        (p (m' false) n /\ m' true = level_bot) \/
        (m' false = level_bot).

Theorem productive_at_cuncurry {C1 C2 C3}
    (f : <[ C1 ]> -> cFun C2 C3) p n
    (PROD : forall x, productive_at p n (f x)) :
  productive_at (productivity_cuncurry p) n (cuncurry f).
Proof.
  ii. unfold cuncurry, cfst, csnd, productivity_cuncurry in *.
  destruct c1, c2. fold cttType in *. ss.
  assert (EQfst : c = c1). {
    eapply full_eq_upto. i.
    unshelve epose proof (EQ (Some (fun a:bool => if a return level (if a then C1 else C2) then l else level_bot)) _) as EQ; ss. {
      eexists. exists eq_refl. right. reflexivity. }
    rewrite_eq_upto in EQ. ss. des. auto.
  }
  subst. eapply PROD. i.
  unshelve epose proof (EQ (Some (fun a:bool => if a return (level (if a then C1 else C2)) then level_bot else m)) _) as EQ; ss. {
    eexists. exists eq_refl. left; ss. }
  rewrite_eq_upto in EQ. ss. des. auto.
Qed.

Theorem productive_cuncurry {C1 C2 C3}
    (f : <[ C1 ]> -> cFun C2 C3) p
    (PROD : forall x, productive p (f x)) :
  productive (productivity_cuncurry p) (cuncurry f).
Proof.
  intro n. eapply productive_at_cuncurry. i. eapply (PROD x n).
Qed.

Definition ccommutator {C1 C2 : CTT} :
  cFun (C1 [*] C2) (C2 [*] C1) :=
  fun c => (snd c, fst c).

Lemma ccommutator_involutive {C1 C2 : CTT}
  (c : <[ C1 [*] C2 ]>) : ccommutator (ccommutator c) = c.
Proof.
  unfold ccommutator. destruct c; ss.
Qed.

Definition productivity_ccommutator {C1 C2 : CTT} :
    Rel2 (level (C1 [*] C2)) (level (C2 [*] C1)) :=
  fun m n => exists m' n' (EQm : m = Some m') (EQn : n = Some n'),
        (m' true) = (n' false) /\ (m' false) = (n' true).

Theorem productive_ccommutator {C1 C2 : CTT} :
  productive productivity_ccommutator (@ccommutator C1 C2).
Proof.
  ii. destruct n; ss. destruct c1, c2. fold @cttType in *.
  unfold ccommutator, productivity_ccommutator in *. ss. fold level in EQ.
  rewrite_eq_upto. ss.
  unshelve epose proof (EQ (Some (fun a : bool =>
        if a return (level (if a then C1 else C2)) then l false else l true)) _) as EQ.
  { do 2 eexists. do 2 exists eq_refl. ss. }
  rewrite_eq_upto in EQ. ss. des; ss.
Qed.

Definition cassociator {C1 C2 C3 : CTT} :
  cFun (C1 [*] C2 [*] C3) (C1 [*] (C2 [*] C3)) :=
  fun c => (fst (fst c), (snd (fst c), snd c)).
Definition cantiassociator {C1 C2 C3 : CTT} :
  cFun (C1 [*] (C2 [*] C3)) (C1 [*] C2 [*] C3) :=
  fun c => ((fst c, fst (snd c)), snd (snd c)).

Lemma cassociator_cantiassociator {C1 C2 C3 : CTT}
  (c : <[ C1 [*] C2 [*] C3 ]>) : cantiassociator (cassociator c) = c.
Proof.
  unfold cassociator, cantiassociator. destruct c. destruct c. ss.
Qed.
Lemma cantiassociator_cassociator {C1 C2 C3 : CTT}
  (c : <[ C1 [*] (C2 [*] C3) ]>) : cassociator (cantiassociator c) = c.
Proof.
  unfold cassociator, cantiassociator. destruct c. destruct c0. ss.
Qed.

Definition productivity_cassociator {C1 C2 C3} :
    Rel2 (level (C1 [*] C2 [*] C3)) (level (C1 [*] (C2 [*] C3))) :=
  fun m n => exists m' n' m12 (EQm : m = Some m') (EQn : n = Some n') (EQmt : m' true = Some m12),
    (exists n23 (EQnf : n' false = Some n23), (m12 true = n' true /\ m12 false = n23 true /\ m' false = n23 false)) \/
    (n' false = None /\ m12 true = n' true /\ m12 false = level_bot /\ m' false = level_bot).

Theorem productive_cassociator {C1 C2 C3 : CTT} :
  productive productivity_cassociator (@cassociator C1 C2 C3).
Proof.
  ii. destruct n; ss. destruct c1,c2. destruct c,c1. fold @cttType in *.
  unfold cassociator, productivity_cassociator in *. fold level in *. ss.
  rewrite_eq_upto. ss.
  split; [|rewrite_eq_upto; ss]; destruct (l false) eqn:Heq; fold level in *;
  try split; ss.
  - unshelve epose proof (EQ (Some (fun a : bool =>
      if a return (level (if a then C1 [*] C2 else C3))
      then Some (fun a : bool =>
        if a return (level (if a then C1 else C2)) then l true else l0 true)
      else l0 false)) _) as EQ; ss.
    { do 3 eexists. do 3 exists eq_refl. left. eexists. exists Heq. ss. }
    rewrite_eq_upto in EQ. ss. des. rewrite_eq_upto in EQ. ss. des. auto.
  - unshelve epose proof (EQ (Some (fun a : bool =>
      if a return (level (if a then C1 [*] C2 else C3))
      then Some (fun a : bool =>
        if a return (level (if a then C1 else C2)) then l true else level_bot)
      else level_bot)) _) as EQ; ss.
    { do 3 eexists. do 3 exists eq_refl. right. ss. }
    rewrite_eq_upto in EQ. ss. des. rewrite_eq_upto in EQ. ss. des. auto.
  - unshelve epose proof (EQ (Some (fun a : bool =>
    if a return (level (if a then C1 [*] C2 else C3))
    then Some (fun a : bool =>
      if a return (level (if a then C1 else C2)) then l true else l0 true)
    else l0 false)) _) as EQ; ss.
    { do 3 eexists. do 3 exists eq_refl. left. eexists. exists Heq. ss. }
    rewrite_eq_upto in EQ. ss. des. rewrite_eq_upto in EQ. ss. des. auto.
  - unshelve epose proof (EQ (Some (fun a : bool =>
    if a return (level (if a then C1 [*] C2 else C3))
    then Some (fun a : bool =>
      if a return (level (if a then C1 else C2)) then l true else l0 true)
    else l0 false)) _) as EQ; ss.
    { do 3 eexists. do 3 exists eq_refl. left. eexists. exists Heq. ss. }
    rewrite_eq_upto in EQ. ss. des. auto.
Qed.

Definition productivity_cantiassociator {C1 C2 C3} :
    Rel2 (level (C1 [*] (C2 [*] C3))) (level (C1 [*] C2 [*] C3)) :=
  fun m n => exists m' n' m23 (EQm : m = Some m') (EQn : n = Some n') (EQmf : m' false = Some m23),
    (exists n12 (EQnt : n' true = Some n12), (m' true = n12 true /\ m23 true = n12 false /\ m23 false = n' false)) \/
    (n' true = None /\ m23 false = n' false /\ m' true = level_bot /\ m23 true = level_bot).

Theorem productive_cantiassociator {C1 C2 C3 : CTT} :
  productive productivity_cantiassociator (@cantiassociator C1 C2 C3).
Proof.
  ii. destruct n; ss. destruct c1,c2. destruct c0,c2. fold @cttType in *.
  unfold cantiassociator, productivity_cantiassociator in *. fold level in *. ss.
  rewrite_eq_upto. ss.
  split; [rewrite_eq_upto; ss|]; destruct (l true) eqn:Heq; fold level in *;
  try split; ss.
  - unshelve epose proof (EQ (Some (fun a : bool =>
      if a return (level (if a then C1 else C2 [*] C3)) then l0 true
      else Some (fun a : bool =>
        if a return (level (if a then C2 else C3)) then l0 false else l false))) _) as EQ; ss.
    { do 3 eexists. do 3 exists eq_refl. left. eexists. exists Heq. ss. }
    rewrite_eq_upto in EQ. ss. des. auto.
  - unshelve epose proof (EQ (Some (fun a : bool =>
    if a return (level (if a then C1 else C2 [*] C3)) then l0 true
    else Some (fun a : bool =>
      if a return (level (if a then C2 else C3)) then l0 false else l false))) _) as EQ; ss.
    { do 3 eexists. do 3 exists eq_refl. left. eexists. exists Heq. ss. }
    rewrite_eq_upto in EQ. ss. des. rewrite_eq_upto in EQ0. ss. des. auto.
  - unshelve epose proof (EQ (Some (fun a : bool =>
      if a return (level (if a then C1 else C2 [*] C3)) then l0 true
      else Some (fun a : bool =>
        if a return (level (if a then C2 else C3)) then l0 false else l false))) _) as EQ; ss.
    { do 3 eexists. do 3 exists eq_refl. left. eexists. exists Heq. ss. }
    rewrite_eq_upto in EQ. ss. des. rewrite_eq_upto in EQ0. ss. des. auto.
  - unshelve epose proof (EQ (Some (fun a : bool =>
      if a return (level (if a then C1 else C2 [*] C3)) then level_bot
      else Some (fun a : bool =>
        if a return (level (if a then C2 else C3)) then level_bot else l false))) _) as EQ; ss.
    { do 3 eexists. do 3 exists eq_refl. right. ss. }
    rewrite_eq_upto in EQ. ss. des. rewrite_eq_upto in EQ0. ss. des. auto.
Qed.

Definition ccopair {C1 C2 : CTT} :
  <[ C1 [+] C2 ]> -> <[ C1 ]> + <[ C2 ]> :=
  id.
Definition fcopair {C1 C2 C4 : CTT}
  (f1 : cFun C1 C4)
  (f2 : cFun C2 C4) :
  cFun (C1 [+] C2) C4 :=
  fun x => copairing f1 f2 (ccopair x).
(* \oplus *)
Notation " f ⊕ g " := (fcopair f g)
  (at level 39, left associativity) : cocosym_scope.

Definition productivity_fcopair {C1 C2 C4}
  (p1 : Rel2 (level C1) (level C4)) (p2 : Rel2 (level C2) (level C4)) :
    Rel2 (level (C1 [+] C2)) (level C4) :=
  fun m n => is_effective n /\
    exists m' (EQm : m = Some m'),
        (p1 (m' true) n /\ m' false = level_bot) \/
        (p2 (m' false) n /\ m' true = level_bot) \/
        (m' true = level_bot /\ m' false = level_bot).
Notation "R1 <|> R2" := (productivity_fcopair R1 R2) (at level 54, left associativity) : coco_scope.

Theorem productive_at_fcopair {C1 C2 C4}
    (f1 : cFun C1 C4) (f2 : cFun C2 C4) p1 p2 n
    (PROD1 : productive_at p1 n f1)
    (PROD2 : productive_at p2 n f2) :
  productive_at (p1 <|> p2) n (fcopair f1 f2).
Proof.
  unfold fcopair, ccopair, copairing, id, productivity_fcopair. fold level.
  ii. destruct (classic (n <l= level_bot)).
  - eapply eq_upto_mon; eauto. apply eq_upto_level_bot.
  - des_ifs; fold @cttType in *.
    + eapply PROD1. i.
      eapply (EQ (Some (fun a : bool =>
          if a return (level (if a then C1 else C2)) then m else level_bot))).
      des_ifs. split.
      * apply (not_lord_bot_is_effective classic); auto.
      * eexists. exists eq_refl. left. ss.
    + unshelve epose proof (EQ (Some (fun a : bool =>
          if a return (level (if a then C1 else C2)) then level_bot else level_bot)) _) as EQ; [|inversion EQ].
      des_ifs. split.
      * apply (not_lord_bot_is_effective classic); auto.
      * eexists. exists eq_refl. right. right. ss.
    + unshelve epose proof (EQ (Some (fun a : bool =>
          if a return (level (if a then C1 else C2)) then level_bot else level_bot)) _) as EQ; [|inversion EQ].
      des_ifs. split.
      * apply (not_lord_bot_is_effective classic); auto.
      * eexists. exists eq_refl. right. right. ss.
    + eapply PROD2. i.
      eapply (EQ (Some (fun a : bool =>
          if a return (level (if a then C1 else C2)) then level_bot else m))).
      des_ifs. split.
      * apply(not_lord_bot_is_effective classic); auto.
      * eexists. exists eq_refl. right. left. ss.
Qed.

Theorem productive_fcopair {C1 C2 C4}
    (f1 : cFun C1 C4) (f2 : cFun C2 C4) p1 p2
    (PROD1 : productive p1 f1) (PROD2 : productive p2 f2) :
  productive (p1 <|> p2) (fcopair f1 f2).
Proof.
  intro n. eapply productive_at_fcopair; ss.
Qed.

Definition fcoproduct {C1 C2 C3 C4 : CTT}
  (f1 : cFun C1 C3)
  (f2 : cFun C2 C4) :
  cFun (C1 [+] C2) (C3 [+] C4) :=
  fun x => copairing (fun x' => inl (f1 x')) (fun x' => inr (f2 x')) (ccopair x).
(* \boxplus *)
Notation " f ⊞ g " := (fcoproduct f g)
  (at level 39, left associativity) : cocosym_scope.

Definition productivity_fcoproduct {C1 C2 C3 C4}
  (p1 : Rel2 (level C1) (level C3)) (p2 : Rel2 (level C2) (level C4)) :
    Rel2 (level (C1 [+] C2)) (level (C3 [+] C4)) :=
  fun m n => exists m' n' (EQm : m = Some m') (EQn : n = Some n'),
        (p1 (m' true) (n' true) /\ m' false = level_bot) \/
        (p2 (m' false) (n' false) /\ m' true = level_bot) \/
        (m' true = level_bot /\ m' false = level_bot).
Notation "R1 <+> R2" := (productivity_fcoproduct R1 R2) (at level 54, left associativity) : coco_scope.

Theorem productive_at_fcoproduct {C1 C2 D1 D2}
  (f1 : cFun C1 D1) (f2 : cFun C2 D2) p1 p2
  (n : forall b:bool, level (if b then D1 else D2))
  (PROD1 : productive_at p1 (n true) f1)
  (PROD2 : productive_at p2 (n false) f2) :
  productive_at (p1 <+> p2) (Some n) (fcoproduct f1 f2).
Proof.
  unfold productivity_fcoproduct, fcoproduct, ccopair, copairing, id. fold level.
  ii. rewrite_eq_upto. ss.
  destruct c1 as [c11|c12]; destruct c2 as [c21|c22].
  - eapply PROD1. i.
    eapply (EQ (Some (fun a: bool =>
      if a return (level (if a then C1 else C2)) then m else level_bot))).
    do 2 eexists. do 2 exists eq_refl. left. ss.
  - eapply (EQ (Some (fun a: bool =>
      if a return (level (if a then C1 else C2)) then level_bot else level_bot))).
    do 2 eexists. do 2 exists eq_refl. right. right. ss.
  - eapply (EQ (Some (fun a: bool =>
      if a return (level (if a then C1 else C2)) then level_bot else level_bot))).
    do 2 eexists. do 2 exists eq_refl. right. right. ss.
  - eapply PROD2. i.
    eapply (EQ (Some (fun a: bool =>
      if a return (level (if a then C1 else C2)) then level_bot else m))).
    do 2 eexists. do 2 exists eq_refl. right. left. ss.
Qed.

Theorem productive_fcoproduct {C1 C2 D1 D2}
  (f1 : cFun C1 D1) (f2 : cFun C2 D2) p1 p2
  (PROD1 : productive p1 f1) (PROD2 : productive p2 f2) :
  productive (p1 <+> p2) (fcoproduct f1 f2).
Proof.
  intro n. destruct n; ss.
  eapply productive_at_fcoproduct; ss.
Qed.

Definition cinl {C1 C2 : CTT} :
  cFun C1 (C1 [+] C2) :=
  inl.
Definition cinr {C1 C2 : CTT} :
  cFun C2 (C1 [+] C2) :=
  inr.
Lemma ccopair_simpl {C1 C2 C3 : CTT}
  (f : cFun (C1 [+] C2) C3)
  (c : <[ C1 [+] C2 ]>) :
  match (ccopair c) with
  | inl x' => f (cinl x')
  | inr x' => f (cinr x')
  end = f c.
Proof.
  destruct c; ss.
Qed.
Hint Rewrite @ccopair_simpl : cocorewrite.
Lemma ccopair_simpl' {C1 C2 C3 : CTT}
  (f : cFun (C1 [+] C2) C3)
  (c : <[ C1 [+] C2 ]>) :
  copairing (fun x' => f (cinl x')) (fun x' => f (cinr x')) (ccopair c) = f c.
Proof.
  destruct c; ss.
Qed.
Hint Rewrite @ccopair_simpl' : cocorewrite.

Definition productivity_cinl {C1 C2} : Rel2 (level C1) (level (C1 [+] C2)) :=
  fun m n => exists n' (EQn : n = Some n'), m = n' true.

Definition productivity_cinr {C1 C2} : Rel2 (level C2) (level (C1 [+] C2)) :=
  fun m n => exists n' (EQn : n = Some n'), m = n' false.

Theorem productive_cinl {C1 C2} :
  productive productivity_cinl (@cinl C1 C2).
Proof.
  ii. unfold productivity_cinl, cinl in *.
  destruct n; ss. eapply EQ. eexists. exists eq_refl. ss.
Qed.
Theorem productive_cinr {C1 C2} :
  productive productivity_cinr (@cinr C1 C2).
Proof.
  ii. unfold productivity_cinr, cinr in *.
  destruct n; ss. eapply EQ. eexists. exists eq_refl. ss.
Qed.

(* distributor *)
Definition cldistributor {C1 C2 C3 : CTT} :
  cFun (C1 [*] (C2 [+] C3)) (C1 [*] C2 [+] C1 [*] C3) :=
  fun c => match (csnd c) with | inl c2 => cinl (cpair (cfst c) c2) | inr c3 => cinr (cpair (cfst c) c3) end.
Definition clantidistributor {C1 C2 C3 : CTT} :
  cFun (C1 [*] C2 [+] C1 [*] C3) (C1 [*] (C2 [+] C3)) :=
  (* fun c => match c with | inl c12 => (cpair (cfst c12) (cinl (csnd c12))) | inr c13 => (cpair (cfst c13) (cinr (csnd c13))) end. *)
  fcopair (fproduct cid cinl) (fproduct cid cinr).
(* for crdistributor, use cldistributor + ccommutator manually. *)

Lemma cldistributor_clantidistributor {C1 C2 C3 : CTT}
  (c : <[ C1 [*] (C2 [+] C3) ]>) : clantidistributor (cldistributor c) = c.
Proof.
  unfold cldistributor, clantidistributor. destruct c. destruct c0; ss.
Qed.
Lemma clantidistributor_cldistributor {C1 C2 C3 : CTT}
  (c : <[ C1 [*] C2 [+] C1 [*] C3 ]>) : cldistributor (clantidistributor c) = c.
Proof.
  unfold cldistributor, clantidistributor. destruct c; destruct c; ss.
Qed.

Definition productivity_clantidistributor {C1 C2 C3 : CTT} :
  Rel2 (level (C1 [*] C2 [+] C1 [*] C3)) (level (C1 [*] (C2 [+] C3))) :=
  (productivity_cid <x> productivity_cinl) <|> (productivity_cid <x> productivity_cinr).

Lemma productive_clantidistributor {C1 C2 C3 : CTT} :
  productive productivity_clantidistributor (@clantidistributor C1 C2 C3).
Proof.
  unfold productivity_clantidistributor, clantidistributor.
  apply productive_fcopair; apply productive_fproduct; try apply productive_cid.
  - apply productive_cinl.
  - apply productive_cinr.
Qed.

Definition productivity_cldistributor {C1 C2 C3 : CTT} :
  Rel2 (level (C1 [*] (C2 [+] C3))) (level (C1 [*] C2 [+] C1 [*] C3)) :=
  fun m n =>
    exists m' n' mf (EQm : m = Some m') (EQn : n = Some n') (EQmf : m' false = Some mf),
      (n' true = None /\ n' false = None /\ m' true = level_bot /\ mf true = level_bot /\ mf false = level_bot) \/
      (exists nt (EQnt : n' true = Some nt), n' false = None /\ m' true = nt true /\ mf true = nt false /\ mf false = level_bot) \/
      (exists nf (EQnf : n' false = Some nf), n' true = None /\ m' true = nf true /\ mf true = level_bot /\ mf false = nf false) \/
      (exists nt nf (EQnt : n' true = Some nt) (EQnf : n' false = Some nf), (m' true = nt true \/ m' true = nf true) /\ mf true = nt false /\ mf false = nf false)
  .

Lemma productive_cldistributor {C1 C2 C3 : CTT} :
  productive productivity_cldistributor (@cldistributor C1 C2 C3).
Proof.
  unfold productivity_cldistributor, cldistributor, cfst, csnd, cinl, cinr, cpair.
  ii. fold level in *.
  rewrite_eq_upto. ss. destruct n; ss.
  destruct c1 as [c1 c23]; destruct c2 as [c1' c23'].
  (* destruct c23 as [c2|c3]; destruct c23' as [c2'|c3']; ss; fold @cttType. *)
  destruct (l true) eqn:Heql0; destruct (l false) eqn:Heql1.
  - unshelve epose proof (EQ (Some (fun a : bool =>
      if a return (level (if a then C1 else C2 [+] C3)) then l0 true
        else (Some (fun a' : bool => if a' return (level (if a' then _ else _))
          then l0 false else l1 false)
          ))) _) as EQ1.
    { do 3 eexists. do 3 exists eq_refl. do 3 right.
      do 2 eexists. exists Heql0, Heql1. splits; ss. eauto.
    }
    unshelve epose proof (EQ (Some (fun a : bool =>
      if a return (level (if a then C1 else C2 [+] C3)) then l1 true
        else (Some (fun a' : bool => if a' return (level (if a' then _ else _))
          then l0 false else l1 false)
          ))) _) as EQ.
    { do 3 eexists. do 3 exists eq_refl. do 3 right.
      do 2 eexists. exists Heql0, Heql1. splits; ss. eauto.
    }
    rewrite_eq_upto in EQ. rewrite_eq_upto in EQ1. ss.
    des_ifs; des; ss.
  - unshelve epose proof (EQ (Some (fun a : bool =>
      if a return (level (if a then C1 else C2 [+] C3)) then l0 true
        else (Some (fun a' : bool => if a' return (level (if a' then _ else _))
          then l0 false else level_bot)
          ))) _) as EQ.
    { do 3 eexists. do 3 exists eq_refl. right. left.
      eexists. exists Heql0. ss.
    }
    rewrite_eq_upto in EQ. ss.
    des_ifs; des; ss.
  - unshelve epose proof (EQ (Some (fun a : bool =>
      if a return (level (if a then C1 else C2 [+] C3)) then l0 true
        else (Some (fun a' : bool => if a' return (level (if a' then _ else _))
          then level_bot else l0 false)
          ))) _) as EQ.
    { do 3 eexists. do 3 exists eq_refl. do 2 right. left.
      eexists. exists Heql1. ss.
    }
    rewrite_eq_upto in EQ. ss.
    des_ifs; des; ss.
  - unshelve epose proof (EQ (Some (fun a : bool =>
      if a return (level (if a then C1 else C2 [+] C3)) then level_bot
        else (Some (fun a' : bool => if a' return (level (if a' then _ else _))
          then level_bot else level_bot)
          ))) _) as EQ.
    { do 3 eexists. do 3 exists eq_refl. left.
      splits; ss.
    }
    rewrite_eq_upto in EQ. ss.
    des_ifs; des; ss.
Qed.


(* new expn *)
Definition ceapp {A : Type} {C : CTT} : cFun ((A [->] C) [*] [[A]]) C :=
  fun fx => (fst fx) (snd fx).

Definition productivity_eapp {A : Type} {C : CTT} :
    Rel2 (level ((A [->] C) [*] [[A]])) (level C) :=
  fun m n => exists m' mt mf (EQm : m = Some m') (EQmt : m' true = Some mt) (EQmf : m' false = Some mf),
    mt tt = n.

Lemma productive_eapp {A : Type} {C : CTT} :
  productive productivity_eapp (@ceapp A C).
Proof.
  unfold ceapp, productivity_eapp. fold level.
  ii. destruct c1 as [c11 c12]. destruct c2 as [c21 c22]. fold @cttType in *.
  unshelve epose proof (EQ (Some (fun b:bool => if b return level (if b then A [->] C else [[A]]) then Some (fun _ => n) else level_each 0)) _) as EQ.
  - do 3 eexists. do 3 exists eq_refl. reflexivity.
  - ss. rewrite_eq_upto in EQ. ss. des.
    rewrite_eq_upto in EQ0. ss. subst.
    rewrite_eq_upto in EQ. ss.
Qed.

Definition cgeapp {A1 A2 : Type} {C : CTT} (g : A1 -> A2) :
    cFun ((A2 [->] C) [*] [[A1]]) C :=
  fun fx => (fst fx) (g (snd fx)).

Definition productivity_eself {A1 A2 : Type} {C : CTT} :
    Rel2 (level ((A2 [->] C) [*] [[A1]])) (level C) :=
  fun m n => exists m' mt mf (EQm : m = Some m') (EQmt : m' true = Some mt) (EQmf : m' false = Some mf),
    mt tt = n.

Lemma productive_eself {A1 A2 : Type} {C : CTT} (g : cFun [[A1]] [[A2]]) :
  productive productivity_eself (@cgeapp A1 A2 C g).
Proof.
  unfold cgeapp, productivity_eself. fold level.
  ii. destruct c1 as [c11 c12]. destruct c2 as [c21 c22]. fold @cttType in *.
  unshelve epose proof (EQ (Some (fun b:bool => if b return level (if b then A2 [->] C else [[A1]]) then Some (fun _ => n) else level_each 0)) _) as EQ.
  - do 3 eexists. do 3 exists eq_refl. reflexivity.
  - ss. rewrite_eq_upto in EQ. ss. des.
    rewrite_eq_upto in EQ0. ss. subst.
    rewrite_eq_upto in EQ. ss.
Qed.

Definition cecurry {A : Type} {C1 C2 : CTT} (f : cFun (C1 [*] A) C2) :
    cFun C1 (A [->] C2) :=
  fun x a => f (x, a).

Definition productivity_ecurry {A : Type} {C1 C2 : CTT} (p : Rel2 (level (C1 [*] A)) (level C2)) :
  Rel2 (level C1) (level (A [->] C2)) :=
  fun m n => exists n' (EQn : n = Some n'),
    exists ma,
    p (Some (fun b:bool => if b return level (if b then C1 else A) then m else ma)) (n' tt).

Lemma productive_at_ecurry {A : Type} {C1 C2 : CTT} (f : cFun (C1 [*] A) C2) p n
  (PROD : productive_at p (n tt) f) :
  productive_at (productivity_ecurry p) (Some n) (cecurry f).
Proof.
  unfold cecurry, productivity_ecurry. ii. fold level in *.
  rewrite_eq_upto. ss. i.
  eapply PROD. i.
  destruct m; ss. rewrite_eq_upto. ss. split; try reflexivity.
  eapply (EQ (l true)).
  eexists. exists eq_refl. eexists.
  match goal with |- p (Some ?x) _ => replace x with l; ss end.
  extensionality b; des_ifs.
Qed.

Lemma productive_ecurry {A : Type} {C1 C2 : CTT} (f : cFun (C1 [*] A) C2) p
  (PROD : productive p f) :
  productive (productivity_ecurry p) (cecurry f).
Proof.
  intro n; destruct n; ss.
  eapply productive_at_ecurry; ss.
Qed.

Definition cgecurry {A : Type} {C1 C2 : CTT} (f : cFun (A [*] (C1 [*] A)) C2) :
  cFun C1 (A [->] C2) :=
  fun x a => f (a, (x, a)).

Definition productivity_cgecurry {A : Type} {C1 C2 : CTT}
  (p : Rel2 (level (A [*] (C1 [*] A))) (level C2)) :
  Rel2 (level C1) (level (A [->] C2)) :=
  fun m n => exists n' (EQn : n = Some n'), exists ma ma',
    p (Some (fun b:bool => if b return level (if b then A else C1 [*] [[A]]) then ma' else Some (fun b:bool => if b return level (if b then C1 else A) then m else ma))) (n' tt).

Lemma productive_at_cgecurry {A : Type} {C1 C2 : CTT} (f : cFun (A [*] (C1 [*] A)) C2) p n
  (PROD : productive_at p (n tt) f) :
  productive_at (productivity_cgecurry p) (Some n) (cgecurry f).
Proof.
  unfold cgecurry, productivity_cgecurry. ii. fold level in *.
  rewrite_eq_upto. ss. i.
  eapply PROD. i.
  destruct m; ss. rewrite_eq_upto. ss. split; try reflexivity.
  rewrite_eq_upto. ss. des_ifs. split; ss; try reflexivity.
  eapply (EQ (l0 true)).
  eexists. exists eq_refl. do 2 eexists.
  match goal with |- p (Some ?x) _ => replace x with l end; eauto.
  extensionality b. des_ifs. rewrite Heq. f_equal. extensionality b. des_ifs.
Qed.

Lemma productive_cgecurry {A : Type} {C1 C2 : CTT} (f : cFun (A [*] (C1 [*] A)) C2) p
  (PROD : productive p f) :
  productive (productivity_cgecurry p) (cgecurry f).
Proof.
  intro n. destruct n; ss.
  eapply productive_at_cgecurry. ss.
Qed.

Definition cstrType_lift {A : Type}
  (a : A) : <[ [[ A ]] ]> :=
  a.
Notation "↑ x" := (cstrType_lift x) (at level 0) : cocosym_scope.
Definition cstrType_lower {A : Type}
  (a : <[ [[ A ]] ]>) : A :=
  a.
Notation "↓ x" := (cstrType_lower x) (at level 0) : cocosym_scope.
Definition cstrType_fundomlift {A1 A2 : Type}
  (f : A1 -> A2) : <[[ A1 ]]> -> A2 :=
  f.
Notation "⇖ f" := (cstrType_fundomlift f) (at level 0) : cocosym_scope.
Definition cstrType_fundomlower {A1 A2 : Type}
  (f : <[[ A1 ]]> -> A2) : A1 -> A2 :=
  f.
Notation "⇙ f" := (cstrType_fundomlower f) (at level 0) : cocosym_scope.
Definition cstrType_funcodomlift {A1 A2 : Type}
  (f : A1 -> A2) : A1 -> <[[ A2 ]]> :=
  f.
(* Notation "⇖ f" := (cstrType_fundomlift f) (at level 0) : cocosym_scope. *)
Definition cstrType_funcodomlower {A1 A2 : Type}
  (f : A1 -> <[[ A2 ]]>) : A1 -> A2 :=
  f.
(* Notation "⇙ f" := (cstrType_fundomlower f) (at level 0) : cocosym_scope. *)

Lemma productive_cstrType_funcodomlift {C A2} f :
  productive (fun n m => is_effective m) (@cstrType_funcodomlift <[C]> A2 f).
Proof.
  ii. destruct (classic (n <l= level_bot)).
  { eapply eq_upto_mon; eauto. apply eq_upto_level_bot. }
  enough (c1 = c2). {
    subst. reflexivity. }
  eapply full_eq_upto. i. apply EQ.
  apply (not_lord_bot_is_effective classic); auto.
Qed.

Lemma productive_composition_std_unif {C1 C2 C3 : CTT} : forall
  (f1 : cFun C1 C2) (f2 : cFun C2 C3) n1 n2
  (PROD1 : productive (uniformP (consume n1)) f1)
  (PROD2 : productive (uniformP (consume n2)) f2),
  productive (uniformP (consume (n1+n2))) (f2 ⊚ f1).
Proof.
  i. eapply uniformP_G'H; swap 1 2.
  eapply uniformP_HG' in PROD1. eapply uniformP_HG' in PROD2. all: try eapply consume_monotone.
  ii. destruct (classic (n <l= level_bot)).
  { eapply eq_upto_mon; eauto. apply eq_upto_level_bot. }
  apply PROD2. i.
  apply PROD1. i.
  apply EQ.
  unfold uniformP_G' in *. splits; ss.
  - des. i. replace (l + (n1 + n2)) with (l + n2 + n1) by nia. auto.
  - i. specialize (H2 1). clarify.
  - i. hexploit (H2 (S max) (S max+(n1+n2))); ss. i. nia.
Qed.

Lemma productive_composition_produce0 {C1 C2 C3 : CTT} : forall
  (f1 : cFun C1 C2) (f2 : cFun C2 C3)
  (PROD1 : productive (uniformP produce0) f1)
  (PROD2 : productive (uniformP produce0) f2),
  productive (uniformP produce0) (f2 ⊚ f1).
Proof.
  i. rewrite produce0_eq' in *. replace 0 with (0+0) by nia. eapply productive_composition_std_unif; ss.
Qed.

Close Scope cocosym_scope. 