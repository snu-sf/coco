Require Import general_def JMeqfacts.
Require Import dbscope spe cointype.
Require Import spbase.
From Paco Require Import paco.
Require Import sflib.
(* Axioms *)
From Coq Require Import FunctionalExtensionality JMeq Eqdep.

Open Scope coco_scope.

Section Coalgebra.

(* Show that 'coin C' is the final coalgebra with respect to the functor F (C.(speF)) *)

Variable C : SPE.
Variable X : C.(speI) -> Type.
Variable c_alpha : forall i, X i -> C.(speF) X i.
(* Now, <X, c_alpha> is an F-coalgebra. *)

CoFixpoint coalg_morphism : (forall i, X i -> <[ C | i ]>) :=
  fun i x =>
  match (F_to_Ctn (c_alpha i x)) with
  | node a f => ccons (node a (fun j y => coalg_morphism j (f j y)))
  end.

Definition c_alpha_morphism (self : (forall i, X i -> <[ C | i ]>)) i (x : X i) : <[ C | i ]> :=
  coin_fold ((C.(speSPF) i).(Fn).(Fnt).(map) self (c_alpha i x)).
Lemma c_alpha_morphism_fix : c_alpha_morphism coalg_morphism = coalg_morphism.
Proof.
  extensionality i. extensionality x. unfold c_alpha_morphism.
  assert (coalg_morphism i x =
    match F_to_Ctn (c_alpha i x) with
    | node a f => ccons (node a (fun j y => coalg_morphism j (f j y)))
    end).
  { apply cancel_cdes. ss. }
  rewrite H. clear H.
  des_ifs.
  symmetry. apply coin_unfold_fold_transf. apply cdes_coin_unfold_transf. ss.
  unfold F_to_Ctn in *. mcom.
  pose proof (f_equal node_to_ex Heq) as H. rewrite ex_node_ex in H. rewrite H. reflexivity.
Qed.
Lemma c_alpha_morphism_unique_fix : unique_fx c_alpha_morphism.
Proof.
  ii. extensionality i. extensionality x.
  bisim_eq. depgen i. pcofix CIH; i.
  rewrite <- fx1. rewrite <- fx2. unfold c_alpha_morphism. pfold. econs. do 2 rewrite coin_unfold_fold. econs.
  rj2. mcom. econs. i. right. auto.
Qed.

(*
For coalgebra morphism from <X, c_alpha> to <coin C, coin_unfold>, the following diagram should commute.
Commutative Diagram:
X -------c_alpha------> (C.(speF)) X
|                     |
|                     |
coalg_morphism        map coalg_morphism
|                     |
v                     v
coin C ---coin_unfold---> (C.(speF)) (coin C)
*)

Definition c_diag_commute (mrph : forall i, X i -> <[ C | i ]>) : Prop :=
  forall i (x: X i), spemap i _ _ mrph (c_alpha i x) = coin_unfold (mrph i x).

Definition is_final_coalgebra_morphism (cmrph : forall i, X i -> <[ C | i ]>) : Prop :=
  c_diag_commute cmrph /\ forall (mrph: forall i, X i -> <[ C | i ]>), c_diag_commute mrph -> mrph = cmrph.

Lemma c_alpha_morphism_fix_c_diag_commute1 : forall (mrph: forall i, X i -> <[ C | i ]>),
  c_alpha_morphism mrph = mrph -> c_diag_commute mrph.
Proof.
  i. unfold c_alpha_morphism, c_diag_commute in *.
  i. unfold spemap.
  rewrite <-(equal_f_dep H i). rewrite coin_unfold_fold. ss.
Qed.

Lemma c_alpha_morphism_fix_c_diag_commute2 : forall (mrph: forall i, X i -> <[ C | i ]>),
  c_diag_commute mrph -> c_alpha_morphism mrph = mrph.
Proof.
  i. unfold c_alpha_morphism, c_diag_commute in *.
  extensionality i. extensionality x.
  symmetry. apply coin_unfold_fold_transf. rewrite <- H. ss.
Qed.

Theorem c_alpha_morphism_fix_c_diag_commute: forall (mrph: forall i, X i -> <[ C | i ]>),
  c_alpha_morphism mrph = mrph <-> c_diag_commute mrph.
Proof.
  split; [apply c_alpha_morphism_fix_c_diag_commute1 | apply c_alpha_morphism_fix_c_diag_commute2].
Qed.

(* The existence of coalgebra morphism *)
Theorem coalg_morhpism_c_diag_commutes : c_diag_commute coalg_morphism.
Proof.
  apply c_alpha_morphism_fix_c_diag_commute; apply c_alpha_morphism_fix.
Qed.

Lemma c_alpha_morphism_fixpoint_unique: forall (mrph: forall i, X i -> <[ C | i ]>), c_alpha_morphism mrph = mrph -> mrph = coalg_morphism.
Proof.
  i. apply c_alpha_morphism_unique_fix; auto.
  apply c_alpha_morphism_fix.
Qed.

(* The uniqueness of coalgebra morphism *)
Theorem coalg_morphism_unique : forall (mrph: forall i, X i -> <[ C | i ]>), c_diag_commute mrph -> mrph = coalg_morphism.
Proof.
  i. apply c_alpha_morphism_fixpoint_unique. apply c_alpha_morphism_fix_c_diag_commute; auto.
Qed.

(* Hence, <coin SPF, coin_unfold> is indeed the F-final coalgebra. *)
Theorem is_final_coalgebra_morphism_coalgebra_morphism : is_final_coalgebra_morphism coalg_morphism.
Proof.
  split; [apply coalg_morhpism_c_diag_commutes | apply coalg_morphism_unique].
Qed.

(* For easy use *)
Definition c_is_fixpoint (mrph : forall i, X i -> <[ C | i ]>) : Prop :=
  forall i (x: X i), mrph i x = coin_fold ((spemap i _ _ mrph) (c_alpha i x)).
Lemma c_is_fixpoint_iff_diag_commute (mrph : forall i, X i -> <[ C | i ]>) :
  c_diag_commute mrph <-> c_is_fixpoint mrph.
Proof.
  unfold c_is_fixpoint, c_diag_commute.
  split; i.
  - apply coin_unfold_fold_transf. ss.
  - symmetry. apply coin_unfold_fold_transf. ss.
Qed.
Theorem coalg_morphism_c_is_fixpoint : c_is_fixpoint coalg_morphism.
Proof.
  apply c_is_fixpoint_iff_diag_commute. apply coalg_morhpism_c_diag_commutes.
Qed.

End Coalgebra.

(* About isomorphic coin *)

Program Definition coin_isomorphic {I : Type}
  (F1 F2 : (I -> Type) -> I -> Type)
  (SPF1 : forall i, SPFunctor (fun x => F1 x i)) (SPF2 : forall i, SPFunctor (fun x => F2 x i))
  (EQVs : forall i, eqv (SPF1 i).(shape) (SPF2 i).(shape))
  (EQVd : forall i s s' (REL : s' = (EQVs i).(fn1) s) u, eqv ((SPF1 i).(degree) s u) ((SPF2 i).(degree) s' u)) :
  forall i, eqv (coin (build_SPE _ F1 SPF1) i) (coin (build_SPE _ F2 SPF2) i) :=
  fun i => Eqv _ _ _ _.
Next Obligation.
  depgen i. apply (@coalg_morphism (build_SPE _ F2 SPF2)).
  intros i X. apply (SPF2 i).(ISO).(NTinv).
  destruct ((SPF1 i).(ISO).(Tr).(NT) (coin_unfold X)) as [s f].
  eapply (existT _ ((EQVs i).(fn1) s)).
  exact (fun i0 X0 => f i0 ((EQVd i s ((EQVs i).(fn1) s) eq_refl i0).(fn2) X0)).
Defined.
Next Obligation.
  depgen i. apply (@coalg_morphism (build_SPE _ F1 SPF1)).
  intros i X. apply (SPF1 i).(ISO).(NTinv).
  destruct ((SPF2 i).(ISO).(Tr).(NT) (coin_unfold X)) as [s f].
  eapply (existT _ ((EQVs i).(fn2) s)).
  exact (fun i0 X0 => f i0 ((EQVd i ((EQVs i).(fn2) s) s (eq_sym ((EQVs i).(bij2) s)) i0).(fn1) X0)).
Defined.
Next Obligation.
  unfold coin_isomorphic_obligation_1, coin_isomorphic_obligation_2. ss.
  bisim_eq. depgen i. pcofix CIH; i.
  pfold. econs.
  rewrite <-(coalg_morhpism_c_diag_commutes (build_SPE _ F1 SPF1)).
  rewrite <-(coalg_morhpism_c_diag_commutes (build_SPE _ F2 SPF2)).
  unfold c_diag_commute, spemap.
  econs.
  remember (coin_unfold a) as s. clear Heqs.
  remember (NT Tr s) as y.
  mcom. bj2. rj2. mcom. bj2.
  destruct y. ss. unfold sigTimply. ss.
  remember (NT Tr s) as y.
  destruct y.
  assert (x0 = (EQVs i).(fn2) ((EQVs i).(fn1) x)) as EQ. {
    rewrite (EQVs i).(bij1). depdes Heqy. ss. }
  subst. econs. i. right.
  specialize (CIH i0).
  enough (c0 i0 p =
    c i0
    (fn2 (EQVd i x (fn1 (EQVs i) x) eq_refl i0)
    (fn1
    (EQVd i (fn2 (EQVs i) (fn1 (EQVs i) x)) (fn1 (EQVs i) x)
    (eq_sym (bij2 (EQVs i) (fn1 (EQVs i) x))) i0) p))
  ) as G. {
    rewrite G. ss. }
  assert (JMeq (c0 i0) (c i0)) as H0. {
    unshelve eapply (jmeq_equal_f_simple _ _ _ c0 c).
    - i. rewrite (EQVs i).(bij1). ss.
    - apply eq_jmeq in Heqy. symmetry.
      apply (projT2_existT_simp_JMeq _ _ _ _ _ _ Heqy). }
  jm2eq. unshelve eapply (jmeq_equal_f _ _ _ _ _ _ _ _ H0).
  - rewrite (EQVs i).(bij1). reflexivity.
  - i. simpl. reflexivity.
  - clear CIH Heqy Heqy0 H0 c0 c s a r.
    remember (eq_sym (bij2 (EQVs i) (fn1 (EQVs i) x))) as e. clear Heqe.
    remember (fn2 (EQVs i) (fn1 (EQVs i) x)) as s. clear Heqs.
    assert (x = s). {
      rewrite <- ((EQVs i).(bij1) x). rewrite e. apply bij1. }
    subst. assert (e = eq_refl) by apply UIP. subst.
    rewrite bij1. ss.
Qed.
Next Obligation.
  unfold coin_isomorphic_obligation_1, coin_isomorphic_obligation_2. ss.
  bisim_eq. depgen i. pcofix CIH; i.
  pfold. econs.
  rewrite <-(coalg_morhpism_c_diag_commutes (build_SPE _ F2 SPF2)).
  rewrite <-(coalg_morhpism_c_diag_commutes (build_SPE _ F1 SPF1)).
  unfold c_diag_commute, spemap.
  econs.
  remember (coin_unfold b) as s. clear Heqs.
  remember (NT Tr s) as y.
  mcom. bj2. rj2. mcom. bj2.
  destruct y. ss. unfold sigTimply. ss.
  remember (NT Tr s) as y.
  destruct y.
  assert (x0 = (EQVs i).(fn1) ((EQVs i).(fn2) x)). {
    rewrite (EQVs i).(bij2). depdes Heqy. ss. }
  subst. econs. i. right.
  specialize (CIH i0).
  enough (c0 i0 p =
    c i0
    (fn1 (EQVd i (fn2 (EQVs i) x) x (eq_sym (bij2 (EQVs i) x)) i0)
    (fn2 (EQVd i (fn2 (EQVs i) x) (fn1 (EQVs i) (fn2 (EQVs i) x)) eq_refl i0)
    p))
  ) as G. {
    rewrite G. ss. }
  assert (JMeq (c0 i0) (c i0)) as H0. {
    unshelve eapply (jmeq_equal_f_simple _ _ _ c0 c).
    - i. rewrite (EQVs i).(bij2). ss.
    - apply eq_jmeq in Heqy. symmetry.
      apply (projT2_existT_simp_JMeq _ _ _ _ _ _ Heqy). }
  jm2eq. unshelve eapply (jmeq_equal_f _ _ _ _ _ _ _ _ H0).
  - rewrite (EQVs i).(bij2). reflexivity.
  - i. simpl. reflexivity.
  - clear CIH Heqy Heqy0 H0 c0 c s b r.
    remember (eq_sym (bij2 (EQVs i) x)) as e. clear Heqe.
    remember (fn2 (EQVs i) x) as s. clear Heqs. subst.
    rewrite bij2. ss.
Qed.

Close Scope coco_scope.
(* Global Opaque coalg_morphism. *)