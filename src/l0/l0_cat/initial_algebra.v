Require Import general_def.
Require Import dbscope spe indttype.
Require Import spbase.
Require Import sflib.
(* Axioms *)
From Coq Require Import FunctionalExtensionality.

Open Scope coco_scope.

Section Algebra.

(* Show that 'indt C' is the initial algebra with respect to the functor F (C.(speF)) *)

Variable C : SPE.
Variable X : C.(speI) -> Type.
Variable i_alpha : forall i, C.(speF) X i -> X i.
(* Now, <X, i_alpha> is an F-algebra. *)

Fixpoint alg_morphism i (x : <<[ C | i ]>>) : X i :=
  match (ides x) with
  | node a f => i_alpha _ (Ctn_to_F (node a (fun j y => alg_morphism j (f j y))))
  end.
Lemma alg_morphism_help i a f :
  alg_morphism i (icons (node a f)) = i_alpha _ (Ctn_to_F (node a (fun j y => alg_morphism j (f j y)))).
Proof.
  ss.
Qed.
Definition i_alpha_morphism (self : (forall i, <<[ C | i ]>> -> X i)) i (x : <<[ C | i ]>>) : X i :=
  i_alpha i ((C.(speSPF) i).(Fn).(Fnt).(map) self (indt_unfold x)).
Lemma i_alpha_morphism_fix : i_alpha_morphism alg_morphism = alg_morphism.
Proof.
  extensionality i. extensionality x. unfold i_alpha_morphism.
  destruct x. destruct ides. rewrite alg_morphism_help. f_equal.
  match goal with
  | |- ?x = _ =>
    rewrite <- (F_Ctn_F x)
  end.
  f_equal. unfold F_to_Ctn, indt_unfold, Ctn_to_F. ss. mcom. bj2. ss.
Qed.
Lemma i_alpha_morphism_unique_fix : unique_fx i_alpha_morphism.
Proof.
  ii. extensionality i. extensionality x.
  eapply (indt_ind2 C (fun i c => a1 i c = a2 i c)).
  i. rewrite <- fx1. rewrite <- fx2. unfold i_alpha_morphism. f_equal.
  unfold indt_unfold, Ctn_to_F. ss.
  do 2 rewrite <- MAP_COMMUTE_R. f_equal. ss. unfold sigTimply. ss. f_equal.
  extensionality i1. extensionality p. ss.
Qed.

(*
For algebra morphism from <indt C, indt_fold> to <X, i_alpha>, the following diagram should commute.
Commutative Diagram:
(C.(speF)) (indt C) ---indt_fold---> indt C
|                               |
|                               |
map alg_morphism                alg_morphism
|                               |
v                               v
(C.(speF)) X -------i_alpha------> X
*)

Definition i_diag_commute (mrph : forall i, <<[ C | i ]>> -> X i) : Prop :=
  forall i (x: C.(speF) (indt C) i), i_alpha i (spemap i _ _ mrph x) = mrph i (indt_fold x).

Definition is_initial_algebra_morphism (cmrph : forall i, <<[ C | i ]>> -> X i) : Prop :=
  i_diag_commute cmrph /\ forall (mrph: forall i, <<[ C | i ]>> -> X i), i_diag_commute mrph -> mrph = cmrph.

Lemma i_alpha_morphism_fix_i_diag_commute1 : forall (mrph: forall i, <<[ C | i ]>> -> X i),
  i_alpha_morphism mrph = mrph -> i_diag_commute mrph.
Proof.
  i. unfold i_alpha_morphism, i_diag_commute in *.
  i. unfold spemap.
  rewrite <-(equal_f_dep H i).
  rewrite indt_unfold_fold. reflexivity.
Qed.

Lemma i_alpha_morphism_fix_i_diag_commute2 : forall (mrph: forall i, <<[ C | i ]>> -> X i),
  i_diag_commute mrph -> i_alpha_morphism mrph = mrph.
Proof.
  i. unfold i_alpha_morphism, i_diag_commute in *.
  extensionality i. extensionality x.
  specialize (H i (indt_unfold x)). unfold spemap in H.
  rewrite H. rewrite indt_fold_unfold. ss.
Qed.

Theorem i_alpha_morphism_fix_i_diag_commute: forall (mrph: forall i, <<[ C | i ]>> -> X i),
  i_alpha_morphism mrph = mrph <-> i_diag_commute mrph.
Proof.
  split; [apply i_alpha_morphism_fix_i_diag_commute1 | apply i_alpha_morphism_fix_i_diag_commute2].
Qed.

(* The existence of coalgebra morphism *)
Theorem alg_morhpism_i_diag_commutes : i_diag_commute alg_morphism.
Proof.
  apply i_alpha_morphism_fix_i_diag_commute. apply i_alpha_morphism_fix.
Qed.

Lemma i_alpha_morphism_fixpoint_unique: forall (mrph: forall i, <<[ C | i ]>> -> X i), i_alpha_morphism mrph = mrph -> mrph = alg_morphism.
Proof.
  i. apply i_alpha_morphism_unique_fix; auto. apply i_alpha_morphism_fix.
Qed.

(* The uniqueness of coalgebra morphism *)
Theorem alg_morphism_unique : forall (mrph: forall i, <<[ C | i ]>> -> X i), i_diag_commute mrph -> mrph = alg_morphism.
Proof.
  i. apply i_alpha_morphism_fixpoint_unique. apply i_alpha_morphism_fix_i_diag_commute; auto.
Qed.

(* Hence, <indt SPF, indt_fold> is indeed the F-initial algebra. *)
Theorem is_initial_algebra_morphism_coalgebra_morphism : is_initial_algebra_morphism alg_morphism.
Proof.
  split; [apply alg_morhpism_i_diag_commutes | apply alg_morphism_unique].
Qed.

(* For easy use *)
Definition i_is_fixpoint (mrph : forall i, <<[ C | i ]>> -> X i) : Prop :=
  forall i (x: <<[ C | i ]>>), mrph i x = i_alpha i ((spemap i _ _ mrph) (indt_unfold x)).
Lemma i_is_fixpoint_iff_diag_commute (mrph : forall i, <<[ C | i ]>> -> X i) :
  i_diag_commute mrph <-> i_is_fixpoint mrph.
Proof.
  unfold i_is_fixpoint,i_diag_commute.
  split; i.
  - rewrite <- (indt_fold_unfold x) at 1. ss.
  - rewrite <- (indt_unfold_fold x) at 1. ss.
Qed.
Theorem alg_morphism_i_is_fixpoint : i_is_fixpoint alg_morphism.
Proof.
  apply i_is_fixpoint_iff_diag_commute. apply alg_morhpism_i_diag_commutes.
Qed.

End Algebra.

Inductive indt_aux (C : SPE) :
  C.(speI) -> Type :=
  | iacons (i : C.(speI)) (a: (@shape _ _ (C.(speSPF) i)))
    (chl: forall (j: C.(speI)), (@degree _ _ (C.(speSPF) i) a j) -> indt_aux C j) :
  indt_aux C i
.
Arguments iacons {C}.
Fixpoint ctto1 {C : SPE} i (x : indt_aux C i) : indt C i :=
  match x with
  | iacons _ a chl => icons (node a (fun j d => ctto1 _ (chl j d)))
  end.
Fixpoint ctto2 {C : SPE} i (x : indt C i) : indt_aux C i :=
  match x with
  | icons (node a chl) => iacons _ a (fun j d => ctto2 _ (chl j d))
  end.
Lemma ctto_bij1 {C : SPE} i (x : indt_aux C i) : ctto2 _ (ctto1 _ x) = x.
Proof.
  induction x.
  ss. f_equal. extensionality j. extensionality d. ss.
Qed.
Lemma ctto_bij2 {C : SPE} i (x : indt C i) : ctto1 _ (ctto2 _ x) = x.
Proof.
  depgen i. fix IH 2.
  i. destruct x. destruct ides. simpl.
  do 2 f_equal. extensionality j. extensionality d. auto.
Qed.
Lemma indt_ind_new {C : SPE} : forall (P : forall c : speI C, indt C c -> Prop),
  (forall (i : speI C) (a : shape) (chl : forall j : speI C, degree a j -> indt C j),
    (forall (j : speI C) (d : degree a j), P j (chl j d)) -> P i (icons (node a chl))) ->
  forall (c : speI C) (i : indt C c), P c i.
Proof.
  i. remember (ctto2 _ i) as i0.
  assert (ctto1 _ i0 = i). { subst. apply ctto_bij2. }
  clear Heqi0. subst.
  induction i0. ss. auto.
Qed.
Lemma indt_rec_new {C : SPE} : forall (P : forall c : speI C, indt C c -> Set),
  (forall (i : speI C) (a : shape) (chl : forall j : speI C, degree a j -> indt C j),
    (forall (j : speI C) (d : degree a j), P j (chl j d)) -> P i (icons (node a chl))) ->
  forall (c : speI C) (i : indt C c), P c i.
Proof.
  i. remember (ctto2 _ i).
  assert (ctto1 _ i0 = i). { subst. apply ctto_bij2. }
  clear Heqi0. subst.
  induction i0. ss. auto.
Qed.
Lemma indt_rect_new_help {C : SPE} : forall (P : forall c : speI C, indt C c -> Type),
  (forall (i : speI C) (a : shape) (chl : forall j : speI C, degree a j -> indt C j),
    (forall (j : speI C) (d : degree a j), P j (chl j d)) -> P i (icons (node a chl))) ->
  forall (c : speI C) (i0 : indt_aux C c), P c (ctto1 _ i0).
Proof.
  i. induction i0. ss. auto.
Defined.
Lemma indt_rect_new {C : SPE} : forall (P : forall c : speI C, indt C c -> Type),
  (forall (i : speI C) (a : shape) (chl : forall j : speI C, degree a j -> indt C j),
    (forall (j : speI C) (d : degree a j), P j (chl j d)) -> P i (icons (node a chl))) ->
  forall (c : speI C) (i : indt C c), P c i.
Proof.
  i. rewrite <- (ctto_bij2 _ i). apply (indt_rect_new_help _ X).
Defined.

Lemma imember_wf {C : SPE} : iwell_founded (@imember C).
Proof.
  ii. depgen i. apply indt_ind_new. i. econs. i. depdes H0. auto.
Qed.

Section AlgebraDep.

Variable C : SPE.
Variable X : forall (i : C.(speI)), <<[ C | i ]>> -> Type.
Variable i_alpha : forall (i : C.(speI)) (x : <<[ C | i ]>>), (forall j x' (REL : imember j x' i x), X j x') -> X i x.

Definition alg_morphism_dep : forall i (x : <<[ C | i ]>>), X i x :=
  iFix imember_wf _ i_alpha.

Lemma alg_morphism_dep_eq : forall i (x : <<[ C | i ]>>), alg_morphism_dep i x = i_alpha i x (fun j (y: <<[ C | j ]>>) (p: imember j y i x) => alg_morphism_dep j y).
Proof.
  apply iFix_eq. i. f_equal. extensionality j. extensionality y. extensionality p. auto.
Qed.

End AlgebraDep.

Close Scope coco_scope.
(* Global Opaque alg_morphism alg_morphism_dep. *)