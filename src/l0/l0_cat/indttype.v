Require Import auxtactics.
Require Import spbase icombinator.
Require Import dbscope spe.
Require Import sflib.
(* Axioms *)

Open Scope coco_scope.

(* Least fixed point of F : inductive datatype *)
Inductive indt (C : SPE)
  (i : C.(speI)) : Type :=
  icons {ides : Ctn C (indt C) i}
.
Arguments icons {C i}.
Arguments ides {C i}.
Notation "<<[ C | i ]>>" := (indt C i) (at level 0) : coco_scope.

Lemma indt_ind2 (C : SPE) (P : forall i, <<[ C | i ]>> -> Prop)
  (Step: forall i a chl (Base: forall j d, P j (chl j d)), P i (icons (node a chl))) : forall i c, P i c.
Proof.
  i. depgen i. fix IH 2.
  i. destruct c. destruct ides0.
  apply Step. i. apply IH.
Qed.

Definition indt_fold {C : SPE}
  {i : C.(speI)}
  (cx : C.(speF) (indt C) i) : (<<[ C | i ]>>)%coco :=
  icons (F_to_Ctn cx).
Definition indt_unfold {C : SPE}
  {i : C.(speI)}
  (x : <<[ C | i ]>>) : C.(speF) (indt C) i :=
  Ctn_to_F (ides x).

Lemma iunfold_to_ides {C : SPE} {i : C.(speI)}
  (x : <<[ C | i ]>>) :
  indt_unfold x = Ctn_to_F (ides x).
Proof. ss. Qed.

Theorem indt_fold_unfold {C : SPE}
  {i : C.(speI)} :
  forall (x : <<[ C | i ]>>),
  indt_fold (indt_unfold x) = x.
Proof.
  i. unfold indt_fold, indt_unfold. rewrite Ctn_F_Ctn. depdes_ x.
Qed.
Theorem indt_unfold_fold {C : SPE}
  {i : C.(speI)} :
  forall (cx : C.(speF) (indt C) i),
  indt_unfold (indt_fold cx) = cx.
Proof.
  i. unfold indt_fold, indt_unfold. ss. apply F_Ctn_F.
Qed.

Lemma indt_unfold_fold_transf {C : SPE}
  {i} {c : <<[ C | i ]>>} {nd} :
  indt_unfold c = nd <-> c = indt_fold nd.
Proof.
  split; intro H.
  - eapply (f_equal indt_fold) in H. rewrite indt_fold_unfold in H. auto.
  - eapply (f_equal indt_unfold) in H. rewrite indt_unfold_fold in H. auto.
Qed.

Variant imember {C : SPE} : forall (j : C.(speI)) (x' : <<[ C | j ]>>) (i : C.(speI)) (x : <<[ C | i ]>>), Prop :=
| _imember j i x a chl (EQ : ides x = node a chl) t2 :
  imember j (chl j t2) i x.

Close Scope coco_scope.