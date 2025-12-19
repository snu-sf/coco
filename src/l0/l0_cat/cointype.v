Require Import auxtactics.
Require Import spbase icombinator.
Require Import dbscope spe.
From Paco Require Import paco.
Require Import sflib.
(* Axioms *)

Ltac punfold' H :=
  punfold H; auto; depdes_ H; ss.

Open Scope coco_scope.

(* Greatest fixed point of F : coinductive datatype *)
#[projections(primitive)] CoInductive coin (C : SPE)
  (i : C.(speI)) : Type :=
  ccons {cdes : Ctn C (coin C) i}
.
Arguments ccons {C i}.
Arguments cdes {C i}.
Notation "<[ C | i ]>" := (coin C i) (at level 0) : coco_scope.

Variant container_bisim_case {C : SPE}
  (self: forall j, <[ C | j ]> -> <[ C | j ]> -> Prop)
  (i : C.(speI)) :
  Ctn C (coin C) i -> Ctn C (coin C) i -> Prop :=
| container_bisim_node a f1 f2
  (IH_container_bisim: forall (j: C.(speI)) b, self j (f1 j b) (f2 j b)) :
container_bisim_case self i (node a f1) (node a f2).

Variant container_bisim_gen {C : SPE}
  self : forall i, <[ C | i ]> -> <[ C | i ]> -> Prop :=
| _container_bisim_gen i c1 c2
  (container_bisim_GEN: container_bisim_case self i (cdes c1) (cdes c2)) :
container_bisim_gen self i c1 c2.

Definition container_bisim {C} := paco3 (@container_bisim_gen C) bot3.

Lemma container_bisim_mon {C} : monotone3 (@container_bisim_gen C).
Proof.
  unfold monotone3. i. induction IN.
  econs. depdes_ container_bisim_GEN. rewrite <- x0. rewrite <- x.
  econs. i; eauto.
Qed.
#[export] Hint Resolve container_bisim_mon: paco.

(* Bisimulation axiom for coinductive types *)
(* This axiom for extensional equality in coinductive types is natural and sound in the type system.
  See Rocq documentation (link: https://rocq-prover.org/doc/V9.0.0/refman/language/core/coinductive.html)
  for more details about 'extensional equality' in coinductive types. *)
Axiom container_bisim_eq :
  forall {C : SPE}
  i c1 c2
  (container_bisim : (@container_bisim C) i c1 c2),
  c1 = c2.

Lemma cancel_ccons {C : SPE} {i : C.(speI)}
  (c1 c2 : Ctn C (coin C) i) :
  ccons c1 = ccons c2 -> c1 = c2.
Proof.
  destruct c1. destruct c2. intro. inversion H. reflexivity.
Qed.

Lemma cdes_ccons {C : SPE} {i : C.(speI)}
  (c : Ctn C (coin C) i) :
  c = cdes (ccons c).
Proof.
  ss.
Qed.

(* fold and unfold for coin *)
Definition coin_fold {C : SPE}
  {i : C.(speI)}
  (cx : C.(speF) (coin C) i) : (<[ C | i ]>)%coco :=
  ccons (F_to_Ctn cx).
Definition coin_unfold {C : SPE}
  {i : C.(speI)}
  (x : <[ C | i ]>) : C.(speF) (coin C) i :=
  Ctn_to_F (cdes x).

Lemma coin_unfold_to_cdes {C : SPE} {i : C.(speI)}
  (x : <[ C | i ]>) :
  coin_unfold x = Ctn_to_F (cdes x).
Proof. ss. Qed.

Variant bisim_case {C : SPE}
  (self: forall j, <[ C | j ]> -> <[ C | j ]> -> Prop)
  (i : C.(speI)) :
  C.(speF) (coin C) i -> C.(speF) (coin C) i -> Prop :=
| bisim_node nd1 nd2
    (IH_bisim: (C.(speSPF) i).(Fn).(rel) self nd1 nd2) :
  bisim_case self i nd1 nd2.

Variant bisim_gen {C : SPE} self :
  forall i, <[ C | i ]> -> <[ C | i ]> -> Prop :=
| _bisim_gen i c1 c2
    (bisim_GEN: bisim_case self i (coin_unfold c1) (coin_unfold c2)) :
  bisim_gen self i c1 c2.

Definition bisim {C} := paco3 (@bisim_gen C) bot3.

Lemma bisim_mon {C} : monotone3 (@bisim_gen C).
Proof.
  unfold monotone3. i. induction IN.
  econs. depdes_ bisim_GEN.
  econs. relmon; eauto.
Qed.
#[export] Hint Resolve bisim_mon: paco.

Theorem bisim_eq :
  forall {C : SPE}
  i c1 c2
  (bisim : (@bisim C) i c1 c2),
  c1 = c2.
Proof.
  i. apply container_bisim_eq. depgen bisim0 c2 c1 i.
  pcofix CIH.
  i. punfold' bisim0. depdes_ bisim_GEN; pfold; econs.
  rj2 IH_bisim. unfold coin_unfold, Ctn_to_F in IH_bisim. do 2 bj2 IH_bisim. inv IH_bisim.
  rewrite <-node_ex_node. rewrite <-node_ex_node at 1.
  rewrite <-H. rewrite <-H0. ss. econs. i. specialize (H1 j b).
  clear H H0. inv H1; ss. right. auto.
Qed.

Ltac bisim_eq := eapply bisim_eq.

Theorem eq_container_bisim {C : SPE} :
  forall i (c' c : <[ C | i ]>), (bisim i c' c) <-> c' = c.
Proof.
  split.
  - bisim_eq.
  - intro EQ. subst. depgen c. depgen i.
    pcofix CIH; i. pfold. econs. econs.
    apply rel_preserves_reflexivity. i. right. ss.
Qed.

Theorem coin_unfold_fold {C : SPE}
  {i : C.(speI)} :
  forall (cx : C.(speF) (coin C) i),
  coin_unfold (coin_fold cx) = cx.
Proof.
  i. unfold coin_unfold, coin_fold. ss. apply F_Ctn_F.
Qed.
Theorem coin_fold_unfold {C : SPE}
  {i : C.(speI)} :
  forall (x : <[ C | i ]>),
  coin_fold (coin_unfold x) = x.
Proof.
  i. bisim_eq. pfold. econs. rewrite coin_unfold_fold.
  econs. rj2. destruct (NT Tr (coin_unfold x)). econs.
  i. left. apply eq_container_bisim. ss.
Qed.

Lemma cancel_cdes {C : SPE} {i : C.(speI)}
  (c1 c2 : <[ C | i ]>) :
  cdes c1 = cdes c2 -> c1 = c2.
Proof.
  intro H. rewrite <- (coin_fold_unfold c1). rewrite <- (coin_fold_unfold c2).
  unfold coin_unfold. rewrite H. ss.
Qed.
Lemma ccons_cdes {C : SPE} {i : C.(speI)}
  (c : <[ C | i ]>) :
  c = ccons (cdes c).
Proof.
  rewrite <- (coin_fold_unfold c) at 1.
  unfold coin_fold, coin_unfold. rewrite Ctn_F_Ctn. ss.
Qed.

Lemma coin_unfold_fold_transf {C : SPE}
  {i} {c : <[ C | i ]>} {nd} :
  coin_unfold c = nd <-> c = coin_fold nd.
Proof.
  split; i.
  - rewrite <-H. rewrite coin_fold_unfold. ss.
  - rewrite H. rewrite coin_unfold_fold. ss.
Qed.

Lemma cdes_coin_unfold_transf {C : SPE}
  {i} {c : <[ C | i ]>} {nd} :
  coin_unfold c = nd <-> cdes c = F_to_Ctn nd.
Proof.
  split; i.
  - rewrite <-H. unfold coin_unfold. rewrite Ctn_F_Ctn. ss.
  - unfold coin_unfold. rewrite H. rewrite F_Ctn_F. ss.
Qed.

Lemma coin_unfold_cdes_transf {C : SPE}
  {i} {c : <[ C | i ]>} {nd} :
  cdes c = nd <-> coin_unfold c = Ctn_to_F nd.
Proof.
  split; i.
  - apply cdes_coin_unfold_transf. rewrite Ctn_F_Ctn. ss.
  - apply cdes_coin_unfold_transf in H. rewrite H. rewrite Ctn_F_Ctn. ss.
Qed.

(* Variant cmember {C : SPE} : forall (j : C.(speI)) (x' : <[ C | j ]>) (i : C.(speI)) (x : <[ C | i ]>), Prop :=
| _cmember j i x a chl (EQ : cdes x = node a chl) t2 :
  cmember j (chl j t2) i x. *)

Close Scope coco_scope.