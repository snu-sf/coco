From Coq Require Import List.

Require Import op_monad.
Require Import IFunctor ISPFunctor.
Require Import sflib.

Tactic Notation "bj1" :=
  rewrite BIJECTION1.
Tactic Notation "bj1" ident(H) :=
  rewrite BIJECTION1 in H.
Tactic Notation "bj1" ident(H1) ident(H2) :=
  rewrite BIJECTION1 in H1, H2.
Tactic Notation "bj2" :=
  rewrite BIJECTION2.
Tactic Notation "bj2" ident(H) :=
  rewrite BIJECTION2 in H.
Tactic Notation "bj2" ident(H1) ident(H2) :=
  rewrite BIJECTION2 in H1, H2.
Tactic Notation "rcom" :=
  apply REL_EQUIV.
Tactic Notation "rcom" ident(H) :=
  apply REL_EQUIV in H.
Tactic Notation "rcom" ident(H1) ident(H2) :=
  apply REL_EQUIV in H1, H2.
Tactic Notation "rcom" ident(H1) ident(H2) ident(H3) :=
  apply REL_EQUIV in H1, H2, H3.
Tactic Notation "mcom" :=
  repeat rewrite MAP_EQUIV.
Tactic Notation "mcom" ident(H) :=
  repeat rewrite MAP_EQUIV in H.
Tactic Notation "mcom" ident(H1) ident(H2) :=
  repeat rewrite MAP_EQUIV in H1, H2.
Tactic Notation "mcom_inv" :=
  repeat rewrite <- MAP_EQUIV.
Tactic Notation "mcom_inv" ident(H) :=
  repeat rewrite <- MAP_EQUIV in H.
Tactic Notation "mcom_inv" ident(H1) ident(H2) :=
  repeat rewrite <- MAP_EQUIV in H1, H2.
Tactic Notation "rj2" :=
  rcom; repeat bj2; simpl.
Tactic Notation "rj2" ident(H) :=
  rcom H; repeat bj2 H; simpl in H.
Tactic Notation "rj2" ident(H1) ident(H2) :=
  rcom H1 H2; repeat bj2 H1; repeat bj2 H2; simpl in H1; simpl in H2.

Variant rel1_to_rel2 {C} {X: C -> Type}
  (R: forall {i}, X i -> Prop) : forall {i}, X i -> X i -> Prop :=
  | _rel1_to_rel2 i (x: X i) (Rx: R x) : rel1_to_rel2 (@R) x x
.

Lemma forall_forall2 {C A} : forall Q (i: C) (l : list (A i)),
  List.Forall (Q i) l <-> List.Forall2 (rel1_to_rel2 Q) l l.
Proof.
  split; intro H; induction l; econs; inv H.
  - econs. auto.
  - eauto.
  - depdes H3. eauto.
  - eauto.
Qed.

Lemma REL1_TO_REL2_EX C (X : C -> Type) (R: forall {i}, X i -> Prop) i (x : X i) :
  R x <-> rel1_to_rel2 (@R) x x.
Proof.
  split; i.
  - econs. auto.
  - depdes H. auto.
Qed.

Variant srel1 {C} {F: (C -> Type) -> Type}
  {S: SFunctor F} {X}
  (R : forall {i}, X i -> Prop)
  (fx : F X) : Prop :=
  | _srel1 (REL : rel (@rel1_to_rel2 _ _ (@R)) fx fx) : srel1 (@R) fx
.

Lemma rel_monotone_nv {C} {F: (C -> Type) -> Type}
  {SPF: SPFunctor F}
  {X Y} (r r' : forall i, X i -> Y i -> Prop)
  (CMP: forall i (x: X i) (y: Y i), r i x y -> r' i x y) :
  forall (nx: F X) (ny: F Y),
  rel r nx ny -> rel r' nx ny.
Proof.
  i. rcom. rcom H. inv H. econs. i. apply CMP. apply H2.
Qed.

Lemma rel_monotone {C} {F: (C -> Type) -> C -> Type}
  {SPF: forall (i: C), SPFunctor (fun x => F x i)}
  {X Y} {i : C} (r r' : forall j, X j -> Y j -> Prop)
  (CMP: forall j (x: X j) (y: Y j), r j x y -> r' j x y) :
  forall (nx: F X i) (ny: F Y i),
  rel r nx ny -> rel r' nx ny.
Proof.
  i.
  eapply rel_monotone_nv. apply CMP. auto.
Qed.

Lemma rel_union_nv {T} {C} {F: (C -> Type) -> Type}
  {SPF: SPFunctor F}
  {X Y}
  (INH: inhabited T)
  (r : T -> forall j, X j -> Y j -> Prop) (r' : forall j, X j -> Y j -> Prop)
  (CMP: forall j (x: X j) (y: Y j), (forall (n : T), r n j x y) -> r' j x y) :
  forall (nx: F X) (ny: F Y),
  (forall (n : T), rel (r n) nx ny) -> rel r' nx ny.
Proof.
  i. unshelve eapply (rel_monotone_nv (fun j x y => (forall n, r n j x y))).
  - i. auto. 
  - depdes INH. pose proof (H X0) as H0. rj2 H0. inv H0. 
    rj2. rewrite <- H1. rewrite <- H2. econs. i.
    specialize (H n). rj2 H. rewrite <- H1 in H. rewrite <- H2 in H. depdes H. ss.
Qed.

Lemma rel_union {T} {C} {F: (C -> Type) -> C -> Type}
  {SPF: forall (i: C), SPFunctor (fun x => F x i)}
  {X Y} {i : C}
  (INH: inhabited T)
  (r : T -> forall j, X j -> Y j -> Prop) (r' : forall j, X j -> Y j -> Prop)
  (CMP: forall j (x: X j) (y: Y j), (forall (n : T), r n j x y) -> r' j x y) :
  forall (nx: F X i) (ny: F Y i),
  (forall (n : T), rel (r n) nx ny) -> rel r' nx ny.
Proof.
  i. eapply rel_union_nv. 
  - apply INH. 
  - apply CMP. 
  - ss.
Qed.

Lemma srel1_monotone_nv {C} {F: (C -> Type) -> Type}
  {SPF: SPFunctor F}
  {X} (r r' : forall i, X i -> Prop)
  (CMP: forall i (x: X i), r i x -> r' i x) :
  forall (nx: F X),
  srel1 r nx -> srel1 r' nx.
Proof.
  i. depdes H. econs. rcom. rcom REL. inv REL. econs. i. econs. apply CMP.
  specialize (H1 i p). depdes H1. ss.
Qed.

Lemma srel1_monotone {C} {F: (C -> Type) -> C -> Type}
  {SPF: forall (i: C), SPFunctor (fun x => F x i)}
  {X} {i : C} (r r' : forall j, X j -> Prop)
  (CMP: forall j (x: X j), r j x -> r' j x) :
  forall (nx: F X i),
  srel1 r nx -> srel1 r' nx.
Proof.
  i. eapply srel1_monotone_nv. 
  - apply CMP. 
  - auto.
Qed.

Lemma srel1_union {T} {C} {F: (C -> Type) -> C -> Type}
  {SPF: forall (i: C), SPFunctor (fun x => F x i)}
  {X} {i : C}
  (r : T -> forall j, X j -> Prop) (r' : forall j, X j -> Prop)
  (CMP: forall j (x: X j), (forall (n : T), r n j x) -> r' j x) :
  forall (nx: F X i),
  (forall (n : T), srel1 (r n) nx) -> srel1 r' nx.
Proof.
  i. unshelve eapply srel1_monotone.
  - exact (fun j x => (forall n, r n j x)). 
  - i. ss. auto. 
  - econs. rj2. destruct (NT X nx) eqn:Heqy. econs. i. econs. i.
    specialize (H n). depdes H. rj2 REL. rewrite Heqy in REL. depdes REL.
    specialize (H i0 p). depdes H. ss.
Qed.

Tactic Notation "relmon" :=
  eapply rel_monotone.
Tactic Notation "relmon" constr(c) :=
  eapply rel_monotone with c.
Tactic Notation "relmon1" :=
  eapply srel1_monotone.
Tactic Notation "relmon1" constr(c) :=
  eapply srel1_monotone with c.

Declare Scope arity_scope.
Delimit Scope arity_scope with arity.

Definition Aeq {D} {T: D -> Type}
  {A : (D -> Type) -> Type}
  {SA: SPFunctor A}
  (a1 a2: A T) : Prop :=
  rel (fun _ => eq) a1 a2.

Notation "a1 == a2" := (Aeq a1 a2) (at level 70, no associativity) : arity_scope.

Definition ar_lift_prop {D}
  {A : (D -> Type) -> Type}
  {SA: SPFunctor A}
  {T : D -> Type}
  (t : forall c, T c) (a : A T) : Prop :=
  srel1 (fun j x => x = t j) a.

Definition ar_lift {D}
  {A : (D -> Type) -> Type}
  {SA: SPFunctor A}
  {T : D -> Type}
  (s : shape)
  (t : forall c, T c) : A T :=
  NTinv T
   (existT _ s (fun j _ => t j)).

Lemma ar_lift_good {D}
  {A : (D -> Type) -> Type}
  {SA: SPFunctor A}
  {T : D -> Type} : forall
  (s : shape)
  (t : forall c, T c),
  ar_lift_prop t (ar_lift s t).
Proof.
  i. unfold ar_lift_prop, ar_lift. econs. rj2. econs. i. econs. ss.
Qed.

Definition ar_shape {D}
  {A : (D -> Type) -> Type}
  {SA: SPFunctor A}
  {T : D -> Type}
  (a : A T) : SA.(shape) :=
  projT1 (NT _ a).

Lemma rel_preserves_reflexivity_nv {C} {A: (C -> Type) -> Type}
  {SA: SPFunctor A}
  {X : C -> Type}
  (r : forall j, X j -> X j -> Prop)
  (CMP: forall j (x: X j), r j x x) :
  forall (nx: A X),
  rel r nx nx.
Proof.
  i. rcom. destruct (NT X nx). ss.
Qed.

Lemma rel_preserves_symmetry_nv {C} {A: (C -> Type) -> Type}
  {SA: SPFunctor A}
  {X : C -> Type}
  (r : forall j, X j -> X j -> Prop)
  (CMP: forall j (x y: X j), r j x y -> r j y x) :
  forall (nx ny: A X),
  rel r nx ny -> rel r ny nx.
Proof.
  i. rcom. rcom H.
  destruct (NT X nx). 
  destruct (NT X ny). 
  inv H. depdes H2. depdes H4.
  econs. i. eapply CMP. apply H1.
Qed.

Lemma rel_preserves_transitivity_nv {C} {A: (C -> Type) -> Type}
  {SA: SPFunctor A}
  {X : C -> Type}
  (r : forall j, X j -> X j -> Prop)
  (CMP: forall j (x y z: X j), r j x y -> r j y z -> r j x z) :
  forall (nx ny nz: A X),
  rel r nx ny -> rel r ny nz -> rel r nx nz.
Proof.
  i. rcom. rcom H H0.
  destruct (NT X nx).
  destruct (NT X ny).
  destruct (NT X nz).
  inv H. depdes H3. depdes H5.
  inv H0. depdes H3. depdes H5.
  econs. i. eapply CMP. 
  - apply H2. 
  - apply H1.
Qed.

Lemma rel_preserves_reflexivity {C} {F: (C -> Type) -> C -> Type}
  {SPF: forall (i: C), SPFunctor (fun x => F x i)}
  {X : C -> Type}
  (r : forall j, X j -> X j -> Prop)
  (CMP: forall j (x: X j), r j x x) :
  forall i (nx: F X i),
  rel r nx nx.
Proof.
  i. rcom. destruct (NT X nx). ss.
Qed.

Lemma rel_preserves_symmetry {C} {F: (C -> Type) -> C -> Type}
  {SPF: forall (i: C), SPFunctor (fun x => F x i)}
  {X : C -> Type}
  (r : forall j, X j -> X j -> Prop)
  (CMP: forall j (x y: X j), r j x y -> r j y x) :
  forall i (nx ny: F X i),
  rel r nx ny -> rel r ny nx.
Proof.
  i. rcom. rcom H.
  destruct (NT X nx).
  destruct (NT X ny).
  inv H. depdes H2. depdes H4.
  econs. i. eapply CMP. apply H1.
Qed.

Lemma rel_preserves_transitivity {C} {F: (C -> Type) -> C -> Type}
  {SPF: forall (i: C), SPFunctor (fun x => F x i)}
  {X : C -> Type}
  (r : forall j, X j -> X j -> Prop)
  (CMP: forall j (x y z: X j), r j x y -> r j y z -> r j x z) :
  forall i (nx ny nz: F X i),
  rel r nx ny -> rel r ny nz -> rel r nx nz.
Proof.
  i. rcom. rcom H H0.
  destruct (NT X nx).
  destruct (NT X ny).
  destruct (NT X nz).
  inv H. depdes H3. depdes H5.
  inv H0. depdes H3. depdes H5.
  econs. i. eapply CMP. apply H2. apply H1.
Qed.

(* F_\bot for general F *)
Definition uFct_nv {C} (F: (C -> Type) -> Type)
  (self: C -> Type) : Type :=
  op (F self).
Definition uFct {C} (F: (C -> Type) -> C -> Type)
  (self: C -> Type)
  (i : C) : Type :=
  uFct_nv (fun self' => F self' i) self.