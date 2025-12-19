Require Import coco.
Open Scope cocosym_scope.

(** Stage 0. Build a Module Type for encapsulation.
  You can add constructors and destructors in the forms you wish. *)
(* Base Module Type for Stream *)
Module Type StreamType.
  Parameter stream : Type -> Type.
  Parameter sunfold : forall {T : Type}, stream T -> T * stream T.
  Parameter sfold : forall {T : Type}, T * stream T -> stream T.
  Parameter head : forall {T : Type}, stream T -> T.
  Parameter tail : forall {T : Type}, stream T -> stream T.
  Parameter cons : forall {T : Type}, T * stream T -> stream T.
  Parameter headcons_simpl : forall (T : Type) (n : T) (s : stream T), head (cons (n, s)) = n.
  Parameter tailcons_simpl : forall (T : Type) (n : T) (s : stream T), tail (cons (n, s)) = s.
  Parameter consheadtail_simpl : forall (T : Type) (s : stream T), cons (head s, tail s) = s.
  Parameter stream_bisim_then_eq : forall {T : Type}
    (Q : stream T -> stream T -> Prop)
    (Q_cond : forall (s1 s2 : stream T) (Q_rel : Q s1 s2),
      head s1 = head s2 /\ Q (tail s1) (tail s2))
    (s1 s2 : stream T)
    (Q_rel : Q s1 s2),
    s1 = s2.
  Tactic Notation "cosimpl_stream" :=
    repeat match goal with
    | |- context[@head ?T (@cons _ ?s)] =>
      rewrite (headcons_simpl T)
    | |- context[@tail ?T (@cons _ ?s)] =>
      rewrite (tailcons_simpl T)
    | |- context[@cons ?T (@head _ ?s, @tail _ ?s)] =>
      rewrite (consheadtail_simpl T)
    end.
  Tactic Notation "cosimpl_stream" "in" ident(H) :=
    repeat match type of H with
    | context[@head ?T (@cons _ ?s)] =>
      rewrite (headcons_simpl T) in H
    | context[@tail ?T (@cons _ ?s)] =>
      rewrite (tailcons_simpl T) in H
    | context[@cons ?T (@head _ ?s, @tail _ ?s)] =>
      rewrite (consheadtail_simpl T) in H
    end.
End StreamType.

(* Implementation Module for Stream *)
Module StreamImpl.
(** Stage 1. Build coinductive types using SPE, whose fixed point is your target coinductive type.
  You can build it from a Raw Structure. *)
(** [ρ⟬] and [⟭] wrap [cRawU] notations.
  For example, [streamR] represents coinductive type [stream T] where [stream T = T * (stream T)]. *)
Definition streamR (T : Type) : cRawU := ρ ⟬ T * (-) ⟭.
(** The coinductive type follows directly from the Raw Structure. *)
Arguments streamR : simpl never.
Definition stream T : Type := <[ streamR T ]>.
Arguments stream : simpl never.
(** The 'U' in [cRawU] indicates that the dimension of the coinductive family is [unit].
  This means that we are constructing a single coinductive type, not a family of coinductive types.
  To work with families of coinductive types, see [t6_Indexed.v]. *)

(** Stage 2. State fold and unfold for the target coinductive type. Their productivity are already proved in the library. *)
Definition sunfold {T : Type} : streamR T --> T [*] streamR T :=
  (streamR T).(cunfoldU).
Definition sfold {T : Type} : T [*] streamR T --> streamR T :=
  (streamR T).(cfoldU).
(** Add unfold hints for automation. *)
Hint Unfold sunfold : cococonsdes.
Hint Unfold sfold : cococonsdes.

(** `uniformP` is a wrapper for productivity.
  `uniformP (fun n => Some (f n))` means that
  the function needs to see the input up to depth `(f n)`, to ensure the output up to depth `n`.
  `None` in the productivity means that we do not need to see any part of the input, even up to depth 0. *)
Lemma productive_sunfold {T : Type} : productive (uniformP (consume 1)) (@sunfold T).
(** Proving productivity of a function is typically handled well by `coauto` if the function is built only from
  - basic blocks,
  - function combinators and
  - user-defined functions whose productivity is registered in `cocoprd`.
  However, in the definitions where recursion is involved, automation is considerably less successful. *)
Proof. coauto. Qed.
Lemma productive_sfold {T : Type} : productive (uniformP (produce 1)) (@sfold T).
Proof. coauto. Qed.
(** Put the productivity information into the Hint Database. *)
Hint Extern 0 (productive _ sunfold) => (aprd @productive_sunfold) : cocoprd.
Hint Extern 0 (productive _ sfold) => (aprd @productive_sfold) : cocoprd.

(** Stage 3. State and prove bisimulation lemma,
  which will be used in proofs of properties of corecursive functions. *)
Lemma stream_bisim_then_eq_base {T : Type}
  (Q : <[ streamR T ]> -> <[ streamR T ]> -> Prop)
  (Q_cond : forall (s1 s2 : <[ streamR T ]>) (Q_rel : Q s1 s2),
    match (sunfold s1), (sunfold s2) with
    | (h1, t1), (h2, t2) =>
      h1 = h2 /\ Q t1 t2
    end) :
  forall (s1 s2 : <[ streamR T ]>)
  (Q_rel : Q s1 s2),
  s1 = s2.
Proof. coauto. Qed.

(** Stage 4. Define user-defined destructors and constructors, possibly using function combinators from the library.
  Using these blocks and combinators is highly recommended for automation. *)
Definition head {T : Type} : streamR T --> T :=
  cfst ⊚ sunfold.
Definition tail {T : Type} : streamR T --> streamR T :=
  csnd ⊚ sunfold.
Definition cons {T : Type} : T [*] streamR T --> streamR T :=
  sfold.
Hint Unfold head : cococonsdes.
Hint Unfold tail : cococonsdes.
Hint Unfold cons : cococonsdes.

(** Stage 4-1. Prove useful lemmas about the destructors and constructors. *)
(** For this kind of lemmas, the `counwinds` tactic is used.
  If it can be solved by `solve [counwinds]`, then it can be also solved by `coauto`. *)
Lemma headcons_simpl {T : Type} (n : <[ T ]>) (s : <[ streamR T ]>) : head (cons ⦅n, s⦆) = n.
Proof.
  (* algebraically *)
  (* unfold head, cons. unfold fcompose. unfold sunfold, sfold.
  rewrite cunfoldU_cfoldU. reflexivity. *)
  coauto. Qed.
Lemma tailcons_simpl {T : Type} (n : <[ T ]>) (s : <[ streamR T ]>) : tail (cons ⦅n, s⦆) = s.
Proof. coauto. Qed.
Lemma consheadtail_simpl {T : Type} (s : <[ streamR T ]>) : cons ⦅head s, tail s⦆ = s.
Proof. coauto. Qed.

(** Stage 4-2. Build productivities of the destructors and constructors. *)
Lemma productive_head {T : Type} : productive (uniformP (consume 1)) (@head T).
Proof. coauto. Qed.
Lemma productive_tail {T : Type} : productive (uniformP (consume 1)) (@tail T).
Proof. coauto. Qed.
Lemma productive_cons {T : Type} : productive (uniformP (produce 1)) (@cons T).
Proof. coauto. Qed.
Hint Extern 0 (productive _ head) => (aprd @productive_head) : cocoprd.
Hint Extern 0 (productive _ tail) => (aprd @productive_tail) : cocoprd.
Hint Extern 0 (productive _ cons) => (aprd @productive_cons) : cocoprd.

(** Stage 4-3. Re-state bisimulation lemma using new constructors/destructors. *)
Lemma stream_bisim_then_eq {T : Type}
  (Q : <[ streamR T ]> -> <[ streamR T ]> -> Prop)
  (Q_cond : forall (s1 s2 : <[ streamR T ]>) (Q_rel : Q s1 s2),
    head s1 = head s2 /\ Q (tail s1) (tail s2)) :
  forall (s1 s2 : <[ streamR T ]>)
  (Q_rel : Q s1 s2),
  s1 = s2.
Proof. coauto. Qed.

(** Optional: The following tactics will be helpful in proofs,
  though manually rewriting lemmas is also acceptable. *)
Tactic Notation "cosimpl_stream" :=
  repeat match goal with
  | |- context[@head ?T (@cons _ ?s)] =>
    rewrite (@headcons_simpl T)
  | |- context[@tail ?T (@cons _ ?s)] =>
    rewrite (@tailcons_simpl T)
  | |- context[@cons ?T ⦅@head _ ?s, @tail _ ?s⦆] =>
    rewrite (@consheadtail_simpl T)
  end.
Tactic Notation "cosimpl_stream" "in" ident(H) :=
  repeat match type of H with
  | context[@head ?T (@cons _ ?s)] =>
    rewrite (@headcons_simpl T) in H
  | context[@tail ?T (@cons _ ?s)] =>
    rewrite (@tailcons_simpl T) in H
  | context[@cons ?T ⦅@head _ ?s, @tail _ ?s⦆] =>
    rewrite (@consheadtail_simpl T) in H
  end.

End StreamImpl.

(** Stage 5. Abstract the module.
  An external user might want to use the coinductive type (such as stream) without directly using the Coco library.
  The user can achieve it, even with no knowledge of Coco, by importing the 'abstract' module instead of its implementation module. *)
Module Stream : StreamType :=
  StreamImpl.



(** Now, we can start defining functions freely. *)

(* Module Type for srepeat, growing *)
Module Type StreamGrowingType <: StreamType.
  Include StreamType.
  Definition srepeatF {T : Type} (n : T)
    (self : stream T) : stream T :=
    cons (n, self).
  Parameter srepeat : forall {T : Type}, T -> stream T.
  Parameter srepeat_fix : forall {T} (n : T), srepeatF n (srepeat n) = srepeat n.
  Definition growingF {T : Type} (g : T -> T)
    (self : T -> stream T) (n : T) : stream T :=
    cons (n, self (g n)).
  Parameter growing : forall {T : Type} (g : T -> T), T -> stream T.
  Parameter growing_fix : forall {T : Type} (g : T -> T), growingF g (growing g) = growing g.
End StreamGrowingType.

(* Implementation Module for srepeat, growing *)
Module StreamGrowingImpl.
Import StreamImpl.

(* srepeat *)
Definition srepeatF {T : Type} (n : <[ T ]>) : streamR T --> streamR T :=
  cons ⊚ ((Ⓒn) ⊗ cid).
Program Definition srepeat {T : Type} (n : <[ T ]>) : <[ streamR T ]> :=
  cfixpoint (srepeatF n) _.
Next Obligation. coauto. Qed.
Lemma srepeat_fix {T : Type} (n : <[ T ]>) : srepeatF n (srepeat n) = srepeat n.
(** This can be proved by `coauto` tactic automatically, but here we will look at what is happening inside. *)
Proof.
  (* coauto. *)
  (** `fixtac` changes the goal into the property of 1-productivity. *)
  fixtac.
  (** `unfold_func` unfolds the definition of the generating function. *)
  unfold_func.
  (** `foinit` computes the natural productivity of the generating function using decomposition. *)
  foinit.
  (** `solve_charm` proves that the natural productivity implies 1-productivity. *)
  solve_charm.
Qed.
Global Opaque srepeat.

(* growing *)
Definition growingF {T : Type} (g : T --> T) : T [->] streamR T --> T [->] streamR T :=
  cgecurry (cons ⊚ (cid ⊠ cgeapp g)).

Program Definition growing {T} g : <[ T [->] streamR T ]> :=
  cfixpoint (growingF g) _.
Next Obligation. coauto. Qed.
Lemma growing_fix {T : Type} (g : T --> T) : growingF g (growing g) = growing g.
(** This can be proved by `coauto` tactic automatically. **)
Proof.
  (* coauto. *)
  fixtac. unfold_func.
  (** `foinit` is composed of two parts : `foinit_pre` and 'fo_crunch`.
    `foinit_pre` applies the `productive_inclusion'` theorem
    and `fo_crunch` computes the natural productivity. *)
  foinit_pre.
  - fo_crunch.
  - solve_charm.
Qed.
Global Opaque growing.

(** You can define the same function using the nondegenerate function CTT.
  However, since proving about nondegenerate function combinators may weaken automation,
  we recommend the version above. *)
Definition growingF' {T : Type} (g : T --> T) : T [|->>] (fun _ => streamR T) --> T [|->>] (fun _ => streamR T) :=
  @cncomposition _ _ _ _ (fun _ => streamR T) (fun _ => streamR T) (fun _ => streamR T) id id id (ccurry cons) (cnself g).
Lemma growingF_eq {T : Type} (g : T --> T) :
  growingF g = growingF' g.
Proof. reflexivity. Qed.
Program Definition growing' {T} g : <[ T [|->>] (fun _ => streamR T) ]> :=
  cfixpoint (growingF' g) _.
Next Obligation. coauto. Qed.
Lemma growing'_fix {T : Type} (g : T --> T) : growingF' g (growing' g) = growing' g.
Proof.
  coauto.
  - specialize (R1ab a0). solve_charm.
    specialize (R1ab1 a2). specialize (EQ (existT _ a2 tt)).
    specialize (UNIF a2). solve_charm.
    match goal with Heq1 : 0 = ?x, UNIF : _ <= ?y |- _ =>
      replace x with y in Heq1; try f_equal end.
    solve_charm.
  - specialize (R1ab a0). solve_charm.
    specialize (R1ab1 a2). specialize (EQ (existT _ a2 tt)).
    specialize (UNIF a2). solve_charm.
    + match goal with Heq1 : S _ = ?x, UNIF : _ <= ?y |- _ =>
        replace x with y in Heq1; try f_equal end.
      solve_charm.
    + match goal with Heq1 : 0 = ?x, UNIF : _ <= ?y |- _ =>
        replace x with y in Heq1; try f_equal end.
      solve_charm.
Qed.
Global Opaque growing'.

End StreamGrowingImpl.

Module StreamGrowing : StreamGrowingType :=
  StreamImpl <+ StreamGrowingImpl.



(* Module Type for map, growing2 *)
Module Type StreamMapType <: StreamGrowingType.
  Include StreamGrowingType.
  Definition mapF {T1 T2 : Type} (g : T1 -> T2)
    (self : stream T1 -> stream T2) (x : stream T1) : stream T2 :=
    cons (g (head x), self (tail x)).
  Parameter map : forall {T1 T2 : Type} (g : T1 -> T2), stream T1 -> stream T2.
  Parameter map_fix : forall {T1 T2 : Type} (g : T1 -> T2), mapF g (map g) = map g.
  Definition growing2F {T : Type} (g : T -> T)
    (self : T -> stream T) (n : T) : stream T :=
    cons (n, map g (self n)).
  Parameter growing2 : forall {T : Type} (g : T -> T), T -> stream T.
  Parameter growing2_fix : forall {T : Type} (g : T -> T), growing2F g (growing2 g) = growing2 g.
End StreamMapType.

(* Implementation Module for map, growing2 *)
Module StreamMapImpl.
Import StreamImpl.

(* map with fo (first order) productivity *)
Definition mapF' {T1 T2 : Type} (g : T1 --> T2) :
  (<[ streamR T1 ]> [->] streamR T2) --> (<[ streamR T1 ]> [->] streamR T2) :=
  cgecurry (cons ⊚ (
    (cany <[ streamR T1 ]> T2 (fun x => g (head x))) ⊠
    (cgeapp (cany <[ streamR T1 ]> (streamR T1) tail))
  )).

Program Definition map' {T1 T2} g : <[ <[ streamR T1 ]> [->] streamR T2 ]> :=
  cfixpoint (mapF' g) _.
Next Obligation. coauto. Qed.
Lemma map'_fix {T1 T2 : Type} (g : T1 --> T2) : mapF' g (map' g) = map' g.
Proof. coauto. Qed.
Global Opaque map'.

(** Maually proving productivity for function which is itself a fixed point is complex.
  It is recommended to use second order productivity instead in this case, which we introduce below. *)
Lemma map'_prod {T1 T2 : Type} (g : T1 --> T2) : productive (uniformP (produce 0)) ((map' g) : streamR T1 --> streamR T2).
Proof.
  (* start induction on n : level (streamR T2) *)
  unshelve epose proof (@level_wflt_wf (streamR T1) inhabited_unit) as wf. ss.
  intro n. induction n using (well_founded_ind wf); i. rename H into IH.
  (* unfold map *)
  rewrite <- map'_fix.
  replace (mapF' g (map' g)) with
    (cons ⊚ ((g ⊚ head) ⊗ ((map' g : streamR T1 --> streamR T2) ⊚ tail))) by ss.
  (* preprocessing, productive_at version of tactic foinit_pre *)
  change_G2H.
  eapply productive_at_inclusion.
  (* crunch *)
  - eapply (productive_at_composition); [| eapply productive_cons].
    i. destruct m; ss. eapply (productive_at_fpair); ss.
    + eapply productive_at_composition; i.
      * eapply productive_head.
      * eapply productive_cany.
    + eapply productive_at_composition; [i; eapply productive_tail |].
      ii. apply IH.
      * clear IH EQ. unfold level_wflt. solve_charm.
      * i. ss. eapply (EQ m). exact H0.
  (* last computation *)
  - solve_charm.
Qed.
Hint Extern 0 (productive _ (map' _)) => (aprd @map'_prod) : cocoprd.

(* map with so (second order) productivity *)
(** By using the principle of second order productivity,
  you can define a corecursive function and obtain its productivity at once. *)
(** To use second order productivity,
  you need to use the second-order function combinators :
  - `sfself` : indicating self - position of fixed point
  - `sfindep` : function without reference to self
  - `sfcompose` : `fcompose` of so version
  - `sfpair` : `fpair` of so version
  - `sfproduct` : `fproduct` of so version
  - `sfcopair` : `fcopair` of so version
  - `sfcoproduct` : `fcoproduct` of so version
  - `sfemap` : `femap` of so version
  - `sflmap` : `flmap` of so version
  - `sfmap` : `fmap` of so version *)
Definition mapF {T1 T2 : Type} (g : T1 --> T2) : streamR T1 --> streamR T2 ==> streamR T1 --> streamR T2 :=
  sfcompose (sfindep cons)
    (sfpair (sfindep ((cany T1 T2 g) ⊚ head)) (sfcompose sfself (sfindep tail))).
(* Lemma mapF_eq {T1 T2} (g : T1 -> T2) :
  mapF g = mapF' g.
Proof. reflexivity. Qed. *)
Definition mapP {T1 T2 : Type} : streamR T1 -P-> streamR T2 :=
  uniformP (produce 0).
Hint Unfold mapP : cocounfold.

(** `cfixpoint_so ?F ?R _` is the fixed point of `?F`, which has `?R` as its productivity. *)
(** Defining `cfixpoint_so` also needs a default element. *)
Program Definition map {T1 T2} g : streamR T1 --> streamR T2 :=
  cfixpoint_so (mapF g) mapP _.
Next Obligation. coauto. Qed.
Lemma map_so_one_productive {T1 T2 : Type} (g : T1 --> T2) : so_one_productive mapP (mapF g).
(** Proving second order productivity also can be done by `coauto` tactic automatically,
  but here we look at what is happening inside. *)
Proof.
  (* coauto. *)
  unfold_func.
  (* some preprocessing with applying `so_productive_inclusion_at` *)
  eapply so_productive_inclusion_at;
  [eapply so_productive_inclusion' | change_trivial | change_G2H].
  (* computing natural productivity of the generating function using decomposition *)
  - so_crunch.
  (* proving that natural so productivity implies  `so_one_productive` *)
  - solve_charm.
  (* proving that natural fo productivity implies `mapP` *)
  - solve_charm.
Qed.
Hint Resolve map_so_one_productive : cocoprd.

(** Once you proved `so_productive`, the fixed point lemma and the productivity lemma are just corollaries. *)
Lemma map_fix {T1 T2 : Type} (g : T1 --> T2) : mapF g (map g) = map g.
Proof. coauto. Qed.
Lemma map_prod {T1 T2} (g : T1 --> T2) : productive mapP (map g).
Proof. coauto. Qed.
Global Opaque map.
Hint Extern 0 (productive _ (map _)) => (aprd @map_prod) : cocoprd.

(* maptwice *)
Definition maptwice {T : Type} (g : T --> T) : streamR T --> streamR T :=
  map g ⊚ map g.
Definition maptwiceP {T} : streamR T -P-> streamR T :=
  uniformP (produce 0).
Hint Unfold maptwiceP : cocounfold.
Lemma maptwice_prod {T} g : productive (maptwiceP) (@maptwice T g).
Proof. coauto. Qed.
Hint Extern 0 (productive _ (maptwice _)) => (aprd @maptwice_prod) : cocoprd.

(* funky *)
Definition funky {T : Type} (g : T --> T) : streamR T --> streamR T :=
  cons ⊚ (head ⊗ maptwice g).
Definition funkyP {T} : streamR T -P-> streamR T :=
  uniformP (produce 0).
Hint Unfold funkyP : cocounfold.
Lemma funky_prod {T} g : productive (funkyP) (@funky T g).
Proof. coauto. Qed.
Hint Extern 0 (productive _ (funky _)) => (aprd @funky_prod) : cocoprd.

(* growing2 *)
Definition growing2F {T : Type} g : T [->] streamR T --> T [->] streamR T :=
  cgecurry (cons ⊚ (cid ⊠ (map g ⊚ cgeapp id))).

Program Definition growing2 {T} g : <[ T [->] streamR T ]> :=
  cfixpoint (growing2F g) _.
Next Obligation. coauto. Qed.
Lemma growing2_fix {T} g : @growing2F T g (growing2 g) = growing2 g.
Proof. coauto. Qed.
Global Opaque growing2.

End StreamMapImpl.

Module StreamMap : StreamMapType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl.



(* Module Type for half, double, srepeat2 *)
Module Type StreamHalfDoubleType <: StreamMapType.
  Include StreamMapType.
  Definition halfF {T} (self : stream T -> stream T) (x: stream T) : stream T :=
    cons (head x, self (tail (tail x))).
  Parameter half : forall {T : Type}, stream T -> stream T.
  Parameter half_fix : forall {T : Type}, @halfF T half = half.
  Definition doubleF {T} (self : stream T -> stream T) (x: stream T) : stream T :=
    cons (head x, cons (head x, self (tail x))).
  Parameter double : forall {T : Type}, stream T -> stream T.
  Parameter double_fix : forall {T : Type}, @doubleF T double = double.
  Definition srepeat2F {T} (n : T) (self : stream T) : stream T :=
    cons (n, cons (n, double (half self))).
  Parameter srepeat2 : forall {T}, T -> stream T.
  Parameter srepeat2_fix : forall {T} (n : T), srepeat2F n (srepeat2 n) = srepeat2 n.
End StreamHalfDoubleType.

(* Implementation Module for half, double, srepeat2 *)
Module StreamHalfDoubleImpl.
Import StreamImpl.

(* half *)
Definition halfF {T} : streamR T --> streamR T ==> streamR T --> streamR T :=
  sfcompose (sfindep cons)
    (sfpair (sfindep head) (sfcompose sfself (sfindep (tail ⊚ tail)))).
Definition halfP {T} : streamR T -P-> streamR T :=
  uniformP (fun n => Some (2*n)).
Hint Unfold halfP : cocounfold.
Program Definition half {T} : streamR T --> streamR T :=
  cfixpoint_so halfF halfP _.
Next Obligation. coauto. Qed.
Lemma half_so_one_productive {T} : so_one_productive halfP (@halfF T).
Proof. coauto. Qed.
Hint Resolve half_so_one_productive : cocoprd.
Lemma half_fix {T} : @halfF T half = half.
Proof. coauto. Qed.
Lemma half_prod {T} : productive halfP (@half T).
Proof. coauto. Qed.
Global Opaque half.
Hint Extern 0 (productive _ half) => (aprd @half_prod) : cocoprd.

(* double *)
Definition doubleF {T} : streamR T --> streamR T ==> streamR T --> streamR T :=
  sfcompose (sfindep cons)
    (sfpair (sfindep head) (sfcompose (sfindep cons)
      (sfpair (sfindep head) (sfcompose sfself (sfindep tail))))).
Definition doubleP {T} : streamR T -P-> streamR T :=
  uniformP (fun n => Some ((n+1)//2)).
Hint Unfold doubleP : cocounfold.
Program Definition double {T} : streamR T --> streamR T :=
  cfixpoint_so doubleF doubleP _.
Next Obligation. coauto. Qed.
Lemma double_so_one_productive {T} : so_one_productive doubleP (@doubleF T).
Proof. coauto. Qed.
Hint Resolve double_so_one_productive : cocoprd.
Lemma double_fix {T} : @doubleF T double = double.
Proof. coauto. Qed.
Lemma double_prod {T} : productive doubleP (@double T).
Proof. coauto. Qed.
Global Opaque double.
Hint Extern 0 (productive _ double) => (aprd @double_prod) : cocoprd.

(* srepeat2 with fo *)
Definition srepeat2F {T : Type} (n : <[T]>) : streamR T --> streamR T :=
  cons ⊚ ((Ⓒn) ⊗ (cons ⊚ ((Ⓒn) ⊗ (double ⊚ half)))).
Program Definition srepeat2 {T : Type} (n : <[ T ]>) : <[ streamR T ]> :=
  cfixpoint (srepeat2F n) _.
Next Obligation. coauto. Qed.
Lemma srepeat2_fix {T : Type} (n : <[ T ]>) : srepeat2F n (srepeat2 n) = srepeat2 n.
Proof. coauto. Qed.
Global Opaque srepeat2.

(* srepeat2 with so *)
Definition srepeat2'F {T : Type} : T --> streamR T ==> T --> streamR T :=
  sfcompose (sfindep cons) (sfpair (sfindep (cany T T id))
    (sfcompose (sfindep cons) (sfpair (sfindep (cany T T id))
      (sfcompose (sfindep (double ⊚ half)) sfself)
    ))
  ).
Definition srepeat2'P {T : Type} : T -P-> streamR T :=
  trivialP.
Hint Unfold srepeat2'P : cocounfold.
Program Definition srepeat2' {T : Type} : T --> streamR T :=
  cfixpoint_so srepeat2'F srepeat2'P _.
Next Obligation. coauto. Qed.
Lemma srepeat2'_so_one_productive {T} : so_one_productive srepeat2'P (@srepeat2'F T).
Proof. coauto. Qed.
Hint Resolve srepeat2'_so_one_productive : cocoprd.
Lemma srepeat2'_fix {T} : @srepeat2'F T srepeat2' = srepeat2'.
Proof. coauto. Qed.
Global Opaque srepeat2'.

End StreamHalfDoubleImpl.

Module StreamHalfDouble : StreamHalfDoubleType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl <+ StreamHalfDoubleImpl.



(* Module Type for nested *)
Module Type StreamNestedType <: StreamHalfDoubleType.
  Include StreamHalfDoubleType.
  Definition nestedF {T: Type} (g: T -> T)
    (self : stream T -> stream T) (x: stream T) : stream T :=
    cons (g (head x), self (self (tail x))).
  Parameter nested : forall {T : Type} (g: T -> T), stream T -> stream T.
  Parameter nested_fix : forall {T : Type} (g: T -> T), nestedF g (nested g) = nested g.
End StreamNestedType.

(* Implementation Module for nested *)
Module StreamNestedImpl.
Import StreamImpl.

(* nested *)
Definition nestedF {T: Type} (g: T --> T) : streamR T --> streamR T ==> streamR T --> streamR T :=
  sfcompose (sfindep cons)
    (sfpair (sfindep ((cany T T g) ⊚ head)) (sfcompose sfself (sfcompose sfself (sfindep tail)))).
Definition nestedP {T} : streamR T -P-> streamR T :=
  uniformP (produce 0).
Hint Unfold nestedP : cocounfold.
Program Definition nested {T} g : streamR T --> streamR T :=
  cfixpoint_so (nestedF g) nestedP _.
Next Obligation. coauto. Qed.
Lemma nested_so_one_productive {T} g : so_one_productive nestedP (@nestedF T g).
Proof. coauto. Qed.
Hint Resolve nested_so_one_productive : cocoprd.
Lemma nested_fix {T} g : @nestedF T g (nested g) = nested g.
Proof. coauto. Qed.
Lemma nested_prod {T} g : productive nestedP (@nested T g).
Proof. coauto. Qed.
Global Opaque nested.
Hint Extern 0 (productive _ (nested _)) => (aprd @nested_prod) : cocoprd.

End StreamNestedImpl.

Module StreamNested : StreamNestedType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl <+ StreamHalfDoubleImpl <+ StreamNestedImpl.



(* Module Type for zip *)
Module Type StreamZipType <: StreamNestedType.
  Include StreamNestedType.
  Definition zipF {T1 T2 T3} (g: T1 * T2 -> T3)
    (self : stream T1 * stream T2 -> stream T3) (sp : stream T1 * stream T2) :=
    cons (g (head (fst sp), head (snd sp)), self (tail (fst sp), tail (snd sp))).
  Parameter zip : forall {T1 T2 T3 : Type} (g: T1 * T2 -> T3), stream T1 * stream T2 -> stream T3.
  Parameter zip_fix : forall {T1 T2 T3 : Type} (g: T1 * T2 -> T3), zipF g (zip g) = zip g.
End StreamZipType.

(* Implementation Module for zip *)
Module StreamZipImpl.
Import StreamImpl.

(* zip *)
Definition zipF {T1 T2 T3 : Type} (g: T1 [*] T2 --> T3) : streamR T1 [*] streamR T2 --> streamR T3 ==> streamR T1 [*] streamR T2 --> streamR T3 :=
  sfcompose (sfindep cons)
    (sfpair (sfindep ((cany (T1 [*] T2) T3 g) ⊚ (head ⊠ head))) (sfcompose sfself (sfindep (tail ⊠ tail)))).
Definition zipP {T1 T2 T3} : streamR T1 [*] streamR T2 -P-> streamR T3 :=
  uniformP (produce 0).
Hint Unfold zipP : cocounfold.
Program Definition zip {T1 T2 T3} g : streamR T1 [*] streamR T2 --> streamR T3 :=
  cfixpoint_so (zipF g) zipP _.
Next Obligation. ii. pose (g (head (cfst X), head (csnd X))). coauto. Qed.
Lemma zip_so_one_productive {T1 T2 T3 : Type} (g: T1 [*] T2 --> T3) : so_one_productive zipP (zipF g).
Proof. coauto. Qed.
Hint Resolve zip_so_one_productive : cocoprd.
Lemma zip_fix {T1 T2 T3 : Type} (g: T1 [*] T2 --> T3) : zipF g (zip g) = zip g.
Proof. coauto. Qed.
Lemma zip_prod {T1 T2 T3 : Type} (g: T1 [*] T2 --> T3) : productive zipP (zip g).
Proof. coauto. Qed.
Global Opaque zip.
Hint Extern 0 (productive _ (zip _)) => (aprd @zip_prod) : cocoprd.

End StreamZipImpl.

Module StreamZip : StreamZipType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl <+ StreamHalfDoubleImpl <+ StreamNestedImpl <+ StreamZipImpl.



(* Module Type for tailk, consk *)
Module Type StreamTailkConskType <: StreamZipType.
  Include StreamZipType.
  Definition ck1tkF {T : Type} (m : T) k : stream T -> stream T :=
    fun x => applyn (curry cons m) (S k) (applyn tail k x).
  Parameter ck1tk : forall {T} (m : T) (k : nat), stream T.
  Parameter ck1tk_fix : forall {T} (m : T) k, ck1tkF m k (ck1tk m k) = ck1tk m k.
  Definition tkck1F {T : Type} (m : T) k : stream T -> stream T :=
    fun x => applyn tail k (applyn (curry cons m) (S k) x).
  Parameter tkck1 : forall {T} (m : T) (k : nat), stream T.
  Parameter tkck1_fix : forall {T} (m : T) k, tkck1F m k (tkck1 m k) = tkck1 m k.
  Definition drop {T : Type} : forall n, stream T -> stream T :=
    applyn (@tail T).
End StreamTailkConskType.

(* Implementation Module for tailk, consk *)
Module StreamTailkConskImpl.
Import StreamImpl.

(** Note that the extensional equality of two recursive functions tends to require more than just `reflexivity`. *)
(* Print applyn. *)
Fixpoint capply {T} (f : streamR T --> streamR T) (n: nat) :=
  match n with
  | 0 => ▲
  | S m => f ⊚ (capply f m)
  end.
Lemma applyn_eq {T} (f : streamR T --> streamR T) :
  applyn f = capply f.
Proof.
  extensionality n. induction n; coauto.
Qed.

Lemma tailk_prod {T : Type} k :
  productive (uniformP (consume k)) (applyn (@tail T) k).
Proof. rewrite applyn_eq. induction k; coauto. Qed.
Lemma consk_prod {T : Type} m k :
  productive (uniformP (produce k)) (applyn (ccurry (@cons T) m) k).
Proof. rewrite applyn_eq. induction k; coauto. Qed.
Hint Extern 0 (productive _ (applyn tail _)) => (aprd @tailk_prod) : cocoprd.
Hint Extern 0 (productive _ (applyn (ccurry cons _) _)) => (aprd @consk_prod) : cocoprd.

Definition ck1tkF {T : Type} m k : streamR T --> streamR T :=
  (applyn (ccurry cons m) (S k)) ⊚ (applyn tail k).
Program Definition ck1tk {T : Type} m k : <[ streamR T ]> :=
  cfixpoint (ck1tkF m k) _.
(** To get a fixed point, you need to give a default element of CTT.
  In many cases, this can be done by `codefault` tactic, called by `coauto`. *)
Next Obligation. coauto. Qed.
Lemma ck1tk_fix {T : Type} m k : ck1tkF m k (ck1tk m k) = @ck1tk T m k.
Proof. coauto. Qed.
Global Opaque ck1tk.

Definition tkck1F {T : Type} m k : streamR T --> streamR T :=
  (applyn tail k) ⊚ (applyn (ccurry cons m) (S k)).
Program Definition tkck1 {T : Type} m k : <[ streamR T ]> :=
  cfixpoint (tkck1F m k) _.
Next Obligation. coauto. Qed.
Lemma tkck1_fix {T : Type} m k : tkck1F m k (tkck1 m k) = @tkck1 T m k.
Proof. coauto. Qed.
Global Opaque tkck1.

Definition drop {T : Type} : forall n, streamR T --> streamR T :=
  applyn (@tail T).

End StreamTailkConskImpl.

Module StreamTailkConsk : StreamTailkConskType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl <+ StreamHalfDoubleImpl <+ StreamNestedImpl <+ StreamZipImpl <+ StreamTailkConskImpl.



(* Module Type for list_add *)
Module Type StreamListAddType <: StreamTailkConskType.
  Include StreamTailkConskType.
  Fixpoint list_add {T : Type} m (l : nat -> T) (s : stream T) : stream T :=
    match m with
    | 0 => s
    | S m' => list_add m' l (cons (l m', s))
    end.
End StreamListAddType.

(* Implementation Module for zip *)
Module StreamListAddImpl.
Import StreamImpl.

(* list_add *)
Fixpoint list_add {T : Type} m (l : <[ nat [->] T ]>) : streamR T --> streamR T :=
  fun s =>
  match m with
  | 0 => s
  | S m' => list_add m' l (cons (l m', s))
  end.
Fixpoint list_add' {T : Type} m (l : <[ nat [->] T ]> ) : streamR T --> streamR T :=
  match m with
  | 0 => cid
  | S m' => (list_add' m' l) ⊚ (cons ⊚ ((cconst (l m' : <[ T ]>)) ⊗ ▲))
  end.
(* Equality of two recursive functions cannot be proved by just reflexivity *)
Lemma list_add_eq {T} m : @list_add T m = list_add' m.
Proof. induction m; coauto. Qed.

(* Lemma list_add_prod {T} m : productive (uniformP (fun n => Some (n-m))) (@list_add T m). *)
Lemma list_add_prod {T} m l : productive (uniformP (produce m)) (@list_add T m l).
Proof. rewrite list_add_eq. induction m; coauto. Qed.
Hint Extern 0 (productive _ (list_add _ _)) => (aprd @list_add_prod) : cocoprd.

End StreamListAddImpl.

Module StreamListAdd : StreamListAddType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl <+ StreamHalfDoubleImpl <+ StreamNestedImpl <+ StreamZipImpl <+ StreamTailkConskImpl <+ StreamListAddImpl.

(* Module Type for roundrobin, nkth, nkpmth, distribute *)
Module Type StreamRoundrobinDistributeType <: StreamListAddType.
  Include StreamListAddType.
  Definition roundrobinF {T} (m : nat)
    (self : (nat -> stream T) -> stream T) (s : nat -> stream T) : stream T :=
    list_add m (fun n => head (s n)) (self (fun n => tail (s n))).
  Parameter roundrobin : forall {T : Type} (m : nat), (nat -> stream T) -> stream T.
  Parameter roundrobin_fix : forall {T : Type} m (NONZERO : m <> 0), @roundrobinF T m (roundrobin m) = roundrobin m.
  Definition nkthF {T} m
    (self : stream T -> stream T) (s : stream T) : stream T :=
    cons (head s, self (applyn tail m s)).
  Parameter nkth : forall {T : Type} (m : nat), stream T -> stream T.
  Parameter nkth_fix : forall {T : Type} m (NONZERO : m <> 0), @nkthF T m (nkth m) = nkth m.
  Definition nkpmth {T} m l : stream T ->  stream T :=
    fun x => nkth m (applyn tail l x).
  Definition distribute {T} m (s : stream T) : nat -> stream T :=
    fun i => (if i <? m then nkpmth m i s else nkpmth m 0 s).
End StreamRoundrobinDistributeType.

(* Implementation Module for roundrobin, nkth, nkpmth, distribute *)
Module StreamRoundrobinDistributeImpl.
Import StreamImpl StreamListAddImpl StreamTailkConskImpl.

(* roundrobin *)
Definition roundrobinF {T} (m : nat) : (nat [->] streamR T) --> streamR T ==> (nat [->] streamR T) --> streamR T :=
  sfcompose (sfindep (cuncurry (list_add m)))
    (sfpair (sfindep (femap nat head)) (sfcompose sfself (sfindep (femap nat tail)))).

Definition roundrobinP {T} (m : nat) : (nat [->] streamR T) -P-> streamR T :=
  uniformP (fun n => Some ((n+m-1)//m)).
Hint Unfold roundrobinP : cocounfold.
Program Definition roundrobin {T} m : nat [->] streamR T --> streamR T :=
  cfixpoint_so (roundrobinF m) (roundrobinP m) _.
Next Obligation. coauto. Qed.
Lemma roundrobin_so_one_productive {T} (m : nat) (NONZERO : m <> 0) : so_one_productive (roundrobinP m) (@roundrobinF T m).
Proof. coauto. Qed.
Hint Resolve roundrobin_so_one_productive : cocoprd.
Lemma roundrobin_fix {T} m (NONZERO : m <> 0) : @roundrobinF T m (roundrobin m) = roundrobin m.
Proof. coauto. Qed.
Lemma roundrobin_prod {T} m (NONZERO : m <> 0) : productive (roundrobinP m) (@roundrobin T m).
Proof. coauto. Qed.
Global Opaque roundrobin.
Hint Extern 0 (productive _ (roundrobin _)) => (aprd @roundrobin_prod) : cocoprd.

(* nkth *)
Definition nkthF {T} m : streamR T --> streamR T ==> streamR T --> streamR T :=
  sfcompose (sfindep cons)
    (sfpair (sfindep head) (sfcompose sfself (sfindep (applyn tail m)))).
Definition nkthP {T} m : streamR T -P-> streamR T :=
  uniformP (fun n => Some (m*n)).
Hint Unfold nkthP : cocounfold.
Program Definition nkth {T} m : streamR T --> streamR T :=
  cfixpoint_so (nkthF m) (nkthP m) _.
Next Obligation. coauto. Qed.
Lemma nkth_so_one_productive {T} m (NONZERO : m <> 0) : so_one_productive (nkthP m) (@nkthF T m).
Proof. coauto. Qed.
Hint Resolve nkth_so_one_productive : cocoprd.
Lemma nkth_fix {T} m (NONZERO : m <> 0) : @nkthF T m (nkth m) = nkth m.
Proof. coauto. Qed.
Lemma nkth_prod {T} m (NONZERO : m <> 0) : productive (nkthP m) (@nkth T m).
Proof. coauto. Qed.
Global Opaque nkth.
Hint Extern 0 (productive _ (nkth _)) => (aprd @nkth_prod) : cocoprd.

(* nkpmth *)
Definition nkpmth {T} m l : streamR T --> streamR T :=
  (nkth m) ⊚ (applyn tail l).
Definition nkpmthP {T} m l : streamR T -P-> streamR T :=
  uniformP (fun n => Some (m*n + l)).
Hint Unfold nkpmthP : cocounfold.
Lemma nkpmth_prod {T} m (NONZERO : m <> 0) l : productive (nkpmthP m l) (@nkpmth T m l).
Proof. coauto. Qed.
Hint Extern 0 (productive _ (nkpmth _ _)) => (aprd @nkpmth_prod) : cocoprd.

(* distribute *)
Definition distribute {T} m : streamR T --> (nat [->] streamR T) :=
  fun s i => (if i <? m then nkpmth m i s else nkpmth m 0 s).
Definition cdistribute {T} m : streamR T --> (nat [->] streamR T) :=
  ⤩ (fun i => cif (i <? m) (nkpmth m i) (nkpmth m 0)).
Lemma distribute_eq {T} :
  @distribute T = cdistribute.
Proof. coauto. Qed.
Definition distributeP {T} m : streamR T -P-> (nat [->] streamR T) :=
  uniformP (fun n => Some (m*n + m - 1)).
Hint Unfold distributeP : cocounfold.
Lemma distribute_prod {T} m (NONZERO : m <> 0) : productive (distributeP m) (@distribute T m).
Proof. rewrite distribute_eq. coauto. Qed.
Hint Extern 0 (productive _ (distribute _)) => (aprd @distribute_prod) : cocoprd.

End StreamRoundrobinDistributeImpl.

Module StreamRoundrobinDistribute : StreamRoundrobinDistributeType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl <+ StreamHalfDoubleImpl <+ StreamNestedImpl <+ StreamZipImpl <+ StreamTailkConskImpl <+ StreamListAddImpl <+ StreamRoundrobinDistributeImpl.



(* Implementation Module for incdiff *)
(* cf. See OEIS A000124 *)
Module Type StreamIncdiffType <: StreamRoundrobinDistributeType.
  Include StreamRoundrobinDistributeType.
  Definition incdiffF {T}
    (self : nat -> stream T -> stream T) (j : nat) (s : stream T) : stream T :=
    cons (head s, self (S j) (applyn tail (S j) s)).
  Parameter incdiff : forall {T} (j : nat), stream T -> stream T.
  Parameter incdiff_fix : forall {T}, @incdiffF T incdiff = incdiff.
End StreamIncdiffType.

Module StreamIncdiffImpl.
Import StreamImpl StreamTailkConskImpl.

(* incdiff *)
(** To handle series of corecursive functions with so,
  it is recommended to use `I` version :
  `c2Fun` -> `c2FunI`,
  `sfcompose` -> `spifcompose`,
  `cfixpoint_so` -> `cfixpoint_soi`, etc.
  To see more about these, please see `covector.v` *)
Definition incdiffF {T} : (fun _ : nat => streamR T) -ι-> (fun _ => streamR T) ==> (fun _ : nat => streamR T) -ι-> (fun _ => streamR T) :=
  ⩗ (fun j => spifcompose (spifindep cons)
    (spifpair (spifindep head)
      (spifcompose (spifself (S j))
        (spifindep (applyn tail (S j)))))).

(** Here `triangular n = n*(n+1)/2`. See `/util/util_plain/triangular.v` *)
Definition incdiffR {T} : forall j, streamR T -P-> streamR T :=
  fun j => uniformP (fun n => Some (n*j + triangular n)).
Hint Unfold incdiffR : cocounfold.
(** `tnia` is an example of a domain-specific arithmetic solver.
  The automation of productivity calculation depends on the solver `nia`, so it can fail if `nia` does not succeed.
  Nonetheless, users can plug in custom arithmetic solvers.
  (Users might be able to come up with a solver more efficient than `tnia`.) *)
Lemma incdiff_so_one_productiveI {T} : so_one_productiveI incdiffR (@incdiffF T).
Proof.
  (** For tactic arguments into another tactic, add `do 1` to prevent strange behaviors.
    See `tips.md` for more details. *)
  coauto (do 1 tnia).
Qed.
Hint Resolve incdiff_so_one_productiveI : cocoprd.
Program Definition incdiff {T} : forall j, streamR T --> streamR T :=
  cfixpoint_soi (incdiffF) (incdiffR) _.
Next Obligation. coauto. Qed.
Lemma incdiff_fix {T} : @incdiffF T incdiff = incdiff.
Proof. coauto. Qed.
Lemma incdiff_prod {T} : forall j, productive (incdiffR j) (@incdiff T j).
Proof. coauto. Qed.
Global Opaque incdiff.
Hint Extern 0 (productive _ (incdiff _)) => (aprd @incdiff_prod) : cocoprd.

End StreamIncdiffImpl.

Module StreamIncdiff : StreamIncdiffType :=
  StreamImpl <+ StreamTailkConskImpl <+ StreamGrowingImpl <+ StreamMapImpl <+ StreamHalfDoubleImpl <+ StreamNestedImpl <+ StreamZipImpl <+ StreamListAddImpl <+ StreamRoundrobinDistributeImpl <+ StreamIncdiffImpl.



(* Implementation Module for tweedle, pingpong, bfs2 *)
(* tweedledum, tweedledee : T -> stream T
  tweedledum (n : T) := tweedledee n
  tweedledee (n : T) := cons (n, tweedledum n) *)
(* ping, pong : T -> stream T, given g1 : T -> T, g2 : T * T -> T
  ping (n : T) := pong (g1 n)
  pong (n : T) := cons (n, zip g2 (ping n, pong n)) *)
(* bfs2 from AmiCo *)
Module Type StreamTweedleType <: StreamType.
  Include StreamIncdiffType.
  Definition tweedleF {T}
    (self : (T -> stream T) * (T -> stream T)) : (T -> stream T) * (T -> stream T) :=
    (snd self, fun n => cons (n, fst self n)).
  Parameter tweedle : forall {T}, (T -> stream T) * (T -> stream T).
  Parameter tweedle_fix : forall {T}, @tweedleF T tweedle = tweedle.
  Definition pingpongF {T} (g1 : T -> T) (g2 : T * T -> T) (self : T -> (stream T * stream T)) (n : T) : stream T * stream T :=
    (snd (self (g1 n)), cons (n, zip g2 (self n))).
  Parameter pingpong : forall {T} (g1 : T -> T) (g2 : T * T -> T), T -> (stream T * stream T).
  Parameter pingpong_fix : forall {T} (g1 : T -> T) (g2 : T * T -> T), pingpongF g1 g2 (pingpong g1 g2) = pingpong g1 g2.
  Definition bfs2F {T}
    (self : stream (stream T) -> stream (stream T)) (x : stream (stream T)) : stream (stream T) :=
    cons (tail (head x), self (self (tail x))).
  Parameter bfs2 : forall {T}, stream (stream T) -> stream (stream T).
  Parameter bfs2_fix : forall {T}, @bfs2F T bfs2 = bfs2.
  Definition labelsF {T}
    (self : stream T -> stream (stream T)) (s : stream T) : stream (stream T) :=
    bfs2 (cons (s, self s)).
  Parameter labels : forall {T}, stream T -> stream (stream T).
  Parameter labels_fix : forall {T}, @labelsF T labels = labels.
End StreamTweedleType.

Module StreamTweedleImpl.
Import StreamImpl.
Import StreamZipImpl.

Definition bfs2F {T : Type} : streamR (stream T) --> streamR (stream T) ==> streamR (stream T) --> streamR (stream T) :=
  sfcompose (sfindep cons)
    (sfpair (sfindep (↯tail ⊚ head)) (sfcompose sfself (sfcompose sfself (sfindep tail)))).
Definition bfs2P {T} : streamR (stream T) -P-> streamR (stream T) :=
  uniformP (produce 0).
Hint Unfold bfs2P : cocounfold.
Program Definition bfs2 {T} : streamR (stream T) --> streamR (stream T) :=
  cfixpoint_so (bfs2F) (bfs2P) _.
Next Obligation. coauto. Qed.
Lemma bfs2_so_one_productive {T} : so_one_productive (bfs2P) (@bfs2F T).
Proof. coauto. Qed.
Hint Resolve bfs2_so_one_productive : cocoprd.
Lemma bfs2_fix {T} : @bfs2F T bfs2 = bfs2.
Proof. coauto. Qed.
Lemma bfs2_prod {T} : productive (bfs2P) (@bfs2 T).
Proof. coauto. Qed.
Global Opaque bfs2.
Hint Extern 0 (productive _ bfs2) => (aprd @bfs2_prod) : cocoprd.

Definition labelsF {T : Type} : stream T --> streamR (stream T) ==> stream T --> streamR (stream T) :=
  sfcompose (sfindep bfs2)
    (sfcompose (sfindep cons) (sfpair (sfindep cid) sfself)).
Definition labelsP {T} : stream T -P-> streamR (stream T) :=
  uniformP (produce 0).
Hint Unfold labelsP : cocounfold.
Program Definition labels {T} : stream T --> streamR (stream T) :=
  cfixpoint_so (labelsF) (labelsP) _.
Next Obligation. coauto. Qed.
Lemma labels_so_one_productive {T} : so_one_productive (labelsP) (@labelsF T).
Proof. coauto. Qed.
Hint Resolve labels_so_one_productive : cocoprd.
Lemma labels_fix {T} : @labelsF T labels = labels.
Proof. coauto. Qed.
Lemma labels_prod {T} : productive (labelsP) (@labels T).
Proof. coauto. Qed.
Global Opaque labels.
Hint Extern 0 (productive _ labels) => (aprd @labels_prod) : cocoprd.
(* First order maybe more preferable *)

Definition tweedleF {T : Type} : (T [->] streamR T) [*] (T [->] streamR T) --> (T [->] streamR T) [*] (T [->] streamR T) :=
  (cid ⊠ (cgecurry (cons ⊚ (cid ⊠ ceapp)))) ⊚ ccommutator.
Program Definition tweedle {T : Type} : <[ (T [->] streamR T) [*] (T [->] streamR T) ]> :=
  cfixpoint_n tweedleF 2 _.
Next Obligation. coauto. Qed.
Lemma tweedle_fix {T : Type} : @tweedleF T tweedle = tweedle.
Proof. coauto. Qed.
Global Opaque tweedle.

Definition pingpongF {T} (g1 : T -> T) (g2 : T * T -> T) : (T [->] (streamR T [*] streamR T)) --> (T [->] (streamR T [*] streamR T)) :=
  cgecurry (
    (csnd ⊚ (cgeapp g1) ⊚ csnd) ⊗
    (cons ⊚ (cid ⊠ ((zip g2) ⊚ ceapp)))
  ).
Program Definition pingpong {T : Type} (g1 : T -> T) (g2 : T * T -> T) : <[ (T [->] (streamR T [*] streamR T)) ]> :=
  cfixpoint_n (pingpongF g1 g2) 2 _.
Next Obligation. coauto. Qed.
Lemma pingpong_fix {T : Type} (g1 : T -> T) (g2 : T * T -> T) : pingpongF g1 g2 (pingpong g1 g2) = pingpong g1 g2.
Proof. coauto. Qed.

End StreamTweedleImpl.

Module StreamTweedle : StreamTweedleType :=
  StreamImpl <+ StreamTailkConskImpl <+ StreamGrowingImpl <+ StreamMapImpl <+ StreamHalfDoubleImpl <+ StreamNestedImpl <+ StreamZipImpl <+ StreamListAddImpl <+ StreamRoundrobinDistributeImpl <+ StreamIncdiffImpl <+ StreamTweedleImpl.



(* Module Type for stream bisimulation *)
Module Type StreamBisimType <: StreamType.
  Include StreamTweedleType.
  Variant stream_bisim_gen {T : Type} self :
      stream T -> stream T -> Prop :=
    | _stream_bisim_gen s1 s2
      (stream_bisim_Gen: (head s1 = head s2) /\ self (tail s1) (tail s2)) :
      stream_bisim_gen self s1 s2.
  Parameter stream_bisim_mon : forall {T : Type}, monotone2 (@stream_bisim_gen T).
  Hint Resolve stream_bisim_mon: paco.
  Definition stream_bisim {T : Type} : stream T -> stream T -> Prop :=
    paco2 (@stream_bisim_gen T) bot2.
  Parameter stream_bisim_eq : forall (T : Type) (s1 s2 : stream T),
    stream_bisim s1 s2 <-> s1 = s2.
End StreamBisimType.

(* Implementation Module for stream bisimulation *)
Module StreamBisimImpl.
Import StreamImpl.

Variant stream_bisim_gen {T : Type} self :
    <[ streamR T ]> -> <[ streamR T ]> -> Prop :=
  | _stream_bisim_gen s1 s2
    (stream_bisim_Gen: (head s1 = head s2) /\ self (tail s1) (tail s2)) :
    stream_bisim_gen self s1 s2.
Lemma stream_bisim_mon {T} : monotone2 (@stream_bisim_gen T).
Proof.
  unfold monotone2. intros. induction IN.
  econstructor. destruct stream_bisim_Gen. split; eauto.
Qed.
Hint Extern 0 (monotone2 stream_bisim_gen) =>
  apply stream_bisim_mon : paco.
Definition stream_bisim {T : Type} : <[ streamR T ]> -> <[ streamR T ]> -> Prop :=
  paco2 (@stream_bisim_gen T) bot2.
Lemma stream_bisim_eq {T} (s1 s2 : <[ streamR T ]>) :
  stream_bisim s1 s2 <-> s1 = s2.
Proof.
  split; i.
  (* direct result of `stream_bisim_then_eq` in `StreamImpl` *)
  - apply (stream_bisim_then_eq stream_bisim); auto.
    i. punfold Q_rel. inversion Q_rel; subst.
    destruct stream_bisim_Gen as [G1 G2].
    inversion G2; eauto. destruct H0.
  (* simple coinductive proof for reflexivity of user defined bisimulation *)
  - generalize dependent s2. generalize dependent s1. pcofix CIH; intros.
    pfold. econstructor. subst. split; try reflexivity.
    right. eauto.
Qed.

End StreamBisimImpl.

Module StreamBisim : StreamBisimType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl <+ StreamHalfDoubleImpl <+ StreamNestedImpl <+ StreamZipImpl <+ StreamTailkConskImpl <+ StreamListAddImpl <+ StreamRoundrobinDistributeImpl <+ StreamIncdiffImpl <+
  StreamTweedleImpl <+
  StreamBisimImpl.



(* Module Type for filter *)
(* filtering input streamR with decidable property `P` *)
Module Type StreamFilterType <: StreamIncdiffType.
  Include StreamBisimType.
  Definition filterF {T} (P : T -> bool) self s :=
    if (P (head s))
    then (cons (head s, self (tail s)))
    else (self (tail s)).
  Variant infinite_satisfying_gen {T} (P : T -> bool) (self : stream T -> Prop) : stream T -> Prop :=
    | _es s m h t (Sat_head : P h) (Comm : applyn tail m s = cons (h, t)) (Sat_tail : self t) : infinite_satisfying_gen P self s.
  Lemma infinite_satisfying_mon {T} (P : T -> bool) : monotone1 (infinite_satisfying_gen P).
  Proof.
    intros x r r' IN LE. induction IN. econstructor; eauto.
  Qed.
  Hint Extern 0 (monotone1 (infinite_satisfying_gen ?P)) =>
    apply infinite_satisfying_mon : paco.
  (* Hint Resolve infinite_satisfying_mon: paco. *)
  (* We can switch it to the option below, but not the paco hint in `property.v` file. *)
  Definition infinite_satisfying {T} (P : T -> bool) := paco1 (infinite_satisfying_gen P) bot1.
  Parameter infinite_satisfying_preserved : forall {T} {P : T -> bool} {s'} (Ps : infinite_satisfying P s'), infinite_satisfying P (tail s').
  Parameter filter : forall {T} (P : T -> bool), stream T -> stream T.
  Parameter filter_fix : forall {T} P,
    forall (s : stream T)
    (P_inf : infinite_satisfying P s),
    filterF P (filter P) s = filter P s.
End StreamFilterType.

(* Implementation Module (1) for filter *)
(* filtering input streamR with decidable property P *)
(* Well-foundedness method for `filter` uses `rwf_fixpoint` *)
Module StreamFilterImpl.
Import StreamImpl StreamTailkConskImpl StreamBisimImpl.

(* filter *)
Definition filterF {T} (P : T -> bool) :
  (<[ streamR T ]> [|->] streamR T) --> (<[ streamR T ]> [|->] streamR T) :=
  fun self s => if (P (head s))
    then (cons (head s, self (tail s)))
    else (self (tail s)).
Definition cfilterF {T} (P : T -> bool) :
  (<[ streamR T ]> [|->] streamR T) --> (<[ streamR T ]> [|->] streamR T) :=
  |⤩ (fun s => cif (P (head s))
    (cons ⊚ ((Ⓒ(head s)) ⊗ (|⦿(tail s))))
    (|⦿(tail s))).
Lemma filterF_eq T (P : T -> bool) :
  filterF P = cfilterF P.
Proof. coauto. Qed.

Variant infinite_satisfying_gen {T} (P : T -> bool) (self : <[ streamR T ]> -> Prop) : <[ streamR T ]> -> Prop :=
  | _es s m (h : <[ T ]>) t (Sat_head : P h) (Comm : applyn tail m s = cons ⦅h, t⦆) (Sat_tail : self t) : infinite_satisfying_gen P self s.
Lemma infinite_satisfying_mon {T} (P : T -> bool) : monotone1 (infinite_satisfying_gen P).
Proof.
  intros x r r' IN LE. induction IN. econs; eauto.
Qed.
Hint Extern 0 (monotone1 (infinite_satisfying_gen ?P)) =>
  apply infinite_satisfying_mon : paco.

Definition infinite_satisfying {T} (P : T -> bool) := paco1 (infinite_satisfying_gen P) bot1.

Lemma infinite_satisfying_preserved {T} {P : T -> bool} {s'} (Ps : infinite_satisfying P s') : infinite_satisfying P (tail s').
Proof.
  depgen s'. pcofix CIH. i.
  pfold. punfold Ps. depdes Ps. destruct m as [|m'].
  - depdes Sat_tail; ss. subst.
    cosimpl_stream. punfold H. depdes H.
    econs; cycle 1; eauto.
    right. rewrite <- (tailcons_simpl h0). eapply CIH. pfold. econs.
    + exact Sat_head0.
    + instantiate (2 := 0). simpl. reflexivity.
    + auto.
  - depdes Sat_tail; ss.
    punfold H. depdes H.
    econs.
    + exact Sat_head0.
    + instantiate (1 := t). rewrite <- Comm0. clear Comm0.
      replace (tail s) with (applyn tail 1 s) by ss.
      specialize (f_equal tail Comm) as Comm'. clear Comm. cosimpl_stream in Comm'.
      rewrite <-Comm'. clear Comm'.
      instantiate (1 := m+1+m').
      do 2 rewrite <- applyn_add. f_equal. ss. f_equal.
      rewrite applyn_prepost. ss.
    + right. rewrite <- (tailcons_simpl h0). eapply CIH. pfold. econs; eauto.
      instantiate (1 := 0). simpl. reflexivity.
Qed.

Ltac infpres :=
  match goal with
  | H1 : infinite_satisfying ?P ?s, H2 : ~ infinite_satisfying ?P (tail ?s) |- _ =>
    solve [exfalso; apply H2; apply infinite_satisfying_preserved; auto]
  end.

(* at least one P within first n elements in the stream s *)
Inductive firstP {T} (P : T -> bool) : nat -> <[ stream T ]> -> Prop :=
  | firstP0 s (FST0 : P (head s)) : firstP P 0 s
  | firstPmon s n (FSTn : firstP P n s) : firstP P (S n) s
  | firstPS s n (FSTn : firstP P n (tail s)) : firstP P (S n) s
.
Definition firstP_mon {T} (P : T -> bool)
  (n m : nat) (LE : n <= m) s (FST : firstP P n s) :
  firstP P m s.
Proof.
  depgen s n. induction m; i; ss.
  - assert (n = 0) by nia; subst; ss.
  - inversion LE; subst; ss.
    apply firstPmon. eauto.
Qed.

Lemma firstP_case {T} (P : T -> bool)
  (n : nat) s (FST : firstP P (S n) s) :
  P (head s) \/ firstP P n (tail s).
Proof.
  depgen s n. induction n; i; inv FST; auto.
  - inv FSTn; auto.
  - pose proof (IHn _ FSTn). des; auto.
    right. eapply firstP_mon; [|apply H]. nia.
Qed.

Lemma infinite_then_first {T} (P : T -> bool)
  s (P_inf : infinite_satisfying P s) :
  exists n, firstP P n s.
Proof.
  punfold P_inf. depdes P_inf. clear Sat_tail.
  depgen t h s. induction m; i; ss; subst.
  - exists 0. econs. cosimpl_stream. ss.
  - specialize (IHm (tail s) _ Sat_head t).
    hexploit IHm. { rewrite <- Comm. rewrite applyn_prepost. ss. }
    i. des. exists (S n). apply firstPS. ss.
Qed.

Definition filterP {T} (P : T -> bool) : (<[ streamR T ]> [|->] streamR T) -P-> (<[ streamR T ]> [|->] streamR T).
Proof. deal0 (cfilterF P). Defined.
Definition filterF_prod {T} (P : T -> bool) : productive (filterP P) (filterF P).
Proof. rewrite filterF_eq. deal1. Qed.
Hint Extern 0 (productive _ (filterF _)) => (aprd @filterF_prod) : cocoprd.
Program Definition filter {T} P : <[ <[ streamR T ]> [|->] streamR T ]> :=
  cfixpoint_srwf (filterF P) (filterP P) _.
Next Obligation. coauto. Qed.
Lemma filter_sacc {T} (P : T -> bool) :
  forall (n : nat),
  SAcc (filterP P) (level_if (infinite_satisfying P) (fun _ => level_each n)).
Proof.
  induction n.
  { apply _sacc_base. unfold level_if; solve_charm. }
  enough (forall m, SAcc (filterP P)
    (level_ififel (infinite_satisfying P) (firstP P m) (fun _ => level_each (S n)) (fun _ => level_each n))
  ).
  { apply sacc_dimwise. i. unfold level_if.
    destruct (classic (infinite_satisfying P a)).
    2 : { eexists. split; eauto. solve_charm. }
    pose proof (infinite_then_first P _ H0). des. eexists. clear IHn. split; eauto.
    unfold level_ififel, level_if. solve_charm.
    exfalso. eapply n1. eauto.
  }
  i. unfold level_ififel, level_if in *. induction m.
  - apply _sacc_acc. i. eapply _sacc_cmp; [|apply IHn]. clear IHn.
    unfold filterP in R_x. solve_charm.
    all : try solve [specialize (H1 a0); solve_charm; infpres].
    all : try solve [specialize (R_x1 a0); solve_charm; infpres].
    inv f. clarify.
  - apply _sacc_acc. i. eapply _sacc_cmp; [|apply IHm]. clear IHn IHm.
    unfold filterP in R_x. solve_charm.
    all : try solve [specialize (H1 a0); solve_charm; infpres].
    all : try solve [specialize (R_x1 a0); solve_charm; infpres].
    specialize (R_x1 a0); solve_charm. eapply firstP_case in f. des; clarify.
Qed.
Hint Extern 0 (SAcc (filterP _) _) => eapply filter_sacc : cocoprd.
Lemma filter_fix {T} P :
  forall (s : <[ streamR T ]>)
  (P_inf : infinite_satisfying P s),
  filterF P (filter P) s = filter P s.
Proof. coauto. Qed.

Lemma filter_restricted {T} (P : T -> bool) : forall f1 f2
  (EQ : forall x, infinite_satisfying P x -> f1 x = f2 x),
  forall x (P_inf : infinite_satisfying P x),
  filterF P f1 x = filterF P f2 x.
Proof.
  ss. i. unfold filterF.
  specialize (EQ (tail x)). rewrite EQ; ss.
  eapply infinite_satisfying_preserved. auto.
Qed.
Lemma filter_unique {T} (P : T -> bool)
  filter'
  (filter'_spec : forall s (P_inf : infinite_satisfying P s), filterF P filter' s = filter' s) :
  forall s (P_inf : infinite_satisfying P s), filter P s = filter' s.
Proof.
  i. unfold filter. symmetry.
  eapply (srwf_fixpoint_unique_partial_fun' (filterF P)).
  - rewrite filterF_eq. deal1.
  - eapply filter_sacc.
  - apply filter_restricted.
  - exact filter'_spec.
  - exact P_inf.
Qed.

Lemma filter_for_tail1 {T} (P : T -> bool) :
  forall f
    (f_spec : forall x (P_inf : infinite_satisfying P x), filterF P f x = f x)
    x (P_inf : infinite_satisfying P x) (HEAD : P (head x) = false),
  f x = f (tail x).
Proof.
  i. rewrite <- f_spec; auto. unfold filterF. des_ifs.
Qed.
Lemma filter_for_tail2 {T} (P : T -> bool) :
  forall f
    (f_spec : forall x (P_inf : infinite_satisfying P x), filterF P f x = f x)
    x (P_inf : infinite_satisfying P x) (HEAD : P (head x) = true),
  tail (f x) = f (tail x).
Proof.
  epose proof tailcons_simpl as simpl2. unfold cpair in simpl2.
  i. rewrite <- f_spec; auto. unfold filterF. des_ifs.
Qed.

Global Opaque filter.

Theorem filter_unique' {T} (P : T -> bool) :
  forall f
    (f_spec : forall s (P_inf : infinite_satisfying P s), filterF P f s = f s)
    s (P_inf : infinite_satisfying P s),
   filter P s = f s.
Proof.
  epose proof headcons_simpl as simpl1. epose proof tailcons_simpl as simpl2.
  unfold cpair in simpl1, simpl2.
  i. eapply stream_bisim_eq.
  depgen s. pcofix CIH; i.
  assert (P_inf' : infinite_satisfying P (tail s)). { eapply infinite_satisfying_preserved. auto. }
  eapply infinite_then_first in P_inf as FST. des.
  rewrite <- f_spec; auto. rewrite <- filter_fix; auto.
  pfold. econs. unfold filterF.
  induction FST.
  - rewrite FST0. repeat rewrite simpl1; repeat rewrite simpl2.
    split; ss. right. eapply CIH. auto.
  - eauto.
  - specialize (IHFST (infinite_satisfying_preserved P_inf)). des.
    des_ifs; repeat rewrite simpl1 in *; repeat rewrite simpl2 in *.
    + split; ss. right. eauto.
    + split; ss. right. eauto.
    + specialize (IHFST (infinite_satisfying_preserved P_inf')). des. split.
      * rewrite <- f_spec; auto. rewrite <- filter_fix; auto. unfold filterF.
        des_ifs; repeat rewrite simpl1 in *; repeat rewrite simpl2 in *. ss.
      * rewrite <- (filter_for_tail2 P (filter P) (filter_fix P)) in IHFST0; auto.
        rewrite <- (filter_for_tail2 P f f_spec) in IHFST0; auto.
    + specialize (IHFST (infinite_satisfying_preserved P_inf')).
      rewrite <- (filter_for_tail1 P (filter P) (filter_fix P)) in IHFST; auto.
      rewrite <- (filter_for_tail1 P f f_spec) in IHFST; auto.
Qed.

End StreamFilterImpl.

Module StreamFilter : StreamFilterType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl <+ StreamHalfDoubleImpl <+ StreamNestedImpl <+ StreamZipImpl <+ StreamTailkConskImpl <+ StreamListAddImpl <+ StreamRoundrobinDistributeImpl <+ StreamIncdiffImpl <+ StreamTweedleImpl <+ StreamBisimImpl <+ StreamFilterImpl.

(* Implementation Module (2) for filter *)
(* Using ordinary cfixpoint *)
(* Axiom Libraries, only used in StreamFilterImpl2 Module *)
Require Import ClassicalDescription IndefiniteDescription ProofIrrelevance.
Module StreamFilterImpl2.
Import StreamImpl StreamBisimImpl StreamTailkConskImpl.

(* filter *)
Variant infinite_satisfying_gen {T} (P : T -> bool) (self : <[ streamR T ]> -> Prop) : <[ streamR T ]> -> Prop :=
  | _es s m (h : <[ T ]>) t (Sat_head : P h) (Comm : applyn tail m s = cons ⦅h, t⦆) (Sat_tail : self t) : infinite_satisfying_gen P self s.
Lemma infinite_satisfying_mon {T} (P : T -> bool) : monotone1 (infinite_satisfying_gen P).
Proof.
  intros x r r' IN LE. induction IN. econstructor; eauto.
Qed.
Hint Extern 0 (monotone1 (infinite_satisfying_gen ?P)) =>
  apply infinite_satisfying_mon : paco.
Definition infinite_satisfying {T} (P : T -> bool) := paco1 (infinite_satisfying_gen P) bot1.

Lemma infinite_satisfying_preserved {T} {P : T -> bool} {s'} (Ps : infinite_satisfying P s') : infinite_satisfying P (tail s').
Proof.
  depgen s'. pcofix CIH. i.
  pfold. punfold Ps. depdes Ps. destruct m as [|m'].
  - depdes Sat_tail; ss. subst.
    cosimpl_stream. punfold H. depdes H.
    econs; cycle 1; eauto.
    right. rewrite <- (tailcons_simpl h0). eapply CIH. pfold. econs.
    + exact Sat_head0.
    + instantiate (2 := 0). simpl. reflexivity.
    + auto.
  - depdes Sat_tail; ss.
    punfold H. depdes H.
    econs.
    + exact Sat_head0.
    + instantiate (1 := tail (cons ⦅h0, t⦆)).
      cosimpl_stream. rewrite <- Comm0. clear Comm0.
      replace (tail s) with (applyn tail 1 s) by ss.
      specialize (f_equal tail Comm) as Comm'. clear Comm. cosimpl_stream in Comm'.
      rewrite <- Comm'. clear Comm'.
      instantiate (1 := m+m'+1).
      rewrite applyn_add. replace (m+m'+1+1) with (m+1+1+m') by nia.
      do 3 rewrite <-applyn_add. ss.
    + right. eapply CIH. pfold. econs.
      * exact Sat_head0.
      * instantiate (2 := 0). simpl. reflexivity.
      * auto.
Qed.
Lemma infinite_satisfying_npreserved {T} {P : T -> bool} {s'} m (Ps : infinite_satisfying P s') : infinite_satisfying P (applyn tail m s').
Proof.
  depgen s'. induction m; i; ss.
  apply infinite_satisfying_preserved. auto.
Qed.

Variant infinite1_satisfying_gen {T} (P : T -> bool) (self : <[ streamR T ]> -> Prop) : <[ streamR T ]> -> Prop :=
  | _e1s s m (No_before : forall m' (LE : m' < m), ~P (head (applyn tail m' s))) (Sat_head : P (head (applyn tail m s))) (Sat_tail : self (tail (applyn tail m s))) : infinite1_satisfying_gen P self s.
Lemma infinite1_satisfying_mon {T} (P : T -> bool) : monotone1 (infinite1_satisfying_gen P).
Proof.
  ii. induction IN. econs; eauto.
Qed.
Hint Resolve infinite1_satisfying_mon: paco.
Definition infinite1_satisfying {T} (P : T -> bool) := paco1 (infinite1_satisfying_gen P) bot1.

Lemma infinite_satisfying_equiv {T} {P : T -> bool} {s'} :
  infinite_satisfying P s' <-> infinite1_satisfying P s'.
Proof.
  split; depgen s'; pcofix CIH; i;
  pose proof H0; punfold' H0; depdes Sat_tail; pfold; try solve [depdes H].
  - unshelve epose proof (wellorder_minimum_for_nat (classic) (fun n => P (head (applyn tail n s))) _) as e.
    + exists m. rewrite Comm. cosimpl_stream. ss.
    + des. econs; eauto.
      right. apply CIH. apply (@infinite_satisfying_npreserved _ _ s (S x)). ss.
  - clear H0. econs; eauto. cosimpl_stream. ss.
Qed.

Lemma filter_produces_once {T} {P : T -> bool} {s'} (Ps : infinite_satisfying P s') : exists m, (forall m' (LE : m' < m), ~P (head (applyn tail m' s'))) /\ P (head (applyn tail m s')) /\ infinite_satisfying P (tail (applyn tail m s')).
Proof.
  rewrite infinite_satisfying_equiv in Ps. punfold Ps. inv Ps. exists m.
  splits; eauto.
  depdes_ Sat_tail. apply infinite_satisfying_equiv. ss.
Qed.
Definition filter_produces_once' {T} {P : T -> bool} {s'} (Ps : infinite_satisfying P s') : { m : nat | (forall m' (LE : m' < m), ~P (head (applyn tail m' s'))) /\ P (head (applyn tail m s')) /\ infinite_satisfying P (tail (applyn tail m s')) } :=
  constructive_indefinite_description _ (filter_produces_once Ps).

Definition filter_produce_head {T} {P : T -> bool} {s'} (Ps : infinite_satisfying P s') : <[ T ]> :=
  head (applyn tail (proj1_sig (filter_produces_once' Ps)) s').
Lemma filter_first_true_head {T} {P : T -> bool} {s'} (Ps : infinite_satisfying P s') (Found_first : P (head s')) :
  filter_produce_head Ps = head s'.
Proof.
  unfold filter_produce_head. destruct (filter_produces_once' _) eqn:s_eq. des. ss.
  enough (x = 0) by (subst; ss).
  destruct x; ss.
  exfalso. apply (a 0); ss. nia.
Qed.
Lemma filter_first_false_head {T} {P : T -> bool} {s'} (Ps : infinite_satisfying P s') (Found_first : ~ P (head s')) :
  filter_produce_head Ps = filter_produce_head (infinite_satisfying_preserved Ps).
Proof.
  unfold filter_produce_head. destruct (filter_produces_once' _). des. ss.
  destruct x; ss.
  destruct (filter_produces_once' (infinite_satisfying_preserved Ps)). des. ss.
  rewrite <- (applyn_prepost tail x0). do 3 f_equal.
  clear a1 a4.
  pose (Nat.lt_trichotomy x x0). des; ss; exfalso.
  - apply (a2 _ o).
    rewrite <- (applyn_prepost tail x). ss.
  - eapply (a (S x0)); try nia. simpl.
    rewrite (applyn_prepost tail x0). eauto.
Qed.

Definition filter_produce_tail {T} {P : T -> bool} {s'} (Ps : infinite_satisfying P s') : <[ streamR T ]> :=
  tail (applyn tail (proj1_sig (filter_produces_once' Ps)) s').
Lemma filter_produce_tail_infinite_satisfying {T} {P : T -> bool} {s'} (Ps : infinite_satisfying P s') : infinite_satisfying P (filter_produce_tail Ps).
Proof.
  unfold filter_produce_tail. destruct (filter_produces_once' _). ss. des. auto.
Qed.
Definition filter_produce_tailpf {T} {P : T -> bool} {s'} (Ps : infinite_satisfying P s') : sig (infinite_satisfying P) :=
  exist _ _ (filter_produce_tail_infinite_satisfying Ps).
Lemma filter_first_true_tail {T} {P : T -> bool} {s'} (Ps : infinite_satisfying P s') (Found_first : P (head s')) pf :
  filter_produce_tailpf Ps = exist _ (tail s') pf.
Proof.
  unfold filter_produce_tailpf.
  apply subset_eq_compat. unfold filter_produce_tail.
  destruct (filter_produces_once' _). des. ss.
  destruct x; ss.
  exfalso. eapply (a 0); try nia. ss.
Qed.
Lemma filter_first_false_tail {T} {P : T -> bool} {s'} (Ps : infinite_satisfying P s') (Found_first : ~ P (head s')) :
  filter_produce_tailpf Ps = filter_produce_tailpf (infinite_satisfying_preserved Ps).
Proof.
  unfold filter_produce_tailpf.
  apply subset_eq_compat. unfold filter_produce_tail.
  destruct (filter_produces_once' _). des. ss.
  destruct (filter_produces_once' (infinite_satisfying_preserved Ps)). des. ss.
  destruct x; ss. f_equal.
  rewrite <- (applyn_prepost tail x0). do 2 f_equal.
  clear a1 a4.
  pose (Nat.lt_trichotomy x x0). des; ss; exfalso.
  - apply (a2 _ o). rewrite <- (applyn_prepost tail x). ss.
  - apply (a (S x0)); try nia. simpl.
    rewrite (applyn_prepost tail x0). ss.
Qed.

Definition cfilterF {T} P (self : <[ (sig (infinite_satisfying P)) [->] (streamR T) ]>) :
  <[ (sig (infinite_satisfying P)) [->] (streamR T) ]> :=
  fun s =>
    if (P (head (proj1_sig s)))
    then cons ⦅head (proj1_sig s), (self (exist _ (tail (proj1_sig s)) (infinite_satisfying_preserved (proj2_sig s))) : <[ streamR T ]>)⦆
    else self (exist _ (tail (proj1_sig s)) (infinite_satisfying_preserved (proj2_sig s))).

Definition filterF2 {T} P : [[ sig (infinite_satisfying P) ]] --> streamR T ==> [[ sig (infinite_satisfying P) ]] --> streamR T :=
  sfcompose (sfindep cons)
    (sfpair
      (sfindep (cany [[ sig (infinite_satisfying P) ]] T (fun s => filter_produce_head (proj2_sig s))))
      (sfcompose sfself (sfindep (cany [[ sig (infinite_satisfying P) ]] [[ sig (infinite_satisfying P) ]] (fun s => filter_produce_tailpf (proj2_sig s)))))
    ).
Lemma filterF2_eq {T} (P : T -> bool) :
  filterF2 P = fun self s => cons ⦅filter_produce_head (proj2_sig s), self (filter_produce_tailpf (proj2_sig s))⦆.
Proof. reflexivity. Qed.

Definition filterP2 {T} (P : T -> bool) : [[ sig (infinite_satisfying P) ]] -P-> streamR T :=
  uniformP (produce 0).
Hint Unfold filterP2 : cocounfold.
Program Definition filter2 {T} (P : T -> bool) : [[ sig (infinite_satisfying P) ]] --> streamR T :=
  cfixpoint_so (filterF2 P) (filterP2 P) _.
Next Obligation. coauto. Qed.
Lemma filter2_so_one_productive {T} (P : T -> bool) : so_one_productive (filterP2 P) (filterF2 P).
Proof. coauto. Qed.
Hint Resolve filter2_so_one_productive : cocoprd.
Lemma filter2_fix {T} P : @filterF2 T P (filter2 P) = filter2 P.
Proof. coauto. Qed.
Lemma filter2_prod {T} P : productive (filterP2 P) (@filter2 T P).
Proof. coauto. Qed.
Global Opaque filter2.
Hint Extern 0 (productive _ (filter2 _)) => (aprd @filter2_prod) : cocoprd.

Lemma filter2_fix' {T} P : @cfilterF T P (filter2 P) = filter2 P.
Proof.
  extensionality s. eapply stream_bisim_eq. depgen s. pcofix CIH. i.
  pfold. econs. unfold cfilterF.
  destruct s. ss. remember (P (head x)). destruct b; symmetry in Heqb.
  - split.
    + cosimpl_stream.
      rewrite <- filter2_fix. rewrite filterF2_eq.
      cosimpl_stream.
      rewrite filter_first_true_head; ss.
    + cosimpl_stream.
      assert (filter2_fix' : forall x, filterF2 P (filter2 P) x = filter2 P x). {
        i. rewrite filter2_fix. ss. }
      setoid_rewrite <- filter2_fix' at 2. rewrite filterF2_eq.
      cosimpl_stream. ss.
      rewrite <- (filter_first_true_tail i Heqb).
      left. eapply paco2_mon.
      * instantiate (1 := bot2). fold (@stream_bisim T). rewrite stream_bisim_eq; ss.
      * i; ss.
  - split.
    + rewrite <- filter2_fix. rewrite filterF2_eq.
      cosimpl_stream. simpl.
      symmetry. rewrite filter_first_false_head; ss. rewrite Heqb. ss.
    + rewrite <- filter2_fix. rewrite filterF2_eq.
      cosimpl_stream. simpl.
      replace (filter_produce_tailpf (infinite_satisfying_preserved i)) with (filter_produce_tailpf i) by (apply filter_first_false_tail; rewrite Heqb; ss).
      left. eapply paco2_mon.
      * instantiate (1 := bot2). fold (@stream_bisim T). rewrite stream_bisim_eq; ss.
      * i; ss.
Qed.

Definition filterF {T} (P : T -> bool) self s :=
  if (P (head s))
  then (cons (head s, self (tail s)))
  else (self (tail s)).
Definition filter {T} P : streamR T --> streamR T :=
  fun s =>
    match excluded_middle_informative (infinite_satisfying P s) with
    | left e => filter2 P (exist _ s e)
    | right _ => s
    end.
Lemma filter_fix {T} P :
  forall (s : <[ streamR T ]>)
  (P_inf : infinite_satisfying P s),
  filterF P (filter P) s = filter P s.
Proof.
  i. unfold filter. des_ifs. assert (i = P_inf) by apply proof_irrelevance. subst.
  pose proof (equal_f (filter2_fix' P) (exist _ s P_inf)) as EQ.
  rewrite <- EQ.
  unfold filterF, cfilterF. ss. counwinds.
  des_ifs.
  - repeat f_equal. apply proof_irrelevance.
  - exfalso. apply n. apply infinite_satisfying_preserved; ss.
  - repeat f_equal. apply proof_irrelevance.
  - exfalso. apply n. apply infinite_satisfying_preserved; ss.
Qed.

End StreamFilterImpl2.

Module StreamFilter2 : StreamFilterType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl <+ StreamHalfDoubleImpl <+ StreamNestedImpl <+ StreamZipImpl <+ StreamTailkConskImpl <+ StreamListAddImpl <+ StreamRoundrobinDistributeImpl <+ StreamIncdiffImpl <+ StreamTweedleImpl <+ StreamBisimImpl <+ StreamFilterImpl2.



(* Module Type for switch, alternate2nth and zigzag *)
Module Type StreamZigzagType <: StreamType.
  Include StreamFilterType.
  Definition alternate2nthF {T} (self : stream T * stream T -> stream T) (x : stream T * stream T) : stream T :=
    cons (head (fst x), cons (head (snd x), self (tail (tail (fst x)), tail (tail (snd x))))).
  Parameter alternate2nth : forall {T : Type}, stream T * stream T -> stream T.
  Parameter alternate2nth_fix : forall {T : Type}, @alternate2nthF T alternate2nth = alternate2nth.
  Definition zigzagF {T} (n : T) (x : stream T * stream T) : stream T * stream T :=
    (cons (n, alternate2nth (tail (snd x), tail (fst x))),
    alternate2nth x).
  Parameter zigzag : forall {T : Type} (n : T), stream T * stream T.
  Parameter zigzag_fix : forall {T : Type} (n : T), zigzagF n (zigzag n) = zigzag n.
End StreamZigzagType.

(* Implementation Module for switch, alternate2nth and zigzag *)
Module StreamZigzagImpl.
Import StreamImpl StreamTailkConskImpl.

Fixpoint switch {T} (l : <[ [list] streamR T ]>) : <[ [list] streamR T ]> :=
  match l with
  | nil => nil
  | List.cons s nil => List.cons s nil
  | List.cons s (List.cons s' l') => List.cons s' (List.cons s (switch l'))
  end.
Definition switchP {T} : [list] streamR T -P-> [list] streamR T :=
  uniformP (produce 0).
Lemma switch_prod {T} : productive switchP (@switch T).
Proof.
  enough (forall n : nat, productive_at switchP (Some (fun _ => n)) (@switch T)).
  { unfold productive. i. destruct n; [|ss]. specialize (H (l tt)).
    assert (l = fun _ => l tt). { extensionality u. destruct u; ss. } rewrite H0; ss. }
  ii. depgen c2 c1.
  enough (forall m : nat, forall (c1 : <[ [list] streamR T ]>) (LEN : List.length c1 = m) (c2 : <[ [list] streamR T ]>),
    (forall m : level ([list] streamR T), switchP m (Some (fun _ : unit => n)) -> eq_upto m c1 c2) ->
    @eq_upto ([list] streamR T) (Some (fun _ : unit => n)) (switch c1) (switch c2)
  ).
  { i. eapply H; try reflexivity. auto. }
  apply (strong_ind (fun n0 : nat =>
    forall (c1 : <[ [list] streamR T ]>) (LEN : List.length c1 = n0) (c2 : <[ [list] streamR T ]>),
    (forall m0 : level ([list] streamR T), switchP m0 (Some (fun _ : unit => n)) -> eq_upto m0 c1 c2) ->
    @eq_upto ([list] streamR T) (Some (fun _ : unit => n)) (switch c1) (switch c2))
  ).
  i. rename H into IH. rename H0 into EQ.
  hexploit (EQ (Some (fun _ => n))).
  { unfold switchP, uniformP, produce. split. { unfold is_effective; ss. eauto. } destruct n.
    { left. exists 0; splits; ss. reflexivity. }
    { right. exists (existT _ tt tt), (S n). splits; ss; nia. }
  }
  i. rewrite_eq_upto in H. simpl in H. depdes H.
  { rewrite_eq_upto. ss. }
  depdes H0.
  { rewrite_eq_upto. ss. econs; ss. }
  destruct m; ss. destruct m; ss.
  specialize (IH m). assert (m < S (S m)) as LT by nia. specialize (IH LT); clear LT.
  econs; ss. econs; ss.
  apply IH; [inv LEN; ss|].
  i. unfold switchP, uniformP, produce in H2. des.
  { inv H3; ss.
    eapply eq_upto_mon. instantiate (1 := Some (fun _ => n)).
    { unfold lord; ss; i; nia. }
    apply H1. }
  ss. inv H4. replace (n-0) with n by nia. ss.
Qed.
Hint Extern 0 (productive _ switch) => (aprd @switch_prod) : cocoprd.

(* alternate2nth *)
Definition alternate2nthF {T} : streamR T [*] streamR T --> streamR T ==> streamR T [*] streamR T --> streamR T :=
  sfcompose (sfindep cons)
    (sfpair
      (sfindep (head ⊚ cfst))
      (sfcompose (sfindep cons)
        (sfpair
          (sfindep (head ⊚ csnd))
          (sfcompose sfself (sfindep ((tail ⊚ tail) ⊠ (tail ⊚ tail))))
        )
      )
    ).
Definition alternate2nthP {T} : streamR T [*] streamR T -P-> streamR T :=
  caseP
    (uniformP (fun n => Some ((n + 1) // 2 * 2 - 1)))
    (uniformP (fun n => Some (n // 2 * 2 - 1))).
Hint Unfold alternate2nthP : cocounfold.
Program Definition alternate2nth {T} : streamR T [*] streamR T --> streamR T :=
  cfixpoint_so alternate2nthF alternate2nthP _.
Next Obligation. coauto. Qed.
Lemma alternate2nth_so_one_productive {T} : so_one_productive alternate2nthP (@alternate2nthF T).
Proof. coauto. Qed.
Hint Resolve alternate2nth_so_one_productive : cocoprd.
Lemma alternate2nth_fix {T} : @alternate2nthF T alternate2nth = alternate2nth.
Proof. coauto. Qed.
Lemma alternate2nth_prod {T} : productive alternate2nthP (@alternate2nth T).
Proof. coauto. Qed.
Global Opaque alternate2nth.
Hint Extern 0 (productive _ alternate2nth) => (aprd @alternate2nth_prod) : cocoprd.

(* zigzag *)
Definition zigzagF {T : Type} (n : <[ T ]>) : streamR T [*] streamR T --> streamR T [*] streamR T :=
  (cons ⊚ ((Ⓒn) ⊗ (alternate2nth ⊚ (tail ⊠ tail) ⊚ ccommutator))) ⊗ alternate2nth.
Program Definition zigzag {T : Type} (n : <[ T ]>) : <[ streamR T [*] streamR T ]> :=
  cfixpoint_n (zigzagF n) 2 _.
Next Obligation. coauto. Qed.
Lemma zigzag_fix {T : Type} (n : <[ T ]>) : zigzagF n (zigzag n) = zigzag n.
Proof. coauto. Qed.
Global Opaque zigzag.

End StreamZigzagImpl.

Module StreamZigzag : StreamZigzagType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl <+ StreamHalfDoubleImpl <+ StreamNestedImpl <+ StreamZipImpl <+ StreamTailkConskImpl <+ StreamListAddImpl <+ StreamRoundrobinDistributeImpl <+ StreamIncdiffImpl <+ StreamTweedleImpl <+ StreamBisimImpl <+ StreamFilterImpl <+ StreamZigzagImpl.



Definition frac := prod nat nat.
Definition frnxt (mn : frac) : frac :=
  match mn with
  | (m, n) => (m+n, n)
  end.
Definition frswap (mn : frac) : frac :=
  match mn with
  | (m, n) => (n, m)
  end.
Definition frstep (mn : frac) : frac :=
  match mn with
  | (m, n) => (n, m+n - 2 * (m mod n))
  end.

(* Module Type for polymul, fibonacci, catalan, differentiate *)
Module Type StreamPolynomialType <: StreamType.
  Include StreamZigzagType.

  Definition polymulF
    (f : stream nat * stream nat -> stream nat)
    (x : stream nat * stream nat) :=
    zip (uncurry Nat.add)
    ((map (Nat.mul (head (fst x))) (snd x)),
      (cons (0, f ((tail (fst x)), (snd x))))).
  Parameter polymul : stream nat * stream nat -> stream nat.
  Parameter polymul_fix : polymulF polymul = polymul.
  Definition fibonacciF (self : stream nat) : stream nat :=
    cons (0,
      (cons (1,
       (zip (uncurry Nat.add) (self, (tail self))))
      )
    ).
  Parameter fibonacci : stream nat.
  Parameter fibonacci_fix : fibonacciF fibonacci = fibonacci.
  Definition catalanF (self : stream nat) : stream nat :=
    cons (1, polymul (self, self)).
  Parameter catalan : stream nat.
  Parameter catalan_fix : catalanF catalan = catalan.
  Definition differentiateF
    (self : stream nat -> stream nat)
    (s : stream nat) : stream nat :=
    zip (uncurry Nat.add) (tail s,
      (cons (0, self (tail s)))
    ).
  Parameter differentiate : stream nat -> stream nat.
  Parameter differentiate_fix : differentiateF differentiate = differentiate.

  Definition fusc'F (self : stream nat) : stream nat :=
    cons (1, zip (uncurry Nat.sub) (zip (uncurry Nat.add) (cons (1, self), self), map (Nat.mul 2) (zip (uncurry Nat.modulo) (cons (1, self), self)))).
  Parameter fusc' : stream nat.
  Parameter fusc'_fix : fusc'F fusc' = fusc'.
  Definition fusc : stream nat :=
    cons (1, fusc').
  Definition sbtuniq1F
    (self : stream frac) : stream frac :=
    cons ((1, 1), map frstep self).
End StreamPolynomialType.

(* Implementation Module for polymul, fibonacci, catalan, differentiate *)
Module StreamPolynomialImpl.
Import StreamImpl StreamMapImpl StreamZipImpl.

(* polymul *)
Definition polymulF : streamR nat [*] streamR nat --> streamR nat ==> streamR nat [*] streamR nat --> streamR nat :=
  sfcompose
    (sfindep (zip (uncurry Nat.add)))
    (sfpair
      (sfindep (
          (cuncurry ⇖map) ⊚
          (((cany nat (nat -> nat) Nat.mul) ⊚ head ⊚ cfst) ⊗ csnd)
      ))
      (sfcompose (sfindep cons)
        (sfpair (sfindep (Ⓒ ↑0))
          (sfcompose sfself (sfindep (
            tail ⊠ ▲
          )))))
    ).
Definition polymulP : streamR nat [*] streamR nat -P-> streamR nat :=
  uniformP (produce 0).
Hint Unfold polymulP : cocounfold.
Program Definition polymul : streamR nat [*] streamR nat --> streamR nat :=
  cfixpoint_so polymulF polymulP _.
Next Obligation. coauto. Qed.
Lemma polymul_so_one_productive : so_one_productive polymulP polymulF.
Proof. coauto. Qed.
Hint Resolve polymul_so_one_productive : cocoprd.
Lemma polymul_fix : polymulF polymul = polymul.
Proof. coauto. Qed.
Lemma polymul_prod : productive polymulP polymul.
Proof. coauto. Qed.
Global Opaque polymul.
Hint Extern 0 (productive _ polymul) => (aprd @polymul_prod) : cocoprd.

(* fibonacci *)
Definition fibonacciF : streamR nat --> streamR nat :=
  cons ⊚ ((Ⓒ ↑0) ⊗
    (cons ⊚ ((Ⓒ ↑1) ⊗
      ((zip (uncurry Nat.add)) ⊚ (▲ ⊗ tail))))
  ).
Program Definition fibonacci : <[ streamR nat ]> :=
  cfixpoint fibonacciF _.
Next Obligation. coauto. Qed.
Lemma fibonacci_fix : fibonacciF fibonacci = fibonacci.
Proof. coauto. Qed.
Global Opaque fibonacci.

(* catalan *)
Definition catalanF : streamR nat --> streamR nat :=
  cons ⊚ ((Ⓒ ↑1) ⊗
    (polymul ⊚ (▲ ⊗ ▲))
  ).
Program Definition catalan : <[ streamR nat ]> :=
  cfixpoint catalanF _.
Next Obligation. coauto. Qed.
Lemma catalan_fix : catalanF catalan = catalan.
Proof. coauto. Qed.
Global Opaque catalan.

(* differentiate *)
Definition differentiateF : streamR nat --> streamR nat ==> streamR nat --> streamR nat :=
  sfcompose (sfindep (zip (uncurry Nat.add)))
    (sfpair (sfindep tail)
      (sfcompose (sfindep cons)
        (sfpair (sfindep (Ⓒ ↑0)) (sfcompose sfself (sfindep tail)))
      )
    ).
Definition differentiateP : streamR nat -P-> streamR nat :=
  uniformP (consume 1).
Hint Unfold differentiateP : cocounfold.
Program Definition differentiate : streamR nat --> streamR nat :=
  cfixpoint_so differentiateF differentiateP _.
Next Obligation. coauto. Qed.
Lemma differentiate_so_one_productive : so_one_productive differentiateP differentiateF.
Proof. coauto. Qed.
Hint Resolve differentiate_so_one_productive : cocoprd.
Lemma differentiate_fix : differentiateF differentiate = differentiate.
Proof. coauto. Qed.
Lemma differentiate_prod : productive differentiateP differentiate.
Proof. coauto. Qed.
Global Opaque differentiate.
Hint Extern 0 (productive _ differentiate) => (aprd @differentiate_prod) : cocoprd.

Definition fusc'F : streamR nat --> streamR nat :=
  cons ⊚ ((Ⓒ ↑1) ⊗ (zip (uncurry Nat.sub) ⊚ (
    (zip (uncurry Nat.add) ⊚ ((cons ⊚ ((Ⓒ ↑1) ⊗ cid)) ⊗ (cid))) ⊗
    (map (Nat.mul 2) ⊚ zip (uncurry Nat.modulo) ⊚ (
      ((cons ⊚ ((Ⓒ ↑1) ⊗ cid)) ⊗ (cid))
    ))
  ))).
Program Definition fusc' : <[ streamR nat ]> :=
  cfixpoint (fusc'F) _.
Next Obligation. coauto. Qed.
Lemma fusc'_fix : fusc'F fusc' = fusc'.
Proof. coauto. Qed.
Global Opaque fusc'.
Definition fusc : <[ streamR nat ]> :=
  cons (1, fusc').

Definition sbtuniq1F : streamR frac --> streamR frac :=
  cons ⊚ ((Ⓒ ↑(1,1)) ⊗ map frstep).
Program Definition sbtuniq1 : <[ streamR frac ]> :=
  cfixpoint (sbtuniq1F) _.
Next Obligation. coauto. Qed.
Lemma sbtuniq1_fix : sbtuniq1F sbtuniq1 = sbtuniq1.
Proof. coauto. Qed.

End StreamPolynomialImpl.

Module StreamPolynomial : StreamPolynomialType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl <+ StreamHalfDoubleImpl <+ StreamNestedImpl <+ StreamZipImpl <+ StreamTailkConskImpl <+ StreamListAddImpl <+ StreamRoundrobinDistributeImpl <+ StreamIncdiffImpl <+ StreamTweedleImpl <+ StreamBisimImpl <+ StreamFilterImpl <+ StreamZigzagImpl <+ StreamPolynomialImpl.



Module Type StreamAllType := StreamPolynomialType.

Module StreamAllImpl :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl <+ StreamHalfDoubleImpl <+ StreamNestedImpl <+ StreamZipImpl <+ StreamTailkConskImpl <+ StreamListAddImpl <+ StreamRoundrobinDistributeImpl <+ StreamIncdiffImpl <+ StreamTweedleImpl <+ StreamBisimImpl <+ StreamFilterImpl <+ StreamZigzagImpl <+ StreamPolynomialImpl.

Module StreamAll : StreamAllType :=
  StreamAllImpl.

Close Scope cocosym_scope.