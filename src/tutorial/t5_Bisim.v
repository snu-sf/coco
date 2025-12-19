(* Coco tutorial 5: Bisimulation and Coinductive Proofs *)

(** As we define coinductive types in [t4_SPE.v], we stated bisimulation lemma such as [Stream.stream_bisim_then_eq].
  However, directly using it may be bothering in coinductive proofs.
  In this chapter, we define practical bisimulations for coinductive types defined by Coco. *)

(** Bisimulation is a coinductive property, which can be understood as the natural equality property in coinductive types.
  (Equality [eq] of native Rocq is an inductive proposition,
  and equality of coinductive types using the notion of bisimulation is not given by default.)
  In Rocq, user should define their own bisimulation for the user defined coinductive type.
  In most case, it is convenient to use the axiom that the bisimulation is equivalent to equality.
  In Coco, we use such axiom ([container_bisim_eq]) internally
  so that every coinductive type defined by Coco has bisimulation which is equivalent to equality. *)

(** Here we define new bisimulation for each coinductive type based on the constructors and destructors defined in [LibStream.v].  *)

(** In this chapter, we use _Paco_ (parametric coinduction, https://github.com/snu-sf/paco), a Rocq library helping coinductive proof.
  Coco internally uses Paco, but user may use coinductive proposition and proof from native Rocq. *)

From Paco Require Import paco.
Require Import coco LibStream LibRosetree LibBintree t2_FO t3_SO.
Open Scope cocosym_scope.

(* ################################################################# *)
(* Example of Coinductive Type Stream *)

(* Check Stream.stream_bisim. *)

(* Module Type for stream bisimulation *)
Module Type StreamBisimType <: StreamZipType.
  Include StreamZipType.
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

(** To use Paco, user define a variant which has the target coinductive property as a fixed point,
  and prove that such variant is monotone. *)
Variant stream_bisim_gen {T : Type} self :
    <[ streamR T ]> -> <[ streamR T ]> -> Prop :=
  | _stream_bisim_gen s1 s2
    (stream_bisim_Gen: (head s1 = head s2) /\ self (tail s1) (tail s2)) :
    stream_bisim_gen self s1 s2.

Lemma stream_bisim_mon {T} : monotone2 (@stream_bisim_gen T).
Proof.
  unfold monotone2. i. induction IN.
  econstructor. destruct stream_bisim_Gen. split; eauto.
Qed.
(** Add hint of monotonicity. *)
Hint Extern 0 (monotone2 stream_bisim_gen) =>
  apply stream_bisim_mon : paco.

(** Next, define bisimulation. *)
Definition stream_bisim {T : Type} :  <[ streamR T ]> -> <[ streamR T ]> -> Prop :=
  paco2 (@stream_bisim_gen T) bot2.

(** Finally, the bisimulation lemma we want. *)
Lemma stream_bisim_eq {T} (s1 s2 : <[ streamR T ]>) :
  stream_bisim s1 s2 <-> s1 = s2.
Proof.
  split; i.
  (* direct result of [StreamImpl.stream_bisim_then_eq] *)
  - apply (stream_bisim_then_eq stream_bisim); auto.
    intros. punfold Q_rel. inversion Q_rel; subst.
    destruct stream_bisim_Gen as [G1 G2]. inversion G2; eauto. destruct H0.
  (* simple coinductive proof for reflexivity of user defined bisimulation *)
  - generalize dependent s2. generalize dependent s1. pcofix CIH; intros.
    pfold. econstructor. subst. split; try reflexivity.
    right. eauto.
Qed.

End StreamBisimImpl.

Module StreamBisim : StreamBisimType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl2 <+ StreamGrowing2Impl2 <+ StreamHalfDoubleImpl <+ StreamZipImpl <+ StreamBisimImpl.

(** Let's prove some properties of [map] we defined in [t3_SO.v] using bisimulation. *)
Module StreamTest_t5.
Import StreamBisim.

Lemma map_is_id {T : Type} : @map T T id = id.
Proof.
  (** [pcofix], [punfold] and [pfold] are tactics from Paco. *)
  extensionality x.
  eapply stream_bisim_eq. generalize dependent x.
  pcofix CIH. intros. pfold. econstructor.
  rewrite <- map_fix. unfold mapF.
  cosimpl_stream.
  split; auto.
Qed.

Lemma map_map {T1 T2 T3} (f : T1 -> T2) (g : T2 -> T3) :
  forall x, map g (map f x) = map (g ∘ f) x.
Proof.
  intros. eapply stream_bisim_eq. generalize dependent x.
  pcofix CIH. intros. pfold. econstructor.
  split.
  - do 3 (rewrite <- map_fix; unfold mapF; cosimpl_stream).
    unfold compose. reflexivity.
  - right. specialize (CIH (tail x)).
    rewrite <- (map_fix g); unfold mapF; cosimpl_stream.
    rewrite <- (map_fix f); unfold mapF; cosimpl_stream.
    rewrite <- (map_fix (g∘f)); unfold mapF; cosimpl_stream.
    auto.
Qed.

(** Exercise 5-1:
  Prove the following lemma about [zip] and [srepeat].
  Hint : Using [gpaco] in Paco will be useful. *)

Lemma srepeat_check : forall n,
  growing S (S n) = zip (uncurry Nat.add) (srepeat 1, growing S n).
Proof. (* FILL IN HERE *) Admitted.

(** Exercise 5-2:
  Prove the following 3 lemmas about [growing] and [growing2].
  Hint : Using [gpaco] in Paco will be useful. *)

Theorem growing2_maping_S {T} (g : T -> T) (n : T) : map g (growing2 g n) = growing2 g (g n).
Proof. (* FILL IN HERE *) Admitted.

Theorem growing_eq_growing2 {T} (g : T -> T) (n : T) : growing g n = growing2 g n.
Proof. (* FILL IN HERE *) Admitted.

(** Exercise 5-3:
  Prove the following 2 lemmas about [half] and [double]. *)

Theorem half_double {T} : forall (s : stream T), half (double s) = s.
Proof. (* FILL IN HERE *) Admitted.

Theorem double_half {T} : forall (n : T), growing id n = double (half (growing id n)).
Proof. (* FILL IN HERE *) Admitted.

(** Exercise 5-4:
  Prove the following 2 lemmas about [srepeat2] and [growing].
  Hint : Using [gpaco] in Paco will be useful. *)

Theorem srepeat2_truely_repeats {T} : forall n, @srepeat2 T n = growing id n.
Proof. (* FILL IN HERE *) Admitted.

End StreamTest_t5.

(* ################################################################# *)
(* Example of Coinductive Type Rosetree *)

(* Check Rosetree.rosetree_bisim. *)

Module Type RosetreeBisimType <: RosetreeType.
  Include RosetreeType.
  Variant rosetree_bisim_gen {T : Type} self :
    rosetree T -> rosetree T -> Prop :=
  | _rosetree_bisim_gen r1 r2
    (rosetree_bisim_Gen: (head r1 = head r2) /\ List.Forall2 self (tail r1) (tail r2)) :
    rosetree_bisim_gen self r1 r2.
  Parameter rosetree_bisim_mon : forall {T : Type}, monotone2 (@rosetree_bisim_gen T).
  Hint Resolve rosetree_bisim_mon: paco.
  Definition rosetree_bisim {T : Type} : rosetree T -> rosetree T -> Prop :=
    paco2 (@rosetree_bisim_gen T) bot2.
  Parameter rosetree_bisim_eq : forall (T : Type) (r1 r2 : rosetree T),
    rosetree_bisim r1 r2 <-> r1 = r2.
End RosetreeBisimType.

Module RosetreeBisimImpl.
Import RosetreeImpl.

Variant rosetree_bisim_gen {T : Type} self :
  <[ rosetreeR T ]> -> <[ rosetreeR T ]> -> Prop :=
| _rosetree_bisim_gen s1 s2
  (rosetree_bisim_Gen: (head s1 = head s2) /\ List.Forall2 self (tail s1) (tail s2)) :
  rosetree_bisim_gen self s1 s2.
Lemma rosetree_bisim_mon {T} : monotone2 (@rosetree_bisim_gen T).
Proof.
  unfold monotone2. i. induction IN.
  econs. des. split; eauto.
  eapply forall2_impl; eauto.
Qed.
Hint Extern 0 (monotone2 rosetree_bisim_gen) =>
  apply rosetree_bisim_mon : paco.
Definition rosetree_bisim {T : Type} : <[ rosetreeR T ]> -> <[ rosetreeR T ]> -> Prop :=
  paco2 (@rosetree_bisim_gen T) bot2.
Lemma rosetree_bisim_eq : forall (T : Type) (r1 r2 : <[ rosetreeR T ]>),
  rosetree_bisim r1 r2 <-> r1 = r2.
Proof.
  split; i.
  - apply (rosetree_bisim_then_eq rosetree_bisim); auto.
    intros. punfold Q_rel. inversion Q_rel. destruct rosetree_bisim_Gen.
    split; auto.
    eapply forall2_impl; [| eauto].
    intros. inversion H4; eauto. destruct H5.
  - generalize dependent r2. generalize dependent r1. pcofix CIH; intros.
    pfold. econstructor. subst. split; auto.
    eapply forall2_impl.
    + intros. right. eapply CIH. exact H.
    + induction (tail r2); eauto.
Qed.

End RosetreeBisimImpl.

Module RosetreeBisim : RosetreeBisimType :=
  RosetreeImpl <+ RosetreeBisimImpl.

(* ################################################################# *)
(* Exercises for defining bisimulations of coinductive types *)

(** Exercise 5-5:
  Define bisimulation of [bintree] that satisfy the specifications given in the Module Type. *)

Module Type BintreeBisimType <: BintreeType.
  Include BintreeType.
  Variant bintree_bisim_gen {T : Type} (self : bintree T -> bintree T -> Prop) : 
    bintree T -> bintree T -> Prop := (* FILL IN HERE *).
  Parameter bintree_bisim_mon : forall {T : Type}, monotone2 (@bintree_bisim_gen T).
  Hint Resolve bintree_bisim_mon: paco.
  Definition bintree_bisim {T : Type} : bintree T -> bintree T -> Prop :=
    paco2 (@bintree_bisim_gen T) bot2.
  Parameter bintree_bisim_eq : forall (T : Type) (b1 b2 : bintree T),
    bintree_bisim b1 b2 <-> b1 = b2.
End BintreeBisimType.

Module BintreeBisimImpl.
Import BintreeImpl.

Variant bintree_bisim_gen {T : Type} (self : <[ bintreeR T ]> -> <[ bintreeR T ]> -> Prop) : 
  <[ bintreeR T ]> -> <[ bintreeR T ]> -> Prop := (* FILL IN HERE *).
Lemma bintree_bisim_mon : forall {T : Type}, monotone2 (@bintree_bisim_gen T).
Proof. (* FILL IN HERE *) Admitted.
Hint Resolve bintree_bisim_mon: paco.

Definition bintree_bisim {T : Type} : <[ bintreeR T ]> -> <[ bintreeR T ]> -> Prop :=
  paco2 (@bintree_bisim_gen T) bot2.
Lemma bintree_bisim_eq : forall (T : Type) (b1 b2 : <[ bintreeR T ]>),
  bintree_bisim b1 b2 <-> b1 = b2.
Proof. (* FILL IN HERE *) Admitted.

End BintreeBisimImpl.

Module BintreeBisim : BintreeBisimType :=
  BintreeImpl <+ BintreeBisimImpl.


Close Scope cocosym_scope.