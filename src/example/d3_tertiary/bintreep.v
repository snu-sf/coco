Require Import coco.
Open Scope cocosym_scope.

Module Type BintreepType.
  Parameter bintreep : Type -> Type.
  Parameter bunfold : forall {T : Type}, bintreep T -> (unit + T * (bintreep T * bintreep T)).
  Parameter bfold : forall {T : Type}, (unit + T * (bintreep T * bintreep T)) -> bintreep T.
  Parameter bunfoldbfold_simpl : forall (T : Type) (b : unit + T * (bintreep T * bintreep T)), bunfold (bfold b) = b.
  Parameter bfoldbunfold_simpl : forall (T : Type) (b : bintreep T), bfold (bunfold b) = b.
  Parameter bintreep_bisim_then_eq : forall {T : Type}
    (Q : bintreep T -> bintreep T -> Prop)
    (Q_cond : forall (b1 b2 : bintreep T) (Q_rel : Q b1 b2),
      match bunfold b1, bunfold b2 with
      | inl _, inl _ => True
      | inr nb1, inr nb2 => fst nb1 = fst nb2 /\ Q (fst (snd nb1)) (fst (snd nb2)) /\ Q (snd (snd nb1)) (snd (snd nb2))
      | _, _ => False
      end)
    (b1 b2 : bintreep T)
    (Q_rel : Q b1 b2),
    b1 = b2.
  Tactic Notation "cosimpl_bintreep" :=
    repeat match goal with
    | |- context[@bunfold ?T (@bfold _ ?b)] =>
      rewrite (@bunfoldbfold_simpl T)
    | |- context[@bfold ?T (@bunfold _ ?s)] =>
      rewrite (@bfoldbunfold_simpl T)
    end.
  Tactic Notation "cosimpl_bintreep" "in" ident(H) :=
    repeat match type of H with
    | context[@bunfold ?T (@bfold _ ?b)] =>
      rewrite (@bunfoldbfold_simpl T) in H
    | context[@bfold ?T (@bunfold _ ?s)] =>
      rewrite (@bfoldbunfold_simpl T) in H
    end.
End BintreepType.

Module BintreepImpl.

Definition bintreepR (T : Type) : cRawU := ρ ⟬ unit + T * [(-) * (-)] ⟭.
Arguments bintreepR : simpl never.
Definition bintreep T : Type := <[ bintreepR T ]>.
Arguments bintreep : simpl never.

Definition bunfold {T : Type} : bintreepR T --> unit [+] T [*] (bintreepR T [*] bintreepR T) :=
  (bintreepR T).(cunfoldU).
Definition bfold {T : Type} : unit [+] T [*] (bintreepR T [*] bintreepR T) --> bintreepR T :=
  (bintreepR T).(cfoldU).
Hint Unfold bunfold : cococonsdes.
Hint Unfold bfold : cococonsdes.

Lemma bunfoldbfold_simpl {T : Type} (b : <[ unit [+] T [*] (bintreepR T [*] bintreepR T) ]>) : bunfold (bfold b) = b.
Proof. coauto. Qed.
Lemma bfoldbunfold_simpl {T : Type} (b : <[ bintreepR T ]>) : bfold (bunfold b) = b.
Proof. coauto. Qed.

Lemma productive_bunfold {T : Type} : productive (uniformP (consume 1)) (@bunfold T).
Proof. coauto. Qed.
Lemma productive_bfold {T : Type} : productive (uniformP (produce 1)) (@bfold T).
Proof. coauto. Qed.
Hint Extern 0 (productive _ bunfold) => (aprd @productive_bunfold) : cocoprd.
Hint Extern 0 (productive _ bfold) => (aprd @productive_bfold) : cocoprd.

Lemma bintreep_bisim_then_eq {T : Type}
  (Q : <[ bintreepR T ]> -> <[ bintreepR T ]> -> Prop)
  (Q_cond : forall (b1 b2 : <[ bintreepR T ]>) (Q_rel : Q b1 b2),
    match bunfold b1, bunfold b2 with
    | inl _, inl _ => True
    | inr nb1, inr nb2 => fst nb1 = fst nb2 /\ Q (fst (snd nb1)) (fst (snd nb2)) /\ Q (snd (snd nb1)) (snd (snd nb2))
    | _, _ => False
    end) :
  forall (b1 b2 : <[ bintreepR T ]>) (Q_rel : Q b1 b2),
  b1 = b2.
Proof. coauto. Qed.

Global Opaque bunfold bfold.

Tactic Notation "cosimpl_bintreep" :=
  repeat match goal with
  | |- context[@bunfold ?T (@bfold _ ?b)] =>
    rewrite (@bunfoldbfold_simpl T)
  | |- context[@bfold ?T (@bunfold _ ?s)] =>
    rewrite (@bfoldbunfold_simpl T)
  end.
Tactic Notation "cosimpl_bintreep" "in" ident(H) :=
  repeat match type of H with
  | context[@bunfold ?T (@bfold _ ?b)] =>
    rewrite (@bunfoldbfold_simpl T) in H
  | context[@bfold ?T (@bunfold _ ?s)] =>
    rewrite (@bfoldbunfold_simpl T) in H
  end.

End BintreepImpl.

Module Bintreep : BintreepType :=
  BintreepImpl.



Module Type BintreepBisimType <: BintreepType.
  Include BintreepType.
  Variant _bintreep_bisim {T : Type} self :
    (unit + T * (bintreep T * bintreep T)) -> (unit + T * (bintreep T * bintreep T)) -> Prop :=
  | _bintreep_bisim0 : _bintreep_bisim self (inl tt) (inl tt)
  | _bintreep_bisim1 v1 v2 l1 l2 r1 r2
    (bintreep_bisim_Gen : v1 = v2 /\ self l1 l2 /\ self r1 r2) :
    _bintreep_bisim self (inr (v1, (l1, r1))) (inr (v2, (l2, r2))).
  Variant bintreep_bisim_gen {T : Type} self :
      bintreep T -> bintreep T -> Prop :=
    | _bintreep_bisim_gen' b1 b2
      (bintreep_bisim_Gen0 :  _bintreep_bisim self (bunfold b1) (bunfold b2)) :
      bintreep_bisim_gen self b1 b2.
  Parameter bintreep_bisim_mon : forall {T : Type}, monotone2 (@bintreep_bisim_gen T).
  Hint Resolve bintreep_bisim_mon: paco.
  Definition bintreep_bisim {T : Type} : bintreep T -> bintreep T -> Prop :=
    paco2 (@bintreep_bisim_gen T) bot2.
  Parameter bintreep_bisim_eq : forall (T : Type) (b1 b2 : bintreep T),
    bintreep_bisim b1 b2 <-> b1 = b2.
End BintreepBisimType.

Module BintreepBisimImpl.
Import BintreepImpl.

Variant _bintreep_bisim {T : Type} self :
  <[ unit [+] T [*] (bintreepR T [*] bintreepR T) ]> -> <[ unit [+] T [*] (bintreepR T [*] bintreepR T) ]> -> Prop :=
| _bintreep_bisim0 : _bintreep_bisim self (cinl ↑tt) (cinl ↑tt)
| _bintreep_bisim1 v1 v2 l1 l2 r1 r2
  (bintreep_bisim_Gen : v1 = v2 /\ self l1 l2 /\ self r1 r2) :
  _bintreep_bisim self (cinr ⦅v1, ⦅l1, r1⦆⦆) (cinr ⦅v2, ⦅l2, r2⦆⦆).
Variant bintreep_bisim_gen {T : Type} self :
    <[ bintreepR T ]> -> <[ bintreepR T ]> -> Prop :=
  | _bintreep_bisim_gen' b1 b2
    (bintreep_bisim_Gen0 :  _bintreep_bisim self (bunfold b1) (bunfold b2)) :
    bintreep_bisim_gen self b1 b2.
Lemma bintreep_bisim_mon : forall {T : Type}, monotone2 (@bintreep_bisim_gen T).
Proof.
  unfold monotone2. i. induction IN.
  depdes bintreep_bisim_Gen0; econs; rewrite <- x; rewrite <- x0; econs.
  des. split; eauto.
Qed.
Hint Resolve bintreep_bisim_mon: paco.
Definition bintreep_bisim {T : Type} : <[ bintreepR T ]> -> <[ bintreepR T ]> -> Prop :=
  paco2 (@bintreep_bisim_gen T) bot2.
Lemma bintreep_bisim_eq : forall (T : Type) (b1 b2 : <[ bintreepR T ]>),
  bintreep_bisim b1 b2 <-> b1 = b2.
Proof.
  split; i.
  - apply (bintreep_bisim_then_eq bintreep_bisim); auto.
    i. punfold Q_rel. inv Q_rel.
    depdes bintreep_bisim_Gen0; rewrite <- x, <- x0; ss.
    des. splits; ss.
    depdes bintreep_bisim_Gen0; ss.
    depdes bintreep_bisim_Gen1; ss.
  - depgen b2 b1. pcofix CIH; i.
    pfold. econs. subst.
    destruct (bunfold b2).
    + destruct c. econs.
    + destruct c. destruct c0. econs.
      splits; ss; right; eauto.
Qed.

End BintreepBisimImpl.

Module BintreepBisim : BintreepBisimType :=
  BintreepImpl <+ BintreepBisimImpl.



Module Type BintreepGrowingType <: BintreepType.
  Include BintreepBisimType.
  Definition growingF {T} (g1 g2 : T -> T) (self : T -> bintreep T) (x : T) :=
    bfold (inr (x, (self (g1 x), self (g2 x)))).
  Parameter growing : forall {T} (g1 g2 : T -> T), T -> bintreep T.
  Parameter growing_fix : forall {T} (g1 g2 : T -> T),
    growingF g1 g2 (growing g1 g2) = growing g1 g2.
End BintreepGrowingType.

Module BintreepGrowingImpl.
Import BintreepImpl.

Definition growingF {T : Type} (g1 g2 : T --> T) : T --> bintreepR T ==> T --> bintreepR T :=
  sfcompose (sfindep (bfold ⊚ cinr))
    (sfpair (sfindep cid) (sfpair (sfcompose sfself (sfindep (cany T T g1))) (sfcompose sfself (sfindep (cany T T g2))))).
Definition growingP {T : Type} : T -P-> bintreepR T :=
  trivialP.
Hint Unfold growingP : cocounfold.
Program Definition growing {T} (g1 g2 : T -> T) : T --> bintreepR T :=
  cfixpoint_so (growingF g1 g2) (growingP) _.
Next Obligation. ii. codefault. Qed.
Lemma growing_so_one_productive {T} (g1 g2 : T -> T) :
  so_one_productive (growingP) (growingF g1 g2).
Proof. coauto. Qed.
Hint Resolve growing_so_one_productive : cocoprd.
Lemma growing_fix {T} (g1 g2 : T -> T) : growingF g1 g2 (growing g1 g2) = growing g1 g2.
Proof. coauto. Qed.
Global Opaque growing.

End BintreepGrowingImpl.

Module BintreepGrowing : BintreepGrowingType :=
  BintreepImpl <+ BintreepBisimImpl <+ BintreepGrowingImpl.



Module Type BintreepMapType <: BintreepType.
  Include BintreepGrowingType.
  Definition mapF {T1 T2} (g : T1 -> T2)
    (self : bintreep T1 -> bintreep T2) (x : bintreep T1) :=
    bfold (
      match bunfold x with
      | inl u => inl u
      | inr vlr => inr (g (fst vlr), (self (fst (snd vlr)), self (snd (snd vlr))))
      end).
  (* v for test, not used: mapF' is computationally equal to mapF. *)
  Definition mapF' {T1 T2} (g : T1 -> T2)
  (self : bintreep T1 -> bintreep T2) (x : bintreep T1) :=
  bfold (
    ((fun u => inl u) <cp> (fun vlr => inr (g (fst vlr), (self (fst (snd vlr)), self (snd (snd vlr))))))
    (bunfold x)
  ).
  Parameter map : forall {T1 T2} (g : T1 -> T2), bintreep T1 -> bintreep T2.
  Parameter map_fix : forall {T1 T2} (g : T1 -> T2),
    mapF g (map g) = map g.

  Definition growing2F {T} (g1 g2 : T -> T) (self : T -> bintreep T) (x : T) :=
    bfold (inr (x, (map g1 (self x), map g2 (self x)))).
  Parameter growing2 : forall {T} (g1 g2 : T -> T), T -> bintreep T.
  Parameter growing2_fix : forall {T} (g1 g2 : T -> T),
    growing2F g1 g2 (growing2 g1 g2) = growing2 g1 g2.
End BintreepMapType.

Module BintreepMapImpl.
Import BintreepImpl.

Definition mapF {T1 T2 : Type} (g : T1 --> T2) : bintreepR T1 --> bintreepR T2 ==> bintreepR T1 --> bintreepR T2 :=
  sfcompose (sfindep bfold)
    (sfcompose
      (sfcoproduct
        (sfindep cid)
        (sfproduct (sfindep (cany T1 T2 g)) (sfproduct sfself sfself)))
      (sfindep bunfold)).
Definition mapF' {T1 T2} (g : T1 -> T2) := mapF g. (* for test *)
Definition mapP {T1 T2} : bintreepR T1 -P-> bintreepR T2 :=
  uniformP (produce 0).
Hint Unfold mapP : cocounfold.
Program Definition map {T1 T2} g : bintreepR T1 --> bintreepR T2 :=
  cfixpoint_so (mapF g) mapP _.
Next Obligation. ii. codefault. Qed.
Lemma map_so_one_productive {T1 T2} (g : T1 -> T2) : so_one_productive mapP (mapF g).
Proof. coauto. Qed.
Hint Resolve map_so_one_productive : cocoprd.
Lemma map_fix {T1 T2} (g : T1 -> T2) : mapF g (map g) = map g.
Proof. coauto. Qed.
Lemma map_prod {T1 T2} (g : T1 -> T2) : productive mapP (map g).
Proof. coauto. Qed.
Global Opaque map.
Hint Extern 0 (productive _ (map _)) => (aprd @map_prod) : cocoprd.

Definition growing2F {T} (g1 g2 : T -> T) : T --> bintreepR T ==> T --> bintreepR T :=
  sfcompose (sfindep (bfold ⊚ cinr))
    (sfpair (sfindep cid) (sfpair (sfcompose (sfindep (map g1)) sfself) (sfcompose (sfindep (map g2)) sfself))).
Definition growing2P {T : Type} : T -P-> bintreepR T :=
  trivialP.
Hint Unfold growing2P : cocounfold.
Program Definition growing2 {T} (g1 g2 : T -> T) : T --> bintreepR T :=
  cfixpoint_so (growing2F g1 g2) (growing2P) _.
Next Obligation. ii. codefault. Qed.
Lemma growing2_so_one_productive {T} (g1 g2 : T -> T) :
  so_one_productive (growing2P) (growing2F g1 g2).
Proof. coauto. Qed.
Hint Resolve growing2_so_one_productive : cocoprd.
Lemma growing2_fix {T} (g1 g2 : T -> T) : growing2F g1 g2 (growing2 g1 g2) = growing2 g1 g2.
Proof. coauto. Qed.
Global Opaque growing2.

End BintreepMapImpl.

Module BintreepMap : BintreepMapType :=
  BintreepImpl <+ BintreepBisimImpl <+ BintreepGrowingImpl <+ BintreepMapImpl.



Module Type BintreepMaplType <: BintreepType.
  Include BintreepMapType.
  Definition maplF {T} (g : T -> T)
    (self : bintreep T -> bintreep T) (x : bintreep T) :=
    bfold (
      match bunfold x with
      | inl u => inl u
      | inr vlr => inr (g (fst vlr), (self (fst (snd vlr)), snd (snd vlr)))
      end).
  (* v for test, not used: maplF' is computationally equal to maplF. *)
  Definition maplF' {T} (g : T -> T)
    (self : bintreep T -> bintreep T) (x : bintreep T) :=
    bfold (
      ((fun u => inl u) <cp> (fun vlr => inr (g (fst vlr), (self (fst (snd vlr)), snd (snd vlr)))))
      (bunfold x)
      ).
  Parameter mapl : forall {T} (g : T -> T), bintreep T -> bintreep T.
  Parameter mapl_fix : forall {T} (g : T -> T),
    maplF g (mapl g) = mapl g.
End BintreepMaplType.

Module BintreepMaplImpl.
Import BintreepImpl.

Definition maplF {T : Type} (g : T --> T) : bintreepR T --> bintreepR T ==> bintreepR T --> bintreepR T :=
  sfcompose (sfindep bfold)
    (sfcompose
      (sfcoproduct
        (sfindep cid)
        (sfproduct (sfindep (cany T T g)) (sfproduct sfself (sfindep cid))))
      (sfindep bunfold)).
Definition maplF' {T} (g : T -> T) := maplF g. (* for test *)
Definition maplP {T} : bintreepR T -P-> bintreepR T :=
  uniformP (produce 0).
Hint Unfold maplP : cocounfold.
Program Definition mapl {T} g : bintreepR T --> bintreepR T :=
  cfixpoint_so (maplF g) maplP _.
Next Obligation. ii. codefault. Qed.
Lemma mapl_so_one_productive {T} (g : T -> T) : so_one_productive maplP (maplF g).
Proof. coauto. Qed.
Hint Resolve mapl_so_one_productive : cocoprd.
Lemma mapl_fix {T} (g : T -> T) : maplF g (mapl g) = mapl g.
Proof. coauto. Qed.
Lemma mapl_prod {T} (g : T -> T) : productive maplP (mapl g).
Proof. coauto. Qed.
Global Opaque mapl.
Hint Extern 0 (productive _ (mapl _)) => (aprd @mapl_prod) : cocoprd.

End BintreepMaplImpl.

Module BintreepMapl : BintreepMaplType :=
  BintreepImpl <+ BintreepBisimImpl <+ BintreepGrowingImpl <+ BintreepMapImpl <+ BintreepMaplImpl.



Require Import stream.
Open Scope cocosym_scope.

Module Type BintreepAlternatingsubType <: BintreepType.
  Include BintreepMaplType <+ StreamType.
  Definition alternatingsubF
    (self : stream nat * stream nat -> bintreep nat) (x : stream nat * stream nat) :=
    bfold (inr (
      head (fst x) - head (snd x),
      (self (tail (snd x), tail (fst x)),
      self (tail (snd x), tail (fst x)))
    )).
  Parameter alternatingsub : stream nat * stream nat -> bintreep nat.
  Parameter alternatingsub_fix :
    alternatingsubF alternatingsub = alternatingsub.
End BintreepAlternatingsubType.

Module BintreepAlternatingsubImpl.
Import BintreepImpl StreamImpl.

Definition alternatingsubF : streamR nat [*] streamR nat --> bintreepR nat ==> streamR nat [*] streamR nat --> bintreepR nat :=
  sfcompose (sfindep (bfold ⊚ cinr))
    (sfpair
      (sfindep ((cany (nat [*] nat) nat (fun x => fst x - snd x)) ⊚ (fproduct head head)))
      (sfcompose (sfindep (fpair cid cid))
        (sfcompose sfself (sfindep ((fproduct tail tail) ⊚ ccommutator))))
    ).
Definition alternatingsubP : streamR nat [*] streamR nat -P-> bintreepR nat :=
  uniformP (produce 0).
Hint Unfold alternatingsubP : cocounfold.
Program Definition alternatingsub : streamR nat [*] streamR nat --> bintreepR nat :=
  cfixpoint_so alternatingsubF alternatingsubP _.
Next Obligation. ii. codefault. Qed.
Lemma alternatingsub_so_one_productive : so_one_productive alternatingsubP alternatingsubF.
Proof. coauto. Qed.
Hint Resolve alternatingsub_so_one_productive : cocoprd.
Lemma alternatingsub_fix : alternatingsubF alternatingsub = alternatingsub.
Proof. coauto. Qed.
Lemma alternatingsub_prod : productive alternatingsubP alternatingsub.
Proof. coauto. Qed.
Global Opaque alternatingsub.
Hint Extern 0 (productive _ alternatingsub) => (aprd @alternatingsub_prod) : cocoprd.

End BintreepAlternatingsubImpl.

Module BintreepAlternatingsub : BintreepAlternatingsubType :=
  StreamImpl <+ BintreepImpl <+ BintreepBisimImpl <+ BintreepGrowingImpl <+ BintreepMapImpl <+ BintreepMaplImpl <+ BintreepAlternatingsubImpl.



Module Type BintreepAllType := BintreepAlternatingsubType.

Module BintreepAllImpl :=
  StreamImpl <+ BintreepImpl <+ BintreepBisimImpl <+ BintreepGrowingImpl <+ BintreepMapImpl <+ BintreepMaplImpl <+ BintreepAlternatingsubImpl.

Module BintreepAll : BintreepAllType :=
  BintreepAllImpl.

Close Scope cocosym_scope.