Require Import coco.
Open Scope cocosym_scope.

(* dnstream for stream with dual nil *)
Module Type DnstreamType.
  Parameter dnstream : Type -> Type.
  Parameter dunfold : forall {T : Type}, dnstream T -> (unit + unit + T * dnstream T).
  Parameter dfold : forall {T : Type}, (unit + unit + T * dnstream T) -> dnstream T.
  Parameter dunfolddfold_simpl : forall (T : Type) (b : unit + unit + T * dnstream T), dunfold (dfold b) = b.
  Parameter dfolddunfold_simpl : forall (T : Type) (b : dnstream T), dfold (dunfold b) = b.
  Parameter dnstream_bisim_then_eq : forall {T : Type}
    (Q : dnstream T -> dnstream T -> Prop)
    (Q_cond : forall (d1 d2 : dnstream T) (Q_rel : Q d1 d2),
      match dunfold d1, dunfold d2 with
      | inl (inl _), inl (inl _) => True
      | inl (inr _), inl (inr _) => True
      | inr nt1, inr nt2 => fst nt1 = fst nt2 /\ Q (snd nt1) (snd nt2)
      | _, _ => False
      end)
    (d1 d2 : dnstream T)
    (Q_rel : Q d1 d2),
    d1 = d2.
  Tactic Notation "cosimpl_dnstream" :=
    repeat match goal with
    | |- context[@dfold ?T (@dunfold _ ?s)] =>
      rewrite (dfolddunfold_simpl T)
    | |- context[@dunfold ?T (@dfold _ ?s)] =>
      rewrite (dunfolddfold_simpl T)
    end.
  Tactic Notation "cosimpl_dnstream" "in" ident(H) :=
    repeat match type of H with
    | context[@dfold ?T (@dunfold _ ?s)] =>
      rewrite (dfolddunfold_simpl T) in H
    | context[@dunfold ?T (@dfold _ ?s)] =>
      rewrite (dunfolddfold_simpl T) in H
    end.
End DnstreamType.

Module DnstreamImpl.
Definition dnstreamR (T : Type) : cRawU := ρ ⟬ unit + unit + T * (-) ⟭.
Arguments dnstreamR : simpl never.
Definition dnstream T := <[ dnstreamR T ]>.
Arguments dnstream : simpl never.

Definition dunfold {T : Type} : dnstreamR T --> unit [+] unit [+] T [*] dnstreamR T :=
  (dnstreamR T).(cunfoldU).
Definition dfold {T : Type} : unit [+] unit [+] T [*] dnstreamR T --> dnstreamR T :=
  (dnstreamR T).(cfoldU).
Hint Unfold dunfold : cococonsdes.
Hint Unfold dfold : cococonsdes.

Lemma dunfolddfold_simpl {T : Type} : forall (d : <[ unit [+] unit [+] T [*] dnstreamR T ]>), dunfold (dfold d) = d.
Proof. coauto. Qed.
Lemma dfolddunfold_simpl {T : Type} : forall (d : <[ dnstreamR T ]>), dfold (dunfold d) = d.
Proof. coauto. Qed.

Lemma productive_dunfold {T : Type} : productive (uniformP (consume 1)) (@dunfold T).
Proof. coauto. Qed.
Lemma productive_dfold {T : Type} : productive (uniformP (produce 1)) (@dfold T).
Proof. coauto. Qed.
Hint Extern 0 (productive _ dunfold) => (aprd @productive_dunfold) : cocoprd.
Hint Extern 0 (productive _ dfold) => (aprd @productive_dfold) : cocoprd.

Lemma dnstream_bisim_then_eq {T : Type}
  (Q : <[ dnstreamR T ]> -> <[ dnstreamR T ]> -> Prop)
  (Q_cond : forall (d1 d2 : <[ dnstreamR T ]>) (Q_rel : Q d1 d2),
    match (dunfold d1), (dunfold d2) with
    | inl (inl _), inl (inl _) => True
    | inl (inr _), inl (inr _) => True
    | inr nt1, inr nt2 => fst nt1 = fst nt2 /\ Q (snd nt1) (snd nt2)
    | _, _ => False
    end) :
  forall (d1 d2 : <[ dnstreamR T ]>) (Q_rel : Q d1 d2),
  d1 = d2.
Proof. coauto. Qed.

Global Opaque dunfold dfold.

Tactic Notation "cosimpl_dnstream" :=
  repeat match goal with
  | |- context[@dfold ?T (@dunfold _ ?s)] =>
    rewrite (dfolddunfold_simpl T)
  | |- context[@dunfold ?T (@dfold _ ?s)] =>
    rewrite (dunfolddfold_simpl T)
  end.
Tactic Notation "cosimpl_dnstream" "in" ident(H) :=
  repeat match type of H with
  | context[@dfold ?T (@dunfold _ ?s)] =>
    rewrite (dfolddunfold_simpl T) in H
  | context[@dunfold ?T (@dfold _ ?s)] =>
    rewrite (dunfolddfold_simpl T) in H
  end.

End DnstreamImpl.

Module Dnstream : DnstreamType :=
  DnstreamImpl.



Module Type DnstreamBisimType <: DnstreamType.
  Include DnstreamType.
  Variant _dnstream_bisim {T : Type} self :
    (unit + unit + T * dnstream T) -> (unit + unit + T * dnstream T) -> Prop :=
  | _dnstream_bisim0 : _dnstream_bisim self (inl (inl tt)) (inl (inl tt))
  | _dnstream_bisim1 : _dnstream_bisim self (inl (inr tt)) (inl (inr tt))
  | _dnstream_bisim2 v1 v2 d1 d2
    (dnstream_bisim_Gen : v1 = v2 /\ self d1 d2) :
    _dnstream_bisim self (inr (v1, d1)) (inr (v2, d2)).
  Variant dnstream_bisim_gen {T : Type} self :
      dnstream T -> dnstream T -> Prop :=
    | _dnstream_bisim_gen' d1 d2
      (dnstream_bisim_Gen0 :  _dnstream_bisim self (dunfold d1) (dunfold d2)) :
      dnstream_bisim_gen self d1 d2.
  Parameter dnstream_bisim_mon : forall {T : Type}, monotone2 (@dnstream_bisim_gen T).
  Hint Resolve dnstream_bisim_mon: paco.
  Definition dnstream_bisim {T : Type} : dnstream T -> dnstream T -> Prop :=
    paco2 (@dnstream_bisim_gen T) bot2.
  Parameter dnstream_bisim_eq : forall (T : Type) (d1 d2 : dnstream T),
    dnstream_bisim d1 d2 <-> d1 = d2.
End DnstreamBisimType.

Module DnstreamBisimImpl.
Import DnstreamImpl.

Variant _dnstream_bisim {T : Type} self :
  <[ unit [+] unit [+] T [*] dnstreamR T ]> -> <[ unit [+] unit [+] T [*] dnstreamR T ]> -> Prop :=
| _dnstream_bisim0 : _dnstream_bisim self (cinl (cinl ↑tt)) (cinl (cinl ↑tt))
| _dnstream_bisim1 : _dnstream_bisim self (cinl (cinr ↑tt)) (cinl (cinr ↑tt))
| _dnstream_bisim2 v1 v2 d1 d2
  (dnstream_bisim_Gen : v1 = v2 /\ self d1 d2) :
  _dnstream_bisim self (cinr ⦅v1, d1⦆) (cinr ⦅v2, d2⦆).
Variant dnstream_bisim_gen {T : Type} self :
    <[ dnstreamR T ]> -> <[ dnstreamR T ]> -> Prop :=
  | _dnstream_bisim_gen' d1 d2
    (dnstream_bisim_Gen0 :  _dnstream_bisim self (dunfold d1) (dunfold d2)) :
    dnstream_bisim_gen self d1 d2.
Lemma dnstream_bisim_mon : forall {T : Type}, monotone2 (@dnstream_bisim_gen T).
Proof.
  unfold monotone2. i. induction IN.
  depdes dnstream_bisim_Gen0; econs; rewrite <- x; rewrite <- x0; econs.
  des. split; eauto.
Qed.
Hint Resolve dnstream_bisim_mon: paco.
Definition dnstream_bisim {T : Type} : <[ dnstreamR T ]> -> <[ dnstreamR T ]> -> Prop :=
  paco2 (@dnstream_bisim_gen T) bot2.
Lemma dnstream_bisim_eq : forall (T : Type) (d1 d2 : <[ dnstreamR T ]>),
  dnstream_bisim d1 d2 <-> d1 = d2.
Proof.
  split; i.
  - apply (dnstream_bisim_then_eq dnstream_bisim); auto.
    i. punfold Q_rel. inv Q_rel.
    depdes dnstream_bisim_Gen0; rewrite <- x, <- x0; ss.
    des. splits; ss.
    depdes dnstream_bisim_Gen0; ss.
  - depgen d2 d1. pcofix CIH; i.
    pfold. econs. subst.
    destruct (dunfold d2).
    + destruct c.
      * destruct c. econs.
      * destruct c. econs.
    + destruct c. econs.
      splits; ss; right; eauto.
Qed.

End DnstreamBisimImpl.

Module DnstreamBisim : DnstreamBisimType :=
  DnstreamImpl <+ DnstreamBisimImpl.



Module Type DnstreamMapType <: DnstreamType.
  Include DnstreamType.
  Definition mapF {T1 T2} (g : T1 -> T2)
    (self : dnstream T1 -> dnstream T2) (x : dnstream T1) :=
    dfold (
      match dunfold x with
      | inl u => inl u
      | inr vd => inr (g (fst vd), (self (snd vd)))
      end).
  Parameter map : forall {T1 T2} (g : T1 -> T2), dnstream T1 -> dnstream T2.
  Parameter map_fix : forall {T1 T2} (g : T1 -> T2),
    mapF g (map g) = map g.
End DnstreamMapType.

Module DnstreamMapImpl.
Import DnstreamImpl.

Definition mapF {T1 T2 : Type} (g : T1 --> T2) : dnstreamR T1 --> dnstreamR T2 ==> dnstreamR T1 --> dnstreamR T2 :=
  sfcompose (sfindep dfold)
    (sfcompose
      (sfcoproduct
        (sfindep cid)
        (sfproduct (sfindep (cany T1 T2 g)) (sfself))
      )
      (sfindep dunfold)).
Definition mapP {T1 T2} : dnstreamR T1 -P-> dnstreamR T2 :=
  uniformP (produce 0).
Hint Unfold mapP : cocounfold.
Program Definition map {T1 T2} g : dnstreamR T1 --> dnstreamR T2 :=
  cfixpoint_so (mapF g) mapP _.
Next Obligation. coauto. Qed.
Lemma map_so_one_productive {T1 T2} g : so_one_productive mapP (@mapF T1 T2 g).
Proof. coauto. Qed.
Hint Resolve map_so_one_productive : cocoprd.
Lemma map_fix {T1 T2} g : @mapF T1 T2 g (map g) = map g.
Proof. coauto. Qed.
Lemma map_prod {T1 T2} g : productive mapP (@map T1 T2 g).
Proof. coauto. Qed.
Global Opaque map.
Hint Extern 0 (productive _ (map _)) => (aprd map_prod) : cocoprd.

End DnstreamMapImpl.

Module DnstreamMap : DnstreamMapType :=
  DnstreamImpl <+ DnstreamBisimImpl <+ DnstreamMapImpl.



Module Type DnstreamAllType := DnstreamType.

Module DnstreamAllImpl :=
  DnstreamImpl <+ DnstreamBisimImpl <+ DnstreamMapImpl.

Module DnstreamAll : DnstreamAllType :=
  DnstreamAllImpl.

Close Scope cocosym_scope.