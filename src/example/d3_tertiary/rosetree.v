Require Import coco.
Open Scope cocosym_scope.

Module Type RosetreeType.
  Parameter rosetree : Type -> Type.
  Parameter rfold : forall {T : Type}, T * List.list (rosetree T) -> rosetree T.
  Parameter runfold : forall {T : Type}, rosetree T -> T * List.list (rosetree T).
  Parameter head : forall {T : Type}, rosetree T -> T.
  Parameter tail : forall {T : Type}, rosetree T -> List.list (rosetree T).
  Parameter cons : forall {T : Type}, T * List.list (rosetree T) -> rosetree T.
  Parameter headcons_simpl : forall (T : Type) (n : T) (l : List.list (rosetree T)), head (cons (n, l)) = n.
  Parameter tailcons_simpl : forall (T : Type) (n : T) (l : List.list (rosetree T)), tail (cons (n, l)) = l.
  Parameter consheadtail_simpl : forall (T : Type) (r : rosetree T), cons (head r, tail r) = r.
  Parameter rosetree_bisim_then_eq : forall {T : Type}
    (Q : rosetree T -> rosetree T -> Prop)
    (Q_cond : forall (r1 r2 : rosetree T) (Q_rel : Q r1 r2),
      head r1 = head r2 /\ List.Forall2 Q (tail r1) (tail r2))
    (r1 r2 : rosetree T)
    (Q_rel : Q r1 r2),
    r1 = r2.
  Tactic Notation "cosimpl_rosetree" :=
    repeat match goal with
    | |- context[@head ?T (@cons _ ?s)] =>
      rewrite (@headcons_simpl T)
    | |- context[@tail ?T (@cons _ ?s)] =>
      rewrite (@tailcons_simpl T)
    | |- context[@cons ?T (@head _ ?s, @tail _ ?s)] =>
      rewrite (@consheadtail_simpl T)
    end.
  Tactic Notation "cosimpl_rosetree" "in" ident(H) :=
    repeat match type of H with
    | context[@head ?T (@cons _ ?s)] =>
      rewrite (@headcons_simpl T) in H
    | context[@tail ?T (@cons _ ?s)] =>
      rewrite (@tailcons_simpl T) in H
    | context[@cons ?T (@head _ ?s, @tail _ ?s)] =>
      rewrite (@consheadtail_simpl T) in H
    end.
End RosetreeType.

(* Implementation Module for Rosetree *)
Module RosetreeImpl.

Definition rosetreeR (T : Type) : cRawU := ρ ⟬ T * list (-) ⟭.
Arguments rosetreeR : simpl never.
Definition rosetree T : Type := <[ rosetreeR T ]>.
Arguments rosetree : simpl never.

Definition rfold {T : Type} : T [*] ([list] (rosetreeR T)) --> rosetreeR T :=
  (rosetreeR T).(cfoldU).
Definition runfold {T : Type} : rosetreeR T --> T [*] ([list] (rosetreeR T)) :=
  (rosetreeR T).(cunfoldU).
Hint Unfold rfold : cococonsdes.
Hint Unfold runfold : cococonsdes.

Lemma productive_rfold {T : Type} : productive (uniformP (produce 1)) (@rfold T).
Proof. coauto. Qed.
Lemma productive_runfold {T : Type} : productive (uniformP (consume 1)) (@runfold T).
Proof. coauto. Qed.
Hint Extern 0 (productive _ rfold) => (aprd productive_rfold) : cocoprd.
Hint Extern 0 (productive _ runfold) => (aprd productive_runfold) : cocoprd.

Lemma rosetree_bisim_then_eq_base : forall {T : Type}
  (Q : rosetree T -> rosetree T -> Prop)
  (Q_cond : forall (r1 r2 : rosetree T) (Q_rel : Q r1 r2),
    match (runfold r1), (runfold r2) with
    | (h1, t1), (h2, t2) =>
      h1 = h2 /\ List.Forall2 Q t1 t2
    end)
  (r1 r2 : rosetree T)
  (Q_rel : Q r1 r2),
  r1 = r2.
Proof. coauto. Qed.

Definition head {T : Type} : rosetreeR T --> T :=
  cfst ⊚ runfold.
Definition tail {T : Type} : rosetreeR T --> [list] (rosetreeR T) :=
  csnd ⊚ runfold.
Definition cons {T : Type} : T [*] ([list] (rosetreeR T)) --> rosetreeR T :=
  rfold.
Hint Unfold head : cococonsdes.
Hint Unfold tail : cococonsdes.
Hint Unfold cons : cococonsdes.

Lemma headcons_simpl {T : Type} : forall (n : <[ T ]>) (l : <[ [list] (rosetreeR T) ]>), head (cons ⦅n, l⦆) = n.
Proof. coauto. Qed.
Lemma tailcons_simpl {T : Type} : forall (n : <[ T ]>) (l : <[ [list] (rosetreeR T) ]>), tail (cons ⦅n, l⦆) = l.
Proof. coauto. Qed.
Lemma consheadtail_simpl {T : Type} : forall (r : <[ rosetreeR T ]>), cons ⦅head r, tail r⦆ = r.
Proof. coauto. Qed.

Lemma productive_head {T : Type} : productive (uniformP (consume 1)) (@head T).
Proof. coauto. Qed.
Lemma productive_tail {T : Type} : productive (uniformP (consume 1)) (@tail T).
Proof. coauto. Qed.
Lemma productive_cons {T : Type} : productive (uniformP (produce 1)) (@cons T).
Proof. coauto. Qed.
Hint Extern 0 (productive _ head) => (aprd productive_head) : cocoprd.
Hint Extern 0 (productive _ tail) => (aprd productive_tail) : cocoprd.
Hint Extern 0 (productive _ cons) => (aprd productive_cons) : cocoprd.

Lemma rosetree_bisim_then_eq : forall {T : Type}
  (Q : rosetree T -> rosetree T -> Prop)
  (Q_cond : forall (r1 r2 : rosetree T) (Q_rel : Q r1 r2),
    head r1 = head r2 /\ List.Forall2 Q (tail r1) (tail r2))
  (r1 r2 : rosetree T)
  (Q_rel : Q r1 r2),
  r1 = r2.
Proof. coauto. Qed.

Tactic Notation "cosimpl_rosetree" :=
  repeat match goal with
  | |- context[@head ?T (@cons _ ?s)] =>
    rewrite (@headcons_simpl T)
  | |- context[@tail ?T (@cons _ ?s)] =>
    rewrite (@tailcons_simpl T)
  | |- context[@cons ?T ⦅@head _ ?s, @tail _ ?s⦆] =>
    rewrite (@consheadtail_simpl T)
  end.
Tactic Notation "cosimpl_rosetree" "in" ident(H) :=
  repeat match type of H with
  | context[@head ?T (@cons _ ?s)] =>
    rewrite (@headcons_simpl T) in H
  | context[@tail ?T (@cons _ ?s)] =>
    rewrite (@tailcons_simpl T) in H
  | context[@cons ?T ⦅@head _ ?s, @tail _ ?s⦆] =>
    rewrite (@consheadtail_simpl T) in H
  end.

End RosetreeImpl.

Module Rosetree : RosetreeType :=
  RosetreeImpl.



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
    i. punfold Q_rel. inv Q_rel. des.
    split; ss.
    eapply forall2_impl; [| eauto].
    i. inv H0; ss.
  - depgen r2 r1. pcofix CIH; i.
    pfold. econs. subst. split; ss.
    eapply forall2_impl.
    + i. right. eapply CIH. exact H.
    + induction (tail r2); ss. econs; ss.
Qed.

End RosetreeBisimImpl.

Module RosetreeBisim : RosetreeBisimType :=
  RosetreeImpl <+ RosetreeBisimImpl.



Module Type RosetreeMapType <: RosetreeType.
  Include RosetreeBisimType.
  Definition mapF {T1 T2} (g : T1 -> T2)
    (self : rosetree T1 -> rosetree T2) (x : rosetree T1) :=
    cons (g (head x), (List.map self) (tail x)).
  Parameter map : forall {T1 T2} (g : T1 -> T2), rosetree T1 -> rosetree T2.
  Parameter map_fix : forall {T1 T2} (g : T1 -> T2), mapF g (map g) = map g.
End RosetreeMapType.

Module RosetreeMapImpl.
Import RosetreeImpl.

Definition mapF {T1 T2 : Type} (g : T1 --> T2) : rosetreeR T1 --> rosetreeR T2 ==> rosetreeR T1 --> rosetreeR T2 :=
  sfcompose (sfindep cons)
    (sfpair (sfindep (cany T1 T2 g ⊚ head)) (sfcompose (sflmap sfself) (sfindep tail))).
Definition mapP {T1 T2} : rosetreeR T1 -P-> rosetreeR T2 :=
  uniformP (produce 0).
Hint Unfold mapP : cocounfold.
Program Definition map {T1 T2} g : rosetreeR T1 --> rosetreeR T2 :=
  cfixpoint_so (mapF g) mapP _.
Next Obligation. ii. codefault. Qed.
Lemma map_so_one_productive {T1 T2} g : so_one_productive mapP (@mapF T1 T2 g).
Proof. coauto. Qed.
Hint Resolve map_so_one_productive : cocoprd.
Lemma map_fix {T1 T2} g : @mapF T1 T2 g (map g) = map g.
Proof. coauto. Qed.
Lemma map_prod {T1 T2} g : productive mapP (@map T1 T2 g).
Proof. coauto. Qed.
Global Opaque map.
Hint Extern 0 (productive _ (map _)) => (aprd map_prod) : cocoprd.

End RosetreeMapImpl.

Module RosetreeMap : RosetreeMapType :=
  RosetreeImpl <+ RosetreeBisimImpl <+ RosetreeMapImpl.



Module Type RosetreeGrowingType <: RosetreeType.
  Include RosetreeMapType.
  Definition growingF (g : nat -> nat) (self : nat -> rosetree nat) (n : nat) :=
    cons (n, List.map self (List.map g (List.seq 0 n))).
  Parameter growing : forall (g : nat -> nat), nat -> rosetree nat.
  Parameter growing_fix : forall (g : nat -> nat), growingF g (growing g) = growing g.
End RosetreeGrowingType.

Module RosetreeGrowingImpl.
Import RosetreeImpl.
Definition growingF (g : nat --> nat) : nat --> rosetreeR nat ==> nat --> rosetreeR nat :=
  sfcompose (sfindep cons) (sfpair (sfindep (cid)) (sfcompose (sflmap sfself) (sfindep ((flmap (cany nat nat g)) ⊚ (cany nat ([list] nat) (List.seq 0)))))).
Definition growingP : nat -P-> rosetreeR nat :=
  trivialP.
Hint Unfold growingP : cocounfold.
Program Definition growing g : nat --> rosetreeR nat :=
  cfixpoint_so (growingF g) (growingP) _.
Next Obligation. ii. codefault. Qed.
Lemma growing_so_one_productive g : so_one_productive (growingP) (growingF g).
Proof. coauto. Qed.
Hint Resolve growing_so_one_productive : cocoprd.
Lemma growing_fix g : growingF g (growing g) = growing g.
Proof. coauto. Qed.
Global Opaque growing.

End RosetreeGrowingImpl.

Module RosetreeGrowing : RosetreeGrowingType :=
  RosetreeImpl <+ RosetreeBisimImpl <+ RosetreeMapImpl <+ RosetreeGrowingImpl.



Module Type RosetreeAllType := RosetreeGrowingType.

Module RosetreeAllImpl :=
  RosetreeImpl <+ RosetreeBisimImpl <+ RosetreeMapImpl <+ RosetreeGrowingImpl.

Module RosetreeAll : RosetreeAllType :=
  RosetreeAllImpl.

Close Scope cocosym_scope.