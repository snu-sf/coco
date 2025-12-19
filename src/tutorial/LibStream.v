Require Import coco.
Open Scope cocosym_scope.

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
Definition streamR (T : Type) : cRawU := ρ ⟬ T * (-) ⟭.
Arguments streamR : simpl never.
Definition stream T : Type := <[ streamR T ]>.
Arguments stream : simpl never.

Definition sunfold {T : Type} : streamR T --> T [*] streamR T :=
  (streamR T).(cunfoldU).
Definition sfold {T : Type} : T [*] streamR T --> streamR T :=
  (streamR T).(cfoldU).
Hint Unfold sunfold : cococonsdes.
Hint Unfold sfold : cococonsdes.

Lemma productive_sunfold {T : Type} : productive (uniformP (consume 1)) (@sunfold T).
Proof. coauto. Qed.
Lemma productive_sfold {T : Type} : productive (uniformP (produce 1)) (@sfold T).
Proof. coauto. Qed.
Hint Extern 0 (productive _ sunfold) => (aprd @productive_sunfold) : cocoprd.
Hint Extern 0 (productive _ sfold) => (aprd @productive_sfold) : cocoprd.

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

Definition head {T : Type} : streamR T --> T :=
  cfst ⊚ sunfold.
Definition tail {T : Type} : streamR T --> streamR T :=
  csnd ⊚ sunfold.
Definition cons {T : Type} : T [*] streamR T --> streamR T :=
  sfold.
Hint Unfold head : cococonsdes.
Hint Unfold tail : cococonsdes.
Hint Unfold cons : cococonsdes.

Lemma headcons_simpl {T : Type} (n : <[ T ]>) (s : <[ streamR T ]>) : head (cons ⦅n, s⦆) = n.
Proof. coauto. Qed.
Lemma tailcons_simpl {T : Type} (n : <[ T ]>) (s : <[ streamR T ]>) : tail (cons ⦅n, s⦆) = s.
Proof. coauto. Qed.
Lemma consheadtail_simpl {T : Type} (s : <[ streamR T ]>) : cons ⦅head s, tail s⦆ = s.
Proof. coauto. Qed.

Lemma productive_head {T : Type} : productive (uniformP (consume 1)) (@head T).
Proof. coauto. Qed.
Lemma productive_tail {T : Type} : productive (uniformP (consume 1)) (@tail T).
Proof. coauto. Qed.
Lemma productive_cons {T : Type} : productive (uniformP (produce 1)) (@cons T).
Proof. coauto. Qed.
Hint Extern 0 (productive _ head) => (aprd @productive_head) : cocoprd.
Hint Extern 0 (productive _ tail) => (aprd @productive_tail) : cocoprd.
Hint Extern 0 (productive _ cons) => (aprd @productive_cons) : cocoprd.

Lemma stream_bisim_then_eq {T : Type}
  (Q : <[ streamR T ]> -> <[ streamR T ]> -> Prop)
  (Q_cond : forall (s1 s2 : <[ streamR T ]>) (Q_rel : Q s1 s2),
    head s1 = head s2 /\ Q (tail s1) (tail s2)) :
  forall (s1 s2 : <[ streamR T ]>)
  (Q_rel : Q s1 s2),
  s1 = s2.
Proof. coauto. Qed.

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

Module Stream : StreamType :=
  StreamImpl.

Close Scope cocosym_scope.