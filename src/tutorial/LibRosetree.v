Require Import coco.
Open Scope cocosym_scope.

(* Base Module Type for Rosetree *)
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
    (Q_cond : forall (r1 r2 : rosetree T) (Q_rel : Q r1 r2), (head r1) = (head r2) /\ List.Forall2 Q (tail r1) (tail r2))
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

Close Scope cocosym_scope.