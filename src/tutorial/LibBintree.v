Require Import coco.
Open Scope cocosym_scope.


Module Type BintreeType.
  Parameter bintree : Type -> Type.
  Parameter bhead : forall {T : Type}, bintree T -> T.
  Parameter bleft : forall {T : Type}, bintree T -> bintree T.
  Parameter bright : forall {T : Type}, bintree T -> bintree T.
  Parameter bcons : forall {T : Type}, (T * bintree T * bintree T) -> bintree T.
  Parameter bheadbcons_simpl : forall (T : Type) (n : T) (l r : bintree T), bhead (bcons (n, l, r)) = n.
  Parameter bleftbcons_simpl : forall (T : Type) (n : T) (l r : bintree T), bleft (bcons (n, l, r)) = l.
  Parameter brightbcons_simpl : forall (T : Type) (n : T) (l r : bintree T), bright (bcons (n, l, r)) = r.
  Parameter bconsbunfold_simpl : forall (T : Type) (b : bintree T), bcons (bhead b, bleft b, bright b) = b.
  Parameter bintree_bisim_then_eq : forall {T : Type}
    (Q : bintree T -> bintree T -> Prop)
    (Q_cond : forall (b1 b2 : bintree T) (Q_rel : Q b1 b2),
      bhead b1 = bhead b2 /\ Q (bleft b1) (bleft b2) /\ Q (bright b1) (bright b2))
    (b1 b2 : bintree T)
    (Q_rel : Q b1 b2),
    b1 = b2.
  Tactic Notation "cosimpl_bintree" :=
    repeat match goal with
    | |- context[@bhead ?T (@bcons _ ?b)] =>
      rewrite (@bheadbcons_simpl T)
    | |- context[@bleft ?T (@bcons _ ?b)] =>
      rewrite (@bleftbcons_simpl T)
    | |- context[@bright ?T (@bcons _ ?b)] =>
      rewrite (@brightbcons_simpl T)
    | |- context[@bcons ?T (@bhead _ ?b, @bleft _ ?b, @bright _ ?b)] =>
      rewrite (@bconsbunfold_simpl T)
    end.
  Tactic Notation "cosimpl_bintree" "in" ident(H) :=
    repeat match type of H with
    | context[@bhead ?T (@bcons _ ?b)] =>
      rewrite (@bheadbcons_simpl T) in H
    | context[@bleft ?T (@bcons _ ?b)] =>
      rewrite (@bleftbcons_simpl T) in H
    | context[@bright ?T (@bcons _ ?b)] =>
      rewrite (@brightbcons_simpl T) in H
    | context[@bcons ?T (@bhead _ ?b, @bleft _ ?b, @bright _ ?b)] =>
      rewrite (@bconsbunfold_simpl T) in H
    end.
End BintreeType.

Module BintreeImpl.

Definition bintreeR (T : Type) : cRawU := ρ ⟬ T * (-) * (-) ⟭.
Arguments bintreeR : simpl never.
Definition bintree T : Type := <[ bintreeR T ]>.
Arguments bintree : simpl never.

Definition bunfold {T : Type} : bintreeR T --> T [*] bintreeR T [*] bintreeR T :=
  (bintreeR T).(cunfoldU).
Definition bfold {T : Type} : T [*] bintreeR T [*] bintreeR T --> bintreeR T :=
  (bintreeR T).(cfoldU).
Hint Unfold bunfold : cococonsdes.
Hint Unfold bfold : cococonsdes.

Lemma bunfoldbfold_simpl {T : Type} (b : <[ T [*] bintreeR T [*] bintreeR T ]>) : bunfold (bfold b) = b.
Proof. coauto. Qed.
Lemma bfoldbunfold_simpl {T : Type} (b : <[ bintreeR T ]>) : bfold (bunfold b) = b.
Proof. coauto. Qed.

Lemma productive_bunfold {T : Type} : productive (uniformP (consume 1)) (@bunfold T).
Proof. coauto. Qed.
Lemma productive_bfold {T : Type} : productive (uniformP (produce 1)) (@bfold T).
Proof. coauto. Qed.
Hint Extern 0 (productive _ bunfold) => (aprd @productive_bunfold) : cocoprd.
Hint Extern 0 (productive _ bfold) => (aprd @productive_bfold) : cocoprd.

Definition bhead {T : Type} : bintreeR T --> T :=
  cfst ⊚ cfst ⊚ bunfold.
Definition bleft {T : Type} : bintreeR T --> bintreeR T :=
  csnd ⊚ cfst ⊚ bunfold.
Definition bright {T : Type} : bintreeR T --> bintreeR T :=
  csnd ⊚ bunfold.
Definition bcons {T : Type} : T [*] bintreeR T [*] bintreeR T --> bintreeR T :=
  bfold.
Hint Unfold bhead : cococonsdes.
Hint Unfold bleft : cococonsdes.
Hint Unfold bright : cococonsdes.
Hint Unfold bcons : cococonsdes.

Lemma bheadbcons_simpl {T : Type} (n : <[ T ]>) (l r : <[ bintreeR T ]>) : bhead (bcons ⦅n, l, r⦆) = n.
Proof. coauto. Qed.
Lemma bleftbcons_simpl {T : Type} (n : <[ T ]>) (l r : <[ bintreeR T ]>) : bleft (bcons ⦅n, l, r⦆) = l.
Proof. coauto. Qed.
Lemma brightbcons_simpl {T : Type} (n : <[ T ]>) (l r : <[ bintreeR T ]>) : bright (bcons ⦅n, l, r⦆) = r.
Proof. coauto. Qed.
Lemma bconsbunfold_simpl {T : Type} (b : <[ bintreeR T ]>) : bcons ⦅bhead b, bleft b, bright b⦆ = b.
Proof. coauto. Qed.

Lemma productive_bhead {T : Type} : productive (uniformP (consume 1)) (@bhead T).
Proof. coauto. Qed.
Lemma productive_bleft {T : Type} : productive (uniformP (consume 1)) (@bleft T).
Proof. coauto. Qed.
Lemma productive_bright {T : Type} : productive (uniformP (consume 1)) (@bright T).
Proof. coauto. Qed.
Lemma productive_bcons {T : Type} : productive (uniformP (produce 1)) (@bcons T).
Proof. coauto. Qed.
Hint Extern 0 (productive _ bhead) => (aprd @productive_bhead) : cocoprd.
Hint Extern 0 (productive _ bleft) => (aprd @productive_bleft) : cocoprd.
Hint Extern 0 (productive _ bright) => (aprd @productive_bright) : cocoprd.
Hint Extern 0 (productive _ bcons) => (aprd @productive_bcons) : cocoprd.

Lemma bintree_bisim_then_eq {T : Type}
  (Q : <[ bintreeR T ]> -> <[ bintreeR T ]> -> Prop)
  (Q_cond : forall (b1 b2 : <[ bintreeR T ]>) (Q_rel : Q b1 b2),
    bhead b1 = bhead b2 /\ Q (bleft b1) (bleft b2) /\ Q (bright b1) (bright b2)) :
  forall (b1 b2 : <[ bintreeR T ]>) (Q_rel : Q b1 b2),
  b1 = b2.
Proof. coauto. Qed.

Global Opaque bhead bleft bright bcons.

Tactic Notation "cosimpl_bintree" :=
  repeat match goal with
  | |- context[@bhead ?T (@bcons _ ?b)] =>
    rewrite (@bheadbcons_simpl T)
  | |- context[@bleft ?T (@bcons _ ?b)] =>
    rewrite (@bleftbcons_simpl T)
  | |- context[@bright ?T (@bcons _ ?b)] =>
    rewrite (@brightbcons_simpl T)
  | |- context[@bcons ?T ⦅@bhead _ ?b, @bleft _ ?b, @bright _ ?b⦆] =>
    rewrite (@bconsbunfold_simpl T)
  end.
Tactic Notation "cosimpl_bintree" "in" ident(H) :=
  repeat match type of H with
  | context[@bhead ?T (@bcons _ ?b)] =>
    rewrite (@bheadbcons_simpl T) in H
  | context[@bleft ?T (@bcons _ ?b)] =>
    rewrite (@bleftbcons_simpl T) in H
  | context[@bright ?T (@bcons _ ?b)] =>
    rewrite (@brightbcons_simpl T) in H
  | context[@bcons ?T ⦅@bhead _ ?b, @bleft _ ?b, @bright _ ?b⦆] =>
    rewrite (@bconsbunfold_simpl T) in H
  end.

End BintreeImpl.

Module Bintree : BintreeType :=
  BintreeImpl.

Close Scope cocosym_scope.