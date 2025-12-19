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



Require Import stream.
Open Scope cocosym_scope.

Module Type BintreeBfsSbtType <: BintreeType.
  Include BintreeType <+ StreamAllType.

  (* bfs for Breadth-First Tree Labeling *)
  Definition bfs1F {T : Type}
    (self : stream (stream T) -> bintree T) (x : stream (stream T)) : bintree T :=
    bcons (head (head x), self (tail x), self (bfs2 (tail x))).
  Parameter bfs1 : forall {T : Type}, stream (stream T) -> bintree T.
  Parameter bfs1_fix : forall {T}, @bfs1F T bfs1 = bfs1.
  Definition bfsF {T : Type}
    (self : stream (stream T) -> bintree T * stream (stream T)) (x : stream (stream T)) : bintree T * stream (stream T) :=
    (bcons (head (head x), 
      fst (self (tail x)), 
      fst (self (snd (self (tail x))))), 
    cons (tail (head x), 
      snd (self (snd (self (tail x)))))).
  Parameter bfs : forall {T : Type}, stream (stream T) -> bintree T * stream (stream T).
  Parameter bfs_fix : forall {T}, @bfsF T bfs = bfs.
  Definition bf {T : Type} (x : stream T) : bintree T :=
    bfs1 (cons (x, labels x)).

  (* sbt for Stern-Brocot Tree *)
  Definition bmapF {T : Type} (g : T -> T)
    (self : bintree T -> bintree T) (x : bintree T) : bintree T :=
    bcons (g (bhead x), self (bleft x), self (bright x)).
  Parameter bmap : forall {T : Type}, (T -> T) -> bintree T -> bintree T.
  Parameter bmap_fix : forall {T : Type} (g : T -> T), bmapF g (bmap g) = bmap g.
  Definition sbtsuc : bintree frac -> bintree frac := bmap frnxt.
  Definition sbtinv : bintree frac -> bintree frac := bmap frswap.
  Definition stern_brocotF
    (self : bintree frac) : bintree frac :=
    bcons ((1, 1), sbtinv (sbtsuc (sbtinv self)), sbtsuc self).
  Parameter stern_brocot : bintree frac.
  Parameter stern_brocot_fix : stern_brocotF stern_brocot = stern_brocot.
  Definition chopF {T : Type}
    (self : bintree T -> bintree T) (x : bintree T) : bintree T :=
    bcons (bhead (bleft x), bright x, self (bleft x)).
  Parameter chop : forall {T}, bintree T -> bintree T.
  Parameter chop_fix : forall {T}, @chopF T chop = chop.
  Definition streamizeF {T : Type}
    (self : bintree T -> stream T) (x : bintree T) : stream T :=
    cons (bhead x, self (chop x)).
  Parameter streamize : forall {T}, bintree T -> stream T.
  Parameter streamize_fix : forall {T}, @streamizeF T streamize = streamize.
  Definition birdF
    (self : bintree frac) : bintree frac :=
    bcons ((1, 1), sbtinv (sbtsuc self), sbtsuc (sbtinv self)).
  Parameter bird : bintree frac.
  Parameter bird_fix : birdF bird = bird.
  Definition sbtuniq2F
    (self : bintree frac) : bintree frac :=
    bcons ((1, 1), sbtsuc (sbtinv self), sbtinv (sbtsuc self)).
End BintreeBfsSbtType.

Module BintreeBfsSbtImpl.
Import BintreeImpl StreamAllImpl.

Definition bfs1F {T : Type} : streamR (stream T) --> bintreeR T ==> streamR (stream T) --> bintreeR T :=
  sfcompose (sfindep bcons)
    (sfpair (sfpair (sfindep (↯head ⊚ head)) (sfcompose sfself (sfindep tail))) (sfcompose sfself (sfindep (bfs2 ⊚ tail)))).
Definition bfs1P {T} : streamR (stream T) -P-> bintreeR T :=
  uniformP (produce 0).
Hint Unfold bfs1P : cocounfold.
Program Definition bfs1 {T} : streamR (stream T) --> bintreeR T :=
  cfixpoint_so (bfs1F) (bfs1P) _.
Next Obligation. unfold stream. coauto. Qed.
Lemma bfs1_so_one_productive {T} : so_one_productive (bfs1P) (@bfs1F T).
Proof. coauto. Qed.
Hint Resolve bfs1_so_one_productive : cocoprd.
Lemma bfs1_fix {T} : @bfs1F T bfs1 = bfs1.
Proof. coauto. Qed.
Lemma bfs1_prod {T} : productive (bfs1P) (@bfs1 T).
Proof. coauto. Qed.
Global Opaque bfs1.
Hint Extern 0 (productive _ bfs1) => (aprd @bfs1_prod) : cocoprd.

Definition bfsF {T : Type} : streamR (stream T) --> bintreeR T [*] streamR (stream T) ==> streamR (stream T) --> bintreeR T [*] streamR (stream T) :=
  sfpair
    (sfcompose (sfindep bcons)
      (sfpair 
        (sfpair (sfindep (↯head ⊚ head)) 
          (sfcompose (sfindep cfst) (sfcompose sfself (sfindep tail))))
        (sfcompose (sfindep cfst) (sfcompose sfself 
          (sfcompose (sfindep csnd) (sfcompose sfself (sfindep tail))))))
    )
    (sfcompose (sfindep cons)
      (sfpair 
        (sfindep (↯tail ⊚ head)) 
        (sfcompose (sfindep csnd) (sfcompose sfself 
          (sfcompose (sfindep csnd) (sfcompose sfself (sfindep tail))))))
    ).
Definition bfsP {T} : streamR (stream T) -P-> bintreeR T [*] streamR (stream T) :=
  uniformP (produce 0).
Hint Unfold bfsP : cocounfold.
Program Definition bfs {T} : streamR (stream T) --> bintreeR T [*] streamR (stream T) :=
  cfixpoint_so (bfsF) (bfsP) _.
Next Obligation. unfold stream. coauto. Qed.
Lemma bfs_so_one_productive {T} : so_one_productive (bfsP) (@bfsF T).
Proof. coauto. Qed.
Hint Resolve bfs_so_one_productive : cocoprd.
Lemma bfs_fix {T} : @bfsF T bfs = bfs.
Proof. coauto. Qed.
Lemma bfs_prod {T} : productive (bfsP) (@bfs T).
Proof. coauto. Qed.
Global Opaque bfs.
Hint Extern 0 (productive _ bfs) => (aprd @bfs_prod) : cocoprd.

Definition bmapF {T : Type} (g : T --> T) : bintreeR T --> bintreeR T ==> bintreeR T --> bintreeR T :=
  (λ- bcons) ⊚2 ((λ- (↯g ⊚ bhead)) ⊗2 (sfself ⊚2 (λ- bleft)) ⊗2 (sfself ⊚2 (λ- bright))).
Definition bmapP {T} : bintreeR T -P-> bintreeR T :=
  uniformP (produce 0).
Hint Unfold bmapP : cocounfold.
Program Definition bmap {T : Type} (g : T --> T) : bintreeR T --> bintreeR T :=  cfixpoint_so (bmapF g) (bmapP) _.
Next Obligation. coauto. Qed.
Lemma bmap_so_one_productive {T : Type} (g : T --> T) : so_one_productive (bmapP) (bmapF g).
Proof. coauto. Qed.
Hint Resolve bmap_so_one_productive : cocoprd.
Lemma bmap_fix {T : Type} (g : T --> T) : bmapF g (bmap g) = bmap g.
Proof. coauto. Qed.
Lemma bmap_prod {T : Type} (g : T --> T) : productive (bmapP) (bmap g).
Proof. coauto. Qed.
Global Opaque bmap.
Hint Extern 0 (productive _ (bmap _)) => (aprd @bmap_prod) : cocoprd.

Definition sbtsuc : bintreeR frac --> bintreeR frac := bmap frnxt.
Hint Unfold sbtsuc : cocounfold.
Definition sbtinv : bintreeR frac --> bintreeR frac := bmap frswap.
Hint Unfold sbtinv : cocounfold.

Definition stern_brocotF : bintreeR frac --> bintreeR frac :=
  bcons ⊚ (((Ⓒ ↑(1,1)) ⊗ (sbtinv ⊚ sbtsuc ⊚ sbtinv)) ⊗ sbtsuc).
Program Definition stern_brocot : <[ bintreeR frac ]> :=
  cfixpoint (stern_brocotF) _.
Next Obligation. coauto. Qed.
Lemma stern_brocot_fix : stern_brocotF (stern_brocot) = stern_brocot.
Proof. coauto. Qed.
Global Opaque stern_brocot.

Definition labels'F {T : Type} : stream T --> streamR (stream T) ==> stream T --> streamR (stream T) :=
  sfcompose (sfindep (csnd ⊚ bfs))
    (sfcompose (sfindep cons) (sfpair (sfindep cid) sfself)).
Definition labels'P {T} : stream T -P-> streamR (stream T) :=
  uniformP (produce 0).
Hint Unfold labels'P : cocounfold.
Program Definition labels' {T} : stream T --> streamR (stream T) :=
  cfixpoint_so (labels'F) (labels'P) _.
Next Obligation. coauto. Qed.
Lemma labels'_so_one_productive {T} : so_one_productive (labels'P) (@labels'F T).
Proof. coauto. Qed.
Hint Resolve labels'_so_one_productive : cocoprd.
Lemma labels'_fix {T} : @labels'F T labels' = labels'.
Proof. coauto. Qed.
Lemma labels'_prod {T} : productive (labels'P) (@labels' T).
Proof. coauto. Qed.
Global Opaque labels'.
Hint Extern 0 (productive _ labels') => (aprd @labels'_prod) : cocoprd.

Definition bf {T : Type} (x : stream T) : bintree T :=
  bfs1 (cons (x, labels x)).

Definition chopF {T : Type} : bintreeR T --> bintreeR T ==> bintreeR T --> bintreeR T :=
  sfcompose (sfindep bcons)
    (sfpair (sfindep ((bhead ⊚ bleft) ⊗ bright)) (sfcompose sfself (sfindep bleft))).
Definition chopP {T : Type} : bintreeR T -P-> bintreeR T :=
  trivialP.
Hint Unfold chopP : cocounfold.
Program Definition chop {T : Type} : bintreeR T --> bintreeR T :=
  cfixpoint_so (chopF) (chopP) _.
Next Obligation. coauto. Qed.
Lemma chop_so_one_productive {T : Type} : so_one_productive (chopP) (@chopF T).
Proof. coauto. Qed.
Hint Resolve chop_so_one_productive : cocoprd.
Lemma chop_fix {T : Type} : @chopF T chop = chop.
Proof. coauto. Qed.
Lemma chop_prod {T : Type} : productive (chopP) (@chop T).
Proof. coauto. Qed.
Global Opaque chop.
Hint Extern 0 (productive _ chop) => (aprd @chop_prod) : cocoprd.

Definition streamizeF {T : Type} : bintreeR T --> streamR T ==> bintreeR T --> streamR T :=
  sfcompose (sfindep cons)
    (sfpair (sfindep bhead) (sfcompose sfself (sfindep chop))).
Definition streamizeP {T : Type} : bintreeR T -P-> streamR T :=
  trivialP.
Hint Unfold streamizeP : cocounfold.
Program Definition streamize {T : Type} : bintreeR T --> streamR T :=
  cfixpoint_so (streamizeF) (streamizeP) _.
Next Obligation. coauto. Qed.
Lemma streamize_so_one_productive {T : Type} : so_one_productive (streamizeP) (@streamizeF T).
Proof. coauto. Qed.
Hint Resolve streamize_so_one_productive : cocoprd.
Lemma streamize_fix {T : Type} : @streamizeF T streamize = streamize.
Proof. coauto. Qed.
Lemma streamize_prod {T : Type} : productive (streamizeP) (@streamize T).
Proof. coauto. Qed.
Global Opaque streamize.
Hint Extern 0 (productive _ streamize) => (aprd @streamize_prod) : cocoprd.

Definition birdF : bintreeR frac --> bintreeR frac :=
  bcons ⊚ (((Ⓒ ↑(1,1)) ⊗ (sbtinv ⊚ sbtsuc)) ⊗ (sbtsuc ⊚ sbtinv)).
Program Definition bird : <[ bintreeR frac ]> :=
  cfixpoint (birdF) _.
Next Obligation. coauto. Qed.
Lemma bird_fix : birdF (bird) = bird.
Proof. coauto. Qed.
Global Opaque bird.

Definition sbtuniq2F : bintreeR frac --> bintreeR frac :=
  bcons ⊚ (((Ⓒ ↑(1,1)) ⊗ (sbtsuc ⊚ sbtinv)) ⊗ (sbtinv ⊚ sbtsuc)).
Program Definition sbtuniq2 : <[ bintreeR frac ]> :=
  cfixpoint (sbtuniq2F) _.
Next Obligation. coauto. Qed.
Lemma sbtuniq2_fix : sbtuniq2F sbtuniq2 = sbtuniq2.
Proof. coauto. Qed.

End BintreeBfsSbtImpl.

Module BintreeBfsSbt : BintreeBfsSbtType :=
  StreamAllImpl <+ BintreeImpl <+ BintreeBfsSbtImpl.



Module Type BintreeAllType := BintreeBfsSbtType.

Module BintreeAllImpl :=
  StreamAllImpl <+ BintreeImpl <+ BintreeBfsSbtImpl.

Module BintreeAll : BintreeAllType :=
  BintreeAllImpl.

Close Scope cocosym_scope.