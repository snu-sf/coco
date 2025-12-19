Require Import sflib.
(* Axioms *)
From Coq Require Import FunctionalExtensionality.

Ltac feta :=
  repeat match goal with
  | H : context[(fun x => ?f x)] |- _ =>
    change (fun x => f x) with f in H
  | H : context[(fun x y => ?f x y)] |- _ =>
    change (fun x y => f x y) with f in H
  | H : context[(fun x y z => ?f x y z)] |- _ =>
    change (fun x y z => f x y z) with f in H
  | H : context[(fun x => ?f ?g x)] |- _ =>
    change (fun x => f g x) with (f g) in H
  | H : context[(fun x y => ?f ?g x y)] |- _ =>
    change (fun x y => f g x y) with (f g) in H
  | H : context[(fun x y z => ?f ?g x y z)] |- _ =>
    change (fun x y z => f g x y z) with (f g) in H
  | |- context[(fun x => ?f x)] =>
    change (fun x => f x) with f
  | |- context[(fun x y => ?f x y)] =>
    change (fun x y => f x y) with f
  | |- context[(fun x y z => ?f x y z)] =>
    change (fun x y z => f x y z) with f
  | H : ?f = ?g |- ?f ?c = ?g ?c =>
    pose (@f_equal _ _ _ _ H c);
    try solve [ss]
  end.

Tactic Notation "depdes_" ident(H) :=
  depdes H; try solve [auto; ss; do 3 (econs; try i; ss)].
Tactic Notation "depdes_" ident(H1) ident(H2) :=
  depdes H1 H2; try solve [auto; ss; do 3 (econs; try i; ss)].
Tactic Notation "depdes_" ident(H1) ident(H2) ident(H3) :=
  depdes H1 H2 H3; try solve [auto; ss; do 3 (econs; try i; ss)].

Ltac elimex :=
  repeat match goal with
    | H1 : exist ?m1 _ _ = ?e1, H2 : exist ?m2 _ _ = ?e1 |- _ =>
      rewrite <- H2 in H1; depdes_ H1
    | H1 : existT ?m1 _ _ = ?e1, H2 : existT ?m2 _ _ = ?e1 |- _ =>
      rewrite <- H2 in H1; depdes_ H1
    | H : exist ?m1 _ _ = exist ?m1 _ _ |- _ =>
      depdes_ H
    | H : existT ?m1 _ _ = existT ?m1 _ _ |- _ =>
      depdes_ H
  end.

Ltac elimex1 := let u := fresh "u" in let Hequ := fresh "Hequ" in
  match goal with
    | |- exist ?m1 _ _ = ?e1 =>
      remember e1 as u eqn: Hequ; destruct u; ss; try depdes_ Hequ; try apply f_equal; repeat (apply functional_extensionality_dep; i); try solve [ss]
    | |- existT ?m1 _ _ = ?e1 =>
      remember e1 as u eqn: Hequ; destruct u; ss; try depdes_ Hequ; try apply f_equal; repeat (apply functional_extensionality_dep; i); try solve [ss]
    | |- ?e1 = exist ?m1 _ _ =>
      remember e1 as u eqn: Hequ; destruct u; ss; try depdes_ Hequ; try apply f_equal; repeat (apply functional_extensionality_dep; i); try solve [ss]
    | |- ?e1 = existT ?m1 _ _ =>
      remember e1 as u eqn: Hequ; destruct u; ss; try depdes_ Hequ; try apply f_equal; repeat (apply functional_extensionality_dep; i); try solve [ss]
  end.

Tactic Notation "depgen" ident(c1) ident(c2) :=
  depgen c1; depgen c2.
Tactic Notation "depgen" ident(c1) ident(c2) ident(c3) :=
  depgen c1; depgen c2; depgen c3.
Tactic Notation "depgen" ident(c1) ident(c2) ident(c3) ident(c4) :=
  depgen c1; depgen c2; depgen c3; depgen c4.
Tactic Notation "depgen" ident(c1) ident(c2) ident(c3) ident(c4) ident(c5) :=
  depgen c1; depgen c2; depgen c3; depgen c4; depgen c5.

Ltac repext :=
  repeat (let pt := fresh "pt" in extensionality pt).

Ltac unfold_head e :=
  lazymatch e with
  | ?h _ => unfold_head h
  | ?h => unfold h
  end.