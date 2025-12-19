Require Import IFunctor ISPFunctor spfunctor_suppl.

Ltac apnt_concl0 := let Ha := fresh "Ha" in let Hb := fresh "Hb" in
  match goal with
  | |- ?a = ?b =>
    assert (a = NTinv _ (NT _ a)) as Ha by (bj1; reflexivity); rewrite Ha;
    assert (b = NTinv _ (NT _ b)) as Hb by (bj1; reflexivity); rewrite Hb;
    clear Ha Hb; apply f_equal
  end.
Ltac apnt_hyp0 H :=
  apply (f_equal (NT _)) in H.

Ltac apnt_concl := let Ha := fresh "Ha" in let Hb := fresh "Hb" in
  match goal with
  | |- ?a = ?b =>
    assert (a = NTinv _ (NT _ a)) as Ha by (bj1; reflexivity); rewrite Ha;
    assert (b = NTinv _ (NT _ b)) as Hb by (bj1; reflexivity); rewrite Hb;
    clear Ha Hb; apply f_equal; repeat bj1; repeat bj2; mcom; repeat bj1; repeat bj2
  end.
Ltac apnt_hyp H :=
  match type of H with
  | _ = _ =>
    apply (f_equal (NT _)) in H; repeat bj1 H; repeat bj2 H; mcom H; repeat bj1 H; repeat bj2 H
  end.

Tactic Notation "apnt0" :=
  apnt_concl0.
Tactic Notation "apnt0" ident(H) :=
  apnt_hyp0 H.
Tactic Notation "apnt" :=
  apnt_concl.
Tactic Notation "apnt" ident(H) :=
  apnt_hyp H.