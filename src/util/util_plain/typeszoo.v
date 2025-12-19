Require Import hypernat.
Require Import sflib.
(* Axioms *)
From Coq Require Import FunctionalExtensionality.

Lemma inhabited_to_exists {I} (INH : inhabited I) :
  exists (i : I), True.
Proof.
  inversion INH. eauto.
Qed.

Lemma inhabited_unit : inhabited unit.
Proof.
  econs. exact tt.
Qed.
Lemma inhabited_bool : inhabited bool.
Proof.
  econs. exact true.
Qed.
Lemma inhabited_nat : inhabited nat.
Proof.
  econs. exact 0.
Qed.
Lemma inhabited_hnat : inhabited hnat.
Proof.
  econs. exact 0.
Qed.
Lemma inhabited_sum1 {A B} : inhabited A -> inhabited (A+B).
Proof.
  i. inv H. econs. exact (inl X).
Qed.
Lemma inhabited_sum2 {A B} : inhabited B -> inhabited (A+B).
Proof.
  i. inv H. econs. exact (inr X).
Qed.
Lemma inhabited_sum {D F} (d : D) : inhabited (F d) -> inhabited ({ d : D & F d }).
Proof.
  i. inv H. econs. exact (existT _ d X).
Qed.
Lemma inhabited_prod {A B} : inhabited A -> inhabited B -> inhabited (A*B).
Proof.
  i. inv H. inv H0. econs. exact (X, X0).
Qed.
(* Lemma inhabited_depprod {T} {A : T -> Type} : (forall a, inhabited (A a)) -> inhabited (forall a, A a).
Proof.
  i. econs. i. exact (inhabited_realizer (H a)).
Qed. *)

Definition empty_fun {X} : Empty_set->X :=
  fun x => match x with | end.

Lemma empty_fun_eq {X Y} (f:X->Y) :
  (fun b : Empty_set => f (empty_fun b)) = empty_fun.
Proof.
  apply functional_extensionality. ss.
Qed.

Definition empty_fun_dep {X} : forall (a : Empty_set), X a :=
  fun x => match x with | end.

Lemma empty_fun_dep_eq {X} (f:forall a, X a) :
  f = empty_fun_dep.
Proof.
  apply functional_extensionality_dep. ss.
Qed.

Definition single_elem {A : Type} (a : A) : Prop :=
  forall (b : A), a = b.

Variant singleton (A : Type) : Prop :=
  | _singleton (a : A) (SINGLE: single_elem a) : singleton A.

Lemma singleton_unit : singleton unit.
Proof.
  unshelve econs. exact tt. intro. destruct b. auto.
Qed.
Lemma singleton_expnunit {E : Type} : singleton (E -> unit).
Proof.
  unshelve econs. exact (fun _ => tt). intro. extensionality e. destruct b. auto.
Qed.

Definition singleton_clue (A : Type) : Type :=
  { singleton A } + { True }.

Definition singleton_unit_hint : singleton_clue unit :=
  left singleton_unit.
Definition dummy_hint {A : Type} : singleton_clue A :=
  right I.
Definition singleton_expnunit_hint {E : Type} : singleton_clue (E -> unit) :=
  left singleton_expnunit.

(* Just for test *)
Lemma singleton_bijection (A B : Type) :
  forall (f : A -> B) (g : B -> A)
  (BIJ : forall b, f (g b) = b)
  (ASING : singleton A),
  singleton B.
Proof.
  i. depdes ASING. econs. instantiate (1 := f a). unfold single_elem in *.
  i. rewrite <- BIJ. apply f_equal. apply SINGLE.
Qed.

(* Class for inhabitance *)
Class Inh (A : Type) :=
  { inh_evidence : A;
  }.
Instance Inh_unit : Inh unit :=
  { inh_evidence := tt;
  }.
Instance Inh_bool : Inh bool :=
  { inh_evidence := true;
  }.
Instance Inh_nat : Inh nat :=
  { inh_evidence := 0;
  }.
Instance Inh_hnat : Inh hnat :=
  { inh_evidence := 0;
  }.
Instance Inh_prod {A B} `{INH1 : Inh A} `{INH2 : Inh B} : Inh (A * B) :=
  { inh_evidence := (INH1.(inh_evidence), INH2.(inh_evidence));
  }.
Instance Inh_sum1 {A B} `{INH1 : Inh A} : Inh (A + B) :=
  { inh_evidence := inl INH1.(inh_evidence);
  }.
Instance Inh_sum2 {A B} `{INH2 : Inh B} : Inh (A + B) :=
  { inh_evidence := inr INH2.(inh_evidence);
  }.
Notation "'ε' INH" := INH.(inh_evidence) (at level 95).

Lemma forall_distr0 {T : Type} {P} (H : forall a : sigT (fun b:unit => T), P a) :
  forall a' : T, P (existT _ tt a').
Proof.
  i. exact (H (existT _ tt a')).
Qed.
Lemma forall_distr1 {T : bool -> Type} {P} (H : forall a : sigT T, P a) :
  forall a' : T true, P (existT _ true a').
Proof.
  i. exact (H (existT _ true a')).
Qed.
Lemma forall_distr2 {T : bool -> Type} {P} (H : forall a : sigT T, P a) :
  forall a' : T false, P (existT _ false a').
Proof.
  i. exact (H (existT _ false a')).
Qed.