(* Module for Definition of coin *)

Require Import auxtactics decidable_equality.
Require Import spbase icombinator.
Require Import dbscope.
Require Import sflib.
(* Axioms *)

Open Scope coco_scope.

(* parameters for sttype *)
Record SPE := build_SPE {
  speI : Type;
  (* speI_decidable_eq : forall (i1 i2 : speI), decidable_eq i1 i2; *)
  speF : (speI -> Type) -> speI -> Type;
  speSPF : forall i, SPFunctor (fun x => speF x i);
}.

(* spemap is map for the functor speF. *)
Definition spemap {C : SPE} (i: C.(speI)) :=
  @IFunctor.map C.(speI) _ ((C.(speSPF) i).(Fn).(Fnt)).

Record SPEU := build_SPEU {
  speUF : Type -> Type;
  speUSPF : SPFunctor (fun X => speUF (X tt));
}.
Definition SPEU_to_SPE (C : SPEU) : SPE :=
  build_SPE
    unit (fun x _ => C.(speUF) (x tt)) (fun _ => C.(speUSPF)).
Coercion SPEU_to_SPE : SPEU >-> SPE.

(* Type constructing SPFunctor F *)
Variant Ctn (C : SPE) (* Ctn is for Container *)
  (self: C.(speI) -> Type)
  (i : C.(speI)) : Type :=
| node (a: (@shape _ _ (C.(speSPF) i))) (chl: forall (j: C.(speI)), (@degree _ _ (C.(speSPF) i)) a j -> self j)
.

Arguments node {C self i}.

Definition projN1 {C : SPE} {self : C.(speI) -> Type} {i : C.(speI)}
  (c : Ctn C self i) : @shape _ _ (C.(speSPF) i) :=
  match c with | node a f => a end.
Definition projN2 {C : SPE} {self : C.(speI) -> Type} {i : C.(speI)}
  (c : Ctn C self i) : forall (j: C.(speI)), (@degree _ _ (C.(speSPF) i)) (projN1 c) j -> self j :=
  match c with | node a f => f end.

Definition node_to_ex {C : SPE}
  {X: C.(speI) -> Type} {i : C.(speI)}
  (nterm : Ctn C X i) : (Container (C.(speSPF) i).(degree)) X :=
  match nterm with
  | node a chl => existT _ a chl
  end.
Definition ex_to_node {C : SPE}
  {X: C.(speI) -> Type} {i : C.(speI)}
  (eterm : (Container (C.(speSPF) i).(degree)) X) : Ctn C X i :=
  match eterm with
  | existT _ a chl => node a chl
  end.

Theorem node_ex_node {C : SPE}
  {X: C.(speI) -> Type} {i : C.(speI)} :
  forall (nterm: Ctn C X i),
  ex_to_node (node_to_ex nterm) = nterm.
Proof.
  i. depdes_ nterm.
Qed.
Theorem ex_node_ex {C : SPE}
  {X: C.(speI) -> Type} {i : C.(speI)} :
  forall (eterm : (Container (C.(speSPF) i).(degree)) X),
  node_to_ex (ex_to_node eterm) = eterm.
Proof.
  i. depdes_ eterm.
Qed.

(* Ltac ex_eq_node_eq :=
  match goal with
    | |- ?e1 = ?e2 =>
      rewrite <- (node_ex_node e1); rewrite <- (node_ex_node e2); f_equal; simpl
  end. *)

Definition F_to_Ctn {C : SPE}
  {X: C.(speI) -> Type} {i : C.(speI)}
  (fx: C.(speF) X i) : Ctn C X i :=
  ex_to_node ((C.(speSPF) i).(ISO).(Tr).(NT) fx).
Definition Ctn_to_F {C : SPE}
  {X: C.(speI) -> Type} {i : C.(speI)}
  (cx: Ctn C X i) : C.(speF) X i :=
  ((C.(speSPF) i).(ISO).(NTinv) (node_to_ex cx)).

Theorem F_Ctn_F {C : SPE}
  {X: C.(speI) -> Type} {i : C.(speI)} :
  forall (fterm: C.(speF) X i),
  Ctn_to_F (F_to_Ctn fterm) = fterm.
Proof.
  i. unfold Ctn_to_F, F_to_Ctn.
  rewrite ex_node_ex.
  bj1. ss.
Qed.
Theorem Ctn_F_Ctn {C : SPE}
  {X: C.(speI) -> Type} {i : C.(speI)} :
  forall (cterm: Ctn C X i),
  F_to_Ctn (Ctn_to_F cterm) = cterm.
Proof.
  i. unfold Ctn_to_F, F_to_Ctn.
  bj2.
  apply node_ex_node.
Qed.

Tactic Notation "rj2_" :=
  unfold Ctn_to_F; rj2; econs.
Tactic Notation "rj2_" ident(H) :=
  unfold Ctn_to_F in H; rj2 H; depdes_ H.
Tactic Notation "rj2_" ident(H1) ident(H2) :=
  unfold Ctn_to_F in H1; unfold Ctn_to_F in H2; rj2 H1 H2; depdes_ H1 H2.

(* SPF translation *)
Definition translateSF {A : Type}
  (F1 F2 : (A -> Type) -> Type)
  (EQV : forall X, eqv (F1 X) (F2 X))
  (SF1 : SFunctor F1) : SFunctor F2 :=
  Build_SFunctor (Build_Functor _ (fun X Y f fx => (EQV Y).(fn1) (SF1.(Fnt).(map) f ((EQV X).(fn2) fx))))
  (fun X Y R fx fy => SF1.(rel) R ((EQV X).(fn2) fx) ((EQV Y).(fn2) fy)).
Program Definition translateISO' {A : Type}
  (F1 F2 : (A -> Type) -> Type)
  (EQV : forall X, eqv (F1 X) (F2 X))
  (SF1 : SFunctor F1) : @NatIso _ F1 F2 SF1 (translateSF F1 F2 EQV SF1) :=
  Build_NatIso (Build_NatTr _ _ (fun X => (EQV X).(fn1)) _ _) (fun X => (EQV X).(fn2)) _ _.
Next Obligation.
  rewrite (EQV X1).(bij1). reflexivity.
Qed.
Next Obligation.
  rewrite (EQV Y).(bij1). rewrite (EQV X).(bij1). auto.
Qed.
Next Obligation.
  rewrite (EQV X).(bij1). reflexivity.
Qed.
Next Obligation.
  rewrite (EQV X).(bij2). reflexivity.
Qed.
Program Definition translateISO {A : Type}
  (F1 F2 : (A -> Type) -> Type)
  (EQV : forall X, eqv (F1 X) (F2 X))
  (SF1 : SFunctor F1) : @NatIso _ F2 F1 (translateSF F1 F2 EQV SF1) SF1 :=
  Build_NatIso (Build_NatTr _ _ (fun X => (EQV X).(fn2)) _ _) (fun X => (EQV X).(fn1)) _ _.
Next Obligation.
  rewrite (EQV X2).(bij1). reflexivity.
Qed.
Next Obligation.
  rewrite (EQV X).(bij2). reflexivity.
Qed.
Next Obligation.
  rewrite (EQV X).(bij1). reflexivity.
Qed.
Definition translateSPF {A : Type}
  (F1 F2 : (A -> Type) -> Type)
  (EQV : forall X, eqv (F1 X) (F2 X))
  (SPF1 : SPFunctor F1) : SPFunctor F2 :=
  @Build_SPFunctor _ _ (translateSF F1 F2 EQV SPF1.(Fn)) (SPF1).(shape) (SPF1).(degree) (Transitive_NatIso (translateISO F1 F2 EQV SPF1.(Fn)) (SPF1).(ISO)).

Lemma translateSPF_prop {A : Type}
  (F1 F2 : (A -> Type) -> Type)
  (EQV : forall X, eqv (F1 X) (F2 X))
  (SPF1 : SPFunctor F1)
  (X : A -> Type) :
  forall (fx : F1 X),
  SPF1.(ISO).(Tr).(NT) fx = (translateSPF F1 F2 EQV SPF1).(ISO).(Tr).(NT) ((EQV X).(fn1) fx).
Proof.
  i. ss. rewrite (EQV X).(bij1). reflexivity.
Qed.

Definition translateSPE {I : Type}
  (F1 F2 : (I -> Type) -> I -> Type)
  (EQV : forall X i, eqv (F1 X i) (F2 X i))
  (SPF1 : forall i, SPFunctor (fun x => F1 x i)) : forall i, SPFunctor (fun x => F2 x i) :=
  fun i => translateSPF _ _ (fun X => EQV X i) (SPF1 i).

Close Scope coco_scope.