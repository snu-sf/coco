Require Import coco.
Open Scope cocosym_scope.

Module Type ConatType.
  Parameter conat : Type.
  Parameter cnfold : unit + conat -> conat.
  Parameter cnunfold : conat -> unit + conat.
  Parameter cnO : unit -> conat.
  Parameter cnS : conat -> conat.
  Parameter cnunfoldcnO_simpl : forall (c : unit), cnunfold (cnO c) = inl c.
  Parameter cnunfoldcnS_simpl : forall (c : conat), cnunfold (cnS c) = inr c.
  Parameter cnfoldcnOcnS_simpl : forall (c : conat), (copairing cnO cnS) (cnunfold c) = c.
  Parameter conat_bisim_then_eq : forall
    (Q : conat -> conat -> Prop)
    (Q_cond : forall (c1 c2 : conat) (Q_rel : Q c1 c2),
      match cnunfold c1, cnunfold c2 with
      | inl _, inl _ => True
      | inr t1, inr t2 => Q t1 t2
      | _, _ => False
      end)
    (c1 c2 : conat)
    (Q_rel : Q c1 c2),
    c1 = c2.
  Tactic Notation "cosimpl_conat" :=
    repeat match goal with
    | |- context[copairing cnO cnS (cnunfold ?c)] =>
      rewrite (cnfoldcnOcnS_simpl)
    | |- context[cnunfold (cnO ?c)] =>
      rewrite (cnunfoldcnO_simpl)
    | |- context[cnunfold (cnS ?c)] =>
      rewrite (cnunfoldcnS_simpl)
    end.
  Tactic Notation "cosimpl_conat" "in" ident(H) :=
    repeat match type of H with
    | context[copairing cnO cnS (cnunfold ?c)] =>
      rewrite (cnfoldcnOcnS_simpl) in H
    | context[cnunfold (cnO ?c)] =>
      rewrite (cnunfoldcnO_simpl) in H
    | context[cnunfold (cnS ?c)] =>
      rewrite (cnunfoldcnS_simpl) in H
    end.
End ConatType.

Module ConatImpl.
Definition conatR : cRawU := ρ ⟬ unit + (-) ⟭.
Arguments conatR : simpl never.
Definition conat := <[ conatR ]>.
Arguments conat : simpl never.

Definition cnunfold : conatR --> unit [+] conatR :=
  conatR.(cunfoldU).
Definition cnfold : unit [+] conatR --> conatR :=
  conatR.(cfoldU).
Hint Unfold cnunfold : cococonsdes.
Hint Unfold cnfold : cococonsdes.

Definition cnO : unit --> conatR :=
  cnfold ⊚ cinl.
Definition cnS : conatR --> conatR :=
  cnfold ⊚ cinr.
Hint Unfold cnO : cococonsdes.
Hint Unfold cnS : cococonsdes.

Lemma productive_cnunfold : productive (uniformP (fun n => Some (n+1))) cnunfold.
Proof. coauto. Qed.
Lemma productive_cnfold : productive (uniformP (fun n => Some (n-1))) cnfold.
Proof. coauto. Qed.
Hint Extern 0 (productive _ cnunfold) => (aprd @productive_cnunfold) : cocoprd.
Hint Extern 0 (productive _ cnfold) => (aprd @productive_cnfold) : cocoprd.

(* v not used? *)
Lemma cnunfoldcnfold_simpl : forall (c : <[ unit [+] conatR ]>), cnunfold (cnfold c) = c.
Proof. coauto. Qed.
Lemma cnfoldcnunfold_simpl : forall (c : <[ conatR ]>), cnfold (cnunfold c) = c.
Proof. coauto. Qed.

Lemma cnunfoldcnO_simpl : forall (c : <[ unit ]>), cnunfold (cnO c) = cinl c.
Proof. coauto. Qed.
Lemma cnunfoldcnS_simpl : forall (c : <[ conatR ]>), cnunfold (cnS c) = cinr c.
Proof. coauto. Qed.
Lemma cnfoldcnOcnS_simpl : forall (c : <[ conatR ]>), (cnO ⊕ cnS) (cnunfold c) = c.
Proof. coauto. Qed.

Lemma productive_cnO : productive (uniformP (fun n => Some (n-1))) cnO.
Proof. coauto. Qed.
Lemma productive_cnS : productive (uniformP (fun n => Some (n-1))) cnS.
Proof. coauto. Qed.
Hint Extern 0 (productive _ cnO) => (aprd @productive_cnO) : cocoprd.
Hint Extern 0 (productive _ cnS) => (aprd @productive_cnS) : cocoprd.

Lemma conat_bisim_then_eq
  (Q : <[ conatR ]> -> <[ conatR ]> -> Prop)
  (Q_cond : forall (c1 c2 : <[ conatR ]>) (Q_rel : Q c1 c2),
    match (cnunfold c1), (cnunfold c2) with
    | inl _, inl _ => True
    | inr t1, inr t2 => Q t1 t2
    | _, _ => False
    end) :
  forall (c1 c2 : <[ conatR ]>)
  (Q_rel : Q c1 c2),
  c1 = c2.
Proof. coauto. Qed.

Global Opaque cnunfold cnO cnS.

Tactic Notation "cosimpl_conat" :=
  repeat match goal with
  | |- context[(cnO ⊕ cnS) (cnunfold ?c)] =>
    rewrite (cnfoldcnOcnS_simpl)
  | |- context[cnunfold (cnO ?c)] =>
    rewrite (cnunfoldcnO_simpl)
  | |- context[cnunfold (cnS ?c)] =>
    rewrite (cnunfoldcnS_simpl)
  end.
Tactic Notation "cosimpl_conat" "in" ident(H) :=
  repeat match type of H with
  | context[(cnO ⊕ cnS) (cnunfold ?c)] =>
    rewrite (cnfoldcnOcnS_simpl) in H
  | context[cnunfold (cnO ?c)] =>
    rewrite (cnunfoldcnO_simpl) in H
  | context[cnunfold (cnS ?c)] =>
    rewrite (cnunfoldcnS_simpl) in H
  end.

End ConatImpl.

Module Conat : ConatType :=
  ConatImpl.



Module Type ConatBisimType <: ConatType.
  Include ConatType.
  Variant _conat_bisim self :
    (unit + conat) -> (unit + conat) -> Prop :=
  | _conat_bisim0 : _conat_bisim self (inl tt) (inl tt)
  | _conat_bisim1 t1 t2
    (conat_bisim_Gen : self t1 t2) :
    _conat_bisim self (inr t1) (inr t2).
  Variant conat_bisim_gen self :
      conat -> conat -> Prop :=
    | _conat_bisim_gen' c1 c2
      (conat_bisim_Gen0 :  _conat_bisim self (cnunfold c1) (cnunfold c2)) :
      conat_bisim_gen self c1 c2.
  Parameter conat_bisim_mon : monotone2 conat_bisim_gen.
  Hint Resolve conat_bisim_mon: paco.
  Definition conat_bisim : conat -> conat -> Prop :=
    paco2 conat_bisim_gen bot2.
  Parameter conat_bisim_eq : forall (c1 c2 : conat),
    conat_bisim c1 c2 <-> c1 = c2.
End ConatBisimType.

Module ConatBisimImpl.
Import ConatImpl.

Variant _conat_bisim self :
  <[ unit [+] conatR ]> -> <[ unit [+] conatR ]> -> Prop :=
| _conat_bisim0 : _conat_bisim self (cinl ↑tt) (cinl ↑tt)
| _conat_bisim1 t1 t2
  (conat_bisim_Gen : self t1 t2) :
  _conat_bisim self (cinr t1) (cinr t2).
Variant conat_bisim_gen self :
    <[ conatR ]> -> <[ conatR ]> -> Prop :=
  | _conat_bisim_gen' c1 c2
    (conat_bisim_Gen0 :  _conat_bisim self (cnunfold c1) (cnunfold c2)) :
    conat_bisim_gen self c1 c2.
Lemma conat_bisim_mon : monotone2 conat_bisim_gen.
Proof.
  unfold monotone2. i. induction IN.
  depdes conat_bisim_Gen0; econs; rewrite <- x; rewrite <- x0; econs.
  eauto.
Qed.
Hint Resolve conat_bisim_mon: paco.
Definition conat_bisim : <[ conatR ]> -> <[ conatR ]> -> Prop :=
  paco2 conat_bisim_gen bot2.
Lemma conat_bisim_eq : forall (c1 c2 : <[ conatR ]>),
  conat_bisim c1 c2 <-> c1 = c2.
Proof.
  split; i.
  - apply (conat_bisim_then_eq conat_bisim); auto.
    i. punfold Q_rel. inv Q_rel.
    depdes conat_bisim_Gen0; rewrite <- x, <- x0; ss.
    depdes conat_bisim_Gen; ss.
  - depgen c2 c1. pcofix CIH; i.
    pfold. econs. subst.
    destruct (cnunfold c2).
    + destruct c. econs.
    + econs.
      splits; ss; right; eauto.
Qed.

End ConatBisimImpl.

Module ConatBisim : ConatBisimType :=
  ConatImpl <+ ConatBisimImpl.



Module Type ConatInfinityType <: ConatType.
  Include ConatBisimType.
  Parameter cinfinity : conat.
  Parameter cinfinity_fix : cnS cinfinity = cinfinity.
End ConatInfinityType.

Module ConatInfinityImpl.
Import ConatImpl.

Program Definition cinfinity : <[ conatR ]> :=
  cfixpoint cnS _.
Next Obligation. coauto. Qed.
Lemma cinfinity_fix : cnS cinfinity = cinfinity.
Proof. coauto. Qed.
Global Opaque cinfinity.

End ConatInfinityImpl.

Module ConatInfinity : ConatInfinityType :=
  ConatImpl <+ ConatBisimImpl <+ ConatInfinityImpl.



Module Type ConatAddType <: ConatType.
  Include ConatInfinityType.
  Definition cnaddF (self : conat * conat -> conat) (x : conat * conat) :=
    match cnunfold (snd x) with
    | inl _ => fst x
    | inr x' => cnS (self (fst x, x'))
    end.
  Parameter cnadd : conat * conat -> conat.
  Parameter cnadd_fix : cnaddF cnadd = cnadd.
End ConatAddType.

Module ConatAddImpl.
Import ConatImpl.

Definition cnaddF : conatR [*] conatR --> conatR ==> conatR [*] conatR --> conatR :=
  fun self x =>
  match cnunfold (snd x) with
  | inl _ => fst x
  | inr x' => cnS (self (fst x, x'))
  end.
Definition ccnaddF : conatR [*] conatR --> conatR ==> conatR [*] conatR --> conatR :=
  (sfcompose
    (sfcopair (sfindep cfst) (sfcompose (sfindep cnS) sfself))
    (sfindep (
      cldistributor ⊚
      (fproduct cid cnunfold)))).
Lemma cnaddF_eq : cnaddF = ccnaddF.
Proof. coauto. Qed.
Definition cnaddP : conatR [*] conatR -P-> conatR :=
  uniformP (produce 0).
Hint Unfold cnaddP : cocounfold.
Program Definition cnadd : conatR [*] conatR --> conatR :=
  cfixpoint_so (cnaddF) (cnaddP) _.
Next Obligation. coauto. Qed.
Lemma cnadd_so_one_productive : so_one_productive cnaddP cnaddF.
Proof. rewrite cnaddF_eq. coauto. Qed.
Hint Resolve cnadd_so_one_productive : cocoprd.
Lemma cnadd_fix : cnaddF cnadd = cnadd.
Proof. coauto. Qed.
Lemma cnadd_prod : productive cnaddP cnadd.
Proof. coauto. Qed.
Global Opaque cnadd.
Hint Extern 0 (productive _ cnadd) => (aprd @cnadd_prod) : cocoprd.

End ConatAddImpl.

Module ConatAdd : ConatAddType :=
  ConatImpl <+ ConatBisimImpl <+ ConatInfinityImpl <+ ConatAddImpl.



Module Type ConatAllType := ConatAddType.

Module ConatAll : ConatAllType :=
  ConatAdd.

Close Scope cocosym_scope.