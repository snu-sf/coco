Require Import coco stream stream_property RISPFunctor_stream.
Import StreamAll.

(* stream CTT *)
Definition stream_ASPF : ASPFunctor unit :=
  (build_ASPFunctor _ Unstream_SPF singleton_unit_hint).

Definition StreamCTT (C : CTT) : CTT :=
  cttNode unit (build_CTTOp stream_ASPF) (fun _ => C).
Arguments StreamCTT : simpl never.
Notation "[stream] C" := (StreamCTT C) (at level 71) : coco_scope.
Hint Unfold Unstream : cocosynconv.
Hint Unfold Stream : cocosynconv.

Definition cstream_default_builder {C : CTT} :
  <[ C ]> -> <[ [stream] C ]> :=
  srepeat.
Definition cstream_default_destructor {C : CTT} :
  <[ [stream] C ]> -> <[ C ]> :=
  head.

(* fsmap : stream map, equal to `fmap (UnStream_SPF)` as function *)
Definition fsmap {C1 C2 : CTT}
  (f1 : C1 --> C2) :
  ([stream] C1) --> ([stream] C2) :=
  map f1.
Hint Unfold fsmap : cocosynconv.

Definition productivity_fsmap {C1 C2 : CTT}
  (p : C1 -P-> C2) :
    ([stream] C1) -P-> ([stream] C2) :=
  productivity_fmap stream_ASPF p.
Hint Unfold productivity_fsmap : cocounfold_lib.

Lemma productive_at_fsmap {C1 C2 : CTT}
  (p : C1 -P-> C2) n
  (f : C1 --> C2)
  (PRD : productive_at p (n tt) f) :
  productive_at (productivity_fsmap p) (Some n) (fsmap f).
Proof.
  apply (productive_at_fmap stream_ASPF); eauto.
Qed.

Lemma productive_fsmap {C1 C2 : CTT}
  (p : C1 -P-> C2)
  (f : C1 --> C2)
  (PRD : productive p f) :
  productive (productivity_fsmap p) (fsmap f).
Proof.
  apply (productive_fmap stream_ASPF); eauto.
Qed.

(* function combinator with second order productivity *)
Definition sfsmap {C1 C2 C3 C4: CTT}
    (F1 : C1 --> C2 ==> C3 --> C4) :
    C1 --> C2 ==> ([stream] C3) --> ([stream] C4) :=
  fun f => fsmap (F1 f).
Hint Unfold sfsmap : cocosynconv.

Theorem so_productive_fsmap {C1 C2 C3 C4 : CTT} :
  forall p0 p1 q
  (F1 : C1 --> C2 ==> C3 --> C4)
  (SPROD1 : so_productive p0 p1 q F1),
  so_productive p0 (productivity_fsmap p1) (productivity_sfmap stream_ASPF q) (sfsmap F1).
Proof.
  i. eapply (so_productive_fmap stream_ASPF). eauto.
Qed.

(* function combinator with partially indexed second order productivity *)
Definition spifsmap {I} {C1 C2 : I -> CTT} {C3 C4: CTT}
    (F1 : c2FunpI C1 C2 C3 C4) :
    c2FunpI C1 C2 ([stream] C3) ([stream] C4) :=
  fun f => fsmap (F1 f).
Hint Unfold spifsmap : cocosynconv.

Theorem so_productivepI_fsmap {I} {C1 C2 : I -> CTT} {C3 C4 : CTT} :
  forall p0 p1 q1 q
  (F1 : c2FunpI C1 C2 C3 C4)
  (SPROD : so_productivepI p0 p1 q1 F1)
  (Q_cond : forall j, productivity_sfmap stream_ASPF (q1 j) =R> (q j)),
  so_productivepI p0 (productivity_fsmap p1) q (spifsmap F1).
Proof.
  eapply (so_productivepI_fmap stream_ASPF); eauto.
Qed.

(* stream STT *)
Program Definition StreamSTT {A} (s : STT A) : STT A :=
  STTNode unit (buildSTTOp stream_ASPF (fun x => [stream] x tt) _) (fun _ => s).
Next Obligation.
  unfold StreamCTT. f_equal. extensionality x. destruct x; reflexivity.
Qed.
Program Definition StreamSTTU (s : STTU) : STTU :=
  STTUNode unit (buildSTTOp stream_ASPF (fun x => [stream] x tt) _) (fun _ => s).
Next Obligation.
  unfold StreamCTT. f_equal. extensionality x. destruct x; reflexivity.
Qed.
(* Notation "'stream' A B y" := (StreamSTT A B y) (in custom cocosyn at level 45, right associativity) : cocosym_scope. *)
(* Notation "'stream' A B y" := (StreamSTTU A B y) (in custom cocosynU at level 30, right associativity) : cocosym_scope. *)



Variant stream_forall_gen {A B : Type} (Q : A -> B -> Prop) self :
    stream A -> stream B -> Prop :=
  | _stream_forall_gen s1 s2
    (stream_forall_Gen : Q (head s1) (head s2) /\ self (tail s1) (tail s2)) :
    stream_forall_gen Q self s1 s2.
Lemma stream_forall_mon A B (Q : A -> B -> Prop) :
  monotone2 (stream_forall_gen Q).
Proof.
  unfold monotone2. intros. induction IN.
  econstructor. destruct stream_forall_Gen. split; eauto.
Qed.
Hint Extern 0 (monotone2 stream_forall_gen) =>
  apply stream_forall_mon : paco.
Definition stream_forall {A B} (Q : A -> B -> Prop) :
    stream A -> stream B -> Prop :=
  paco2 (stream_forall_gen Q) bot2.

Lemma stream_forall_impl {A B} (s1 : stream A) (s2 : stream B) (Q Q' : A -> B -> Prop)
  (QImpl : forall x y, Q x y -> Q' x y)
  (Forall : stream_forall Q s1 s2) :
  stream_forall Q' s1 s2.
Proof.
  generalize dependent s2. generalize dependent s1.
  pcofix CIH. intros.
  punfold Forall; try eapply stream_forall_mon.
  inversion Forall; subst. destruct stream_forall_Gen.
  pfold. econstructor. split.
  - eapply QImpl. eauto.
  - right. eapply CIH. destruct H0; eauto. destruct H0.
Qed.

(* tactic extension *)
Tactic Notation "build_cttType" :=
  match goal with
  | |- cttType (StreamCTT ?C) => apply (@cstream_default_builder C)
  | _ => build_cttType
  end.
Tactic Notation "destruct_cttType" :=
  match goal with
  | x : cttType (StreamCTT ?C) |- _ => apply (@cstream_default_destructor C) in x
  | _ => destruct_cttType
  end.

Tactic Notation "fo_crunch_step" :=
  lazymatch goal with
  | |- productive _ (fsmap ?f) =>
    eapply (productive_fsmap _ f)
  | |- _ => fo_crunch_step
  end.
Tactic Notation "so_crunch_step_main" tactic(_fo_crunch_step) :=
  lazymatch goal with
  | |- so_productive _ _ _ (sfsmap _) =>
    eapply so_productive_fsmap
  | _ => so_crunch_step_main (do 1 _fo_crunch_step)
  end.
Tactic Notation "sopi_crunch_step_main" tactic(_fo_crunch_step) :=
  lazymatch goal with
  | |- so_productivepI _ _ _ (spifsmap _) =>
    eapply so_productivepI_fsmap; [ | i; eapply rel_imply_Reflexive]
  | _ => sopi_crunch_step_main (do 1 _fo_crunch_step)
  end.

Tactic Notation "unfold_func_instance" constr(h) :=
  match h with
  | @fsmap => idtac
  | @sfsmap => idtac
  | _ => unfold_func_instance h
  end.

Tactic Notation "auto_rel" :=
  try match goal with
  |- stream_forall _ _ _ => eapply stream_forall_impl; swap 1 2; i
  end; eauto.

(* [TACTIC] COPY-AND-PASTE *)
Tactic Notation "codefault_nodestruct" :=
  codefault_nodestruct_main (do 1 build_cttType) (do 1 destruct_cttType).
Tactic Notation "codefault_preprimemover" :=
  codefault_preprimemover_main (do 1 build_cttType) (do 1 destruct_cttType).
Tactic Notation "codefault" :=
  codefault_main (do 1 build_cttType) (do 1 destruct_cttType).
Tactic Notation "unfold_func" :=
  (unfold_func_main (fun x => do 1 (unfold_func_instance x))).
Tactic Notation "fo_crunch" := fo_crunch_main (do 1 fo_crunch_step).
Tactic Notation "foinit_pre" :=
  (foinit_pre (do 1 unfold_func)).
Tactic Notation "foinit" := foinit_main (do 1 unfold_func) (do 1 fo_crunch_step).
Tactic Notation "so_crunch_step" := so_crunch_step_main (do 1 fo_crunch_step).
Tactic Notation "so_crunch" := so_crunch_main (do 1 so_crunch_step).
Tactic Notation "sopi_crunch_step" := sopi_crunch_step_main (do 1 fo_crunch_step).
Tactic Notation "sopi_crunch" := sopi_crunch_main (do 1 sopi_crunch_step).
Tactic Notation "soinit" tactic(t) := soinit_main (do 1 unfold_func) (do 1 so_crunch_step) (do 1 t).
Tactic Notation "soinit" := soinit (do 1 dnia).
Tactic Notation "sopiinit" tactic (t) :=
  sopiinit_main (do 1 t) (do 1 sopi_crunch_step).
Tactic Notation "sopiinit" :=
  sopiinit (do 1 dnia).
Tactic Notation "foinit_charm" tactic(t) :=
  foinit_charm_main (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 t).
Tactic Notation "foinit_charm" :=
  foinit_charm (do 1 dnia).
Tactic Notation "soinit_charm" tactic(t) :=
  soinit_charm_main (do 1 unfold_func) (do 1 so_crunch_step) (do 1 t).
Tactic Notation "soinit_charm" :=
  soinit_charm (do 1 dnia).
Tactic Notation "sopiinit_charm" tactic(t) :=
  sopiinit_charm_main (do 1 sopi_crunch_step) (do 1 t).
Tactic Notation "sopiinit_charm" :=
  sopiinit_charm (do 1 dnia).
Tactic Notation "init_charm" tactic(t) int_or_var(n) :=
  init_charm_main (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) (do 1 t) n.
Tactic Notation "init_charm" tactic(t) :=
  init_charm_main (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) (do 1 t).
Tactic Notation "init_charm" int_or_var(n) :=
  init_charm_main (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) n.
Tactic Notation "init_charm" :=
  init_charm_main (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step).
Tactic Notation "coauto" tactic(t) int_or_var(n) :=
  coauto_main (do 1 build_cttType) (do 1 destruct_cttType) (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) (do 1 auto_rel) (do 1 t) n.
Tactic Notation "coauto" tactic(t) :=
  coauto_main (do 1 build_cttType) (do 1 destruct_cttType) (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) (do 1 auto_rel) (do 1 t).
Tactic Notation "coauto" int_or_var(n) :=
  coauto_main (do 1 build_cttType) (do 1 destruct_cttType) (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) (do 1 auto_rel) n.
Tactic Notation "coauto" :=
  coauto_main (do 1 build_cttType) (do 1 destruct_cttType) (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) (do 1 auto_rel).

(* tests for extended tactics *)
Goal forall C (f : C --> C), fsmap f = sfsmap id f.
  intros. progress counwind. reflexivity. Qed.
Goal forall C x y, productivity_fsmap (fun (_ _ : level C) => False) x y.
  intros. progress unfold_all. Abort.
(* Goal forall C (f : C --> C) (PROD : productive (uniformP (produce 0)) f),
    productive trivialP (fsmap f).
  intros. coauto. Qed. *)
Goal forall C, <[ C ]> -> <[ C [*] ([stream] C)]>.
  intros. coauto. Qed.
Goal forall C, <[ C [+] ([stream] C) ]> -> <[ C [*] ([stream] C)]>.
  intros. coauto. Qed.