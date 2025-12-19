(* Coco tutorial 9: Productivity with Softened Well Founded Order *)

(** Most corecursive functions we want to define can be represented as a fixpoint of a 1-productive generating function.
  However, some corecursive functions have a natural generating function that is not 1-productive.
  1-productivity is a relation, and it can be generalized to any well-founded order.
  In this chapter, we will define a corecursive function [filter] using a well-founded order.
  This chapter is optional since most corecursive functions can be defined without this knowledge.
  (In fact, [filter] can be alternatively defined using a workaround 1-productive generating function, though it requires many steps.)
  Note that we provide limited automation tactics for this technique. *)

(* ################################################################# *)
(* Defining Corecursive Functions with Semi Well Founded Productivity *)

(** Why does a 1-productive generating function have a unique fixed point?
  Consider a 1-productive generating function [F] with fixed point [f].
  Through [f = F f = F^2 f = ...], we can construct a unique [f] since [F] adds at least one constructor.
  The key here is that we eventually construct [f] up to infinite depth.
  This allows us to use induction on depth to get properties for all natural numbers. *)

(** Using a well-founded order for productivity means we use induction based on well-founded order
  instead of induction on natural numbers. Here we use semi-well-foundedness [well_founded_s] instead of [well_founded],
  which is a slightly weaker version of [well_founded].
  If a generating function has semi-well-founded productivity, it has a unique fixpoint. *)

(** 1-productivity and 1/n-productivity is a special case of semi-well-founded relation, for which Coco supports better automation. *)

(* ################################################################# *)
(* Example of Corerucsive Function Filter *)

From Paco Require Import paco.
Require Import coco LibStream t2_FO t3_SO t5_Bisim.
Open Scope cocosym_scope.

(* [filter] is a corecursive function that filters an input stream using a decidable property [P].
  It is well-defined only when input [s] satisfies [infinite_satisfying P s],
  meaning there are infinite elements [a] in [s] where [P a = true]. *)

(* Module Type for filter *)
Module Type StreamFilterType <: StreamBisimType.
  Include StreamBisimType.
  (** This is the natural generating function of [filter] which is not 1-productive. *)
  Definition filterF {T} (P : T -> bool) self s :=
    if (P (head s))
    then (cons (head s, self (tail s)))
    else (self (tail s)).

  (* defining coinductive property [infinite_satisfying] *)
  Variant infinite_satisfying_gen {T} (P : T -> bool) (self : stream T -> Prop) : stream T -> Prop :=
    | _es s m h t (Sat_head : P h) (Comm : applyn tail m s = cons (h, t)) (Sat_tail : self t) : infinite_satisfying_gen P self s.
  Lemma infinite_satisfying_mon {T} (P : T -> bool) : monotone1 (infinite_satisfying_gen P).
  Proof.
    intros x r r' IN LE. induction IN. econstructor; eauto.
  Qed.
  Hint Extern 0 (monotone1 (infinite_satisfying_gen ?P)) =>
    apply infinite_satisfying_mon : paco.
  Hint Resolve infinite_satisfying_mon: paco.

  Definition infinite_satisfying {T} (P : T -> bool) := paco1 (infinite_satisfying_gen P) bot1.
  Parameter infinite_satisfying_preserved : forall {T} {P : T -> bool} {s'} (Ps : infinite_satisfying P s'), infinite_satisfying P (tail s').

  (** Corecursive function [filter] is fully defined, but fixpoint lemma needs [infinite_satisfying] condition. *)
  Parameter filter : forall {T} (P : T -> bool), stream T -> stream T.
  Parameter filter_fix : forall {T} P,
    forall (s : stream T)
    (P_inf : infinite_satisfying P s),
    filterF P (filter P) s = filter P s.
End StreamFilterType.

(* Implementation Module for filter *)
Module StreamFilterImpl.
Import StreamImpl StreamTailkImpl.

(** For filter, when we use CTT for [(stream T) -> (stream T)] type, we need to consider domain in level.
  For example, think of [id, tail : (stream T) -> (stream T)].
  For [x : stream T], we need to distinguish [id x] and [tail x] for [eq_upto].
  That is why we use nondegenerate function CTT, instead of simple exponent CTT.
  Note that [A [|->] C] is a syntactic sugar for [A [|->>] (fun _ => C)]. *)
(** Here the equality of filterF and cfilterF cannot be proved just by [reflexivity] tactic, because of conditional branch.
  So we state the equality lemma and rewrite it. *)
Definition filterF {T} (P : T -> bool) :
  (<[ streamR T ]> [|->] streamR T) --> (<[ streamR T ]> [|->] streamR T) :=
  fun self s => if (P (head s))
    then (cons (head s, self (tail s)))
    else (self (tail s)).
Definition cfilterF {T} (P : T -> bool) :
  (<[ streamR T ]> [|->] streamR T) --> (<[ streamR T ]> [|->] streamR T) :=
  |⤩ (fun s => cif (P (head s))
    (cons ⊚ ((Ⓒ(head s)) ⊗ (|⦿(tail s))))
    (|⦿(tail s))).

Lemma filterF_eq T (P : T -> bool) :
  filterF P = cfilterF P.
Proof. coauto. Qed.

Variant infinite_satisfying_gen {T} (P : T -> bool) (self : <[ streamR T ]> -> Prop) : <[ streamR T ]> -> Prop :=
  | _es s m (h : <[ T ]>) t (Sat_head : P h) (Comm : applyn tail m s = cons ⦅h, t⦆) (Sat_tail : self t) : infinite_satisfying_gen P self s.
Lemma infinite_satisfying_mon {T} (P : T -> bool) : monotone1 (infinite_satisfying_gen P).
Proof.
  intros x r r' IN LE. induction IN. econstructor; eauto.
Qed.
Hint Extern 0 (monotone1 (infinite_satisfying_gen ?P)) =>
  apply infinite_satisfying_mon : paco.

Definition infinite_satisfying {T} (P : T -> bool) := paco1 (infinite_satisfying_gen P) bot1.

Lemma infinite_satisfying_preserved {T} {P : T -> bool} {s'} (Ps : infinite_satisfying P s') : 
  infinite_satisfying P (tail s').
Proof.
  generalize dependent s'. pcofix CIH. intros.
  pfold. punfold Ps. inversion Ps; subst. destruct m as [|m'].
  - inversion Sat_tail; [|destruct H]. simpl in *. subst.
    cosimpl_stream. punfold H. inversion H; subst.
    econstructor; cycle 1; eauto.
    right. rewrite <- (tailcons_simpl h0). eapply CIH. pfold.
    econstructor; cycle 1; eauto.
    instantiate (1 := 0). simpl. reflexivity.
  - inversion Sat_tail; [|destruct H].
    punfold H. inversion H; subst.
    econstructor.
    + exact Sat_head0.
    + instantiate (1 := t0). rewrite <- Comm0. clear Comm0.
      replace (tail s') with (applyn tail 1 s') by reflexivity.
      specialize (f_equal tail Comm) as Comm'. clear Comm. cosimpl_stream in Comm'.
      rewrite <-Comm'. clear Comm'.
      instantiate (1 := m+1+m').
      do 2 rewrite <- applyn_add. f_equal. simpl. f_equal.
      rewrite applyn_prepost. reflexivity.
    + right. rewrite <- (tailcons_simpl h0). eapply CIH. pfold.
      eapply (_es _ _ _ 0 h0 t0); eauto.
Qed.

Ltac infpres :=
  match goal with
  | H1 : infinite_satisfying ?P ?s, H2 : ~ infinite_satisfying ?P (tail ?s) |- _ =>
    solve [exfalso; apply H2; apply infinite_satisfying_preserved; auto]
  end.

(** Here we do not explicitely specify the productivity of cfilterF. Instead, we define [filterP] as
  the natural productivity from the compositions.
  Use [deal0] for these purpose. *)
Definition filterP {T} (P : T -> bool) : (<[ streamR T ]> [|->] streamR T) -P-> (<[ streamR T ]> [|->] streamR T).
Proof. deal0 (cfilterF P). Defined.
Definition filterF_prod {T} (P : T -> bool) : productive (filterP P) (filterF P).
Proof. rewrite filterF_eq. deal1. Qed.
Hint Extern 0 (productive _ (filterF _)) => (aprd @filterF_prod) : cocoprd.

(** We use [cfixpoint_srwf] instead of [cfixpoint]. *)
Program Definition filter {T} P : <[ <[ streamR T ]> [|->] streamR T ]> :=
  cfixpoint_srwf (filterF P) (filterP P) _.
Next Obligation. coauto. Qed.

(** Now we need to prove that [filterP] is [well_founded_s].
  Using inductive proposition [firstP] makes it easier. [firstP P n s] means that
  there exists a element [x] satisfying [P x] among the first [n] elements of [s]. *)

Inductive firstP {T} (P : T -> bool) : nat -> <[ stream T ]> -> Prop :=
  | firstP0 s (FST0 : P (head s)) : firstP P 0 s
  | firstPmon s n (FSTn : firstP P n s) : firstP P (S n) s
  | firstPS s n (FSTn : firstP P n (tail s)) : firstP P (S n) s.

Definition firstP_mon {T} (P : T -> bool)
  (n m : nat) (LE : n <= m) s (FST : firstP P n s) :
  firstP P m s.
Proof.
  generalize dependent s. generalize dependent n. induction m; intros.
  - assert (n = 0) by nia; subst. auto.
  - inversion LE; subst; auto.
    apply firstPmon. eauto.
Qed.

Lemma firstP_case {T} (P : T -> bool)
  (n : nat) s (FST : firstP P (S n) s) :
  P (head s) \/ firstP P n (tail s).
Proof.
  generalize dependent s. generalize dependent n.
  induction n; intros; inversion FST; subst; auto.
  - inversion FSTn; subst; auto.
  - destruct (IHn _ FSTn); eauto.
    right. eapply firstP_mon; [|apply H]. nia.
Qed.

Lemma infinite_then_first {T} (P : T -> bool)
  s (INF : infinite_satisfying P s) :
  exists n, firstP P n s.
Proof.
  punfold INF. destruct INF. clear Sat_tail.
  generalize dependent t. generalize dependent h. generalize dependent s.
  induction m; intros; simpl in *; subst.
  - exists 0. econstructor. cosimpl_stream. auto.
  - unshelve epose proof (IHm (tail s) _ Sat_head t _).
    + rewrite <- Comm. rewrite applyn_prepost. reflexivity.
    + intros. destruct H as [n H]. exists (S n). apply firstPS. auto.
Qed.

(** Prove [well_founded_s] (partially with condition).
  Note that [well_founded_s p] is defined as [forall l, SAcc p l].  *)

Lemma filter_sacc {T} (P : T -> bool) :
  forall (n : nat),
  SAcc (filterP P) (level_if (infinite_satisfying P) (fun _ => level_each n)).
Proof.
  (** [coauto] does not provide full automation for proving [SAcc].
    However, since this relates to productivity, [solve_charm] can help with some parts. *)
  induction n.
  - apply _sacc_base. unfold level_if. solve_charm.
  - enough (forall m, SAcc (filterP P)
      (level_ififel (infinite_satisfying P) (firstP P m) (fun _ => level_each (S n)) (fun _ => level_each n))). {
      apply sacc_dimwise. intros. unfold level_if.
      destruct (classic (infinite_satisfying P a)).
      - destruct (infinite_then_first P _ H0). eexists. clear IHn. split; eauto.
        unfold level_ififel, level_if. solve_charm.
        exfalso. eapply n0. eauto.
      - eexists. split; eauto. solve_charm.
    }
    intros. unfold level_ififel, level_if in *. induction m.
    + apply _sacc_acc. intros. eapply _sacc_cmp; [|apply IHn]. clear IHn.
      unfold filterP in R_x. solve_charm.
      all : try solve [specialize (H1 a0); solve_charm; infpres].
      all : try solve [specialize (R_x1 a0); solve_charm; infpres].
      inversion f. rewrite Heq in FST0. inversion FST0.
    + apply _sacc_acc. intros. eapply _sacc_cmp; [|apply IHm]. clear IHn IHm.
      unfold filterP in R_x. solve_charm.
      all : try solve [specialize (H1 a0); solve_charm; infpres].
      all : try solve [specialize (R_x1 a0); solve_charm; infpres].
      specialize (R_x1 a0); solve_charm. eapply firstP_case in f.
      destruct f.
      * rewrite Heq in H. inversion H.
      * exfalso. eauto.
Qed.
Hint Extern 0 (SAcc (filterP _) _) => eapply filter_sacc : cocoprd.

Lemma filter_fix {T} P :
  forall (s : <[ streamR T ]>)
  (P_inf : infinite_satisfying P s),
  filterF P (filter P) s = filter P s.
Proof.
  (** We can end the proof by [coauto], but let's see what is going here. *)
  (* coauto. *)
  (** First we use [NonDgnFunCTT_dimeq], which is strong version of [full_eq_upto_unif] for NonDgnFunCTT. *)
  intros. eapply (@NonDgnFunCTT_dimeq <[ streamR T ]> (fun _ => streamR T)); intros.
  (** Then we can use main theorem for [SAcc] productive *)
  eapply srwf_fixpoint_sound_pre.
  - (** [filterP] is just canonical productivity. *)
    eapply filterF_prod.
  - (** Apply monotone lemma for [SAcc] *)
    eapply _sacc_cmp; swap 1 2.
    + eapply filter_sacc.
    + solve_charm.
Qed.
Global Opaque filter.

End StreamFilterImpl.

Module StreamFilter : StreamFilterType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl2 <+ StreamGrowing2Impl2 <+
  StreamHalfDoubleImpl <+ StreamZipImpl <+ StreamBisimImpl <+ StreamFilterImpl.

(** This represents one approach to defining [filter].
  Another approach is to find a 1-productive generating function that also has [filter] as its fixed point.
  The function:
  [fun self s => cons (filter_produce_head (proj2_sig s); self (filter_produce_tailpf (proj2_sig s)))]
  achieves this, where [filter_produce_head] and [filter_produce_tailpf] return the
  eventually occurring [P]-satisfying head and tail of stream [s] when [infinite_satisfying P s] holds.
  For implementation details, see [StreamFilterImpl2] in [src/example/e1_stream.v]. *)
