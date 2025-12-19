(* Coco tutorial 4: Coinductive Types and Semantic Polynomial Functor *)

(** To define corecursive functions using Coco,
  one should also define corecursive functions using Coco, not as we did in [t1_SynGuard.v].
  This is because we need to semantically decompose the structure of the coinductive types,
  where native Rocq define them syntactically.
  Until now, we used coinductive type defined in [LibStream.v].
  In this Chapter, we will define coinductive types (including stream) using Coco,
  so that we can use those types later in defining corecursive functions in Coco. *)

(* ################################################################# *)
(* Defining (Co)Inductive Types by Type Functor *)

(** To define coinductive types semantically, we need a deep understanding of what a coinductive type is.
  For example, what does it mean that [scons : (T * (stream T)) -> (stream T)] is a unique constructor for coinductive type [stream T]?
  (equivalently, what does it mean that [sdes : (stream T) -> (T * (stream T))] is a unique destructor for coinductive type [stream T]?)
  Mathematically, we are finding a solution to [T * (stream T) = stream T], meaning [stream T] is a fixpoint of (λ (X: Type). T * X). *)

(** Formally, inductive types and coinductive types are defined as initial algebra and final coalgebra of a type functor, respectively.
  Roughly, they are least fixed point and greatest fixed point of a function from [Type] to [Type].
  For example, consider [F : Type -> Type := fun X => unit + (T * X)].
  For a fixpoint [X] of [F], [X = F X = unit + (T * X)].
  This means 'being an element of [X]' is equivalent to 'being an element of [unit]' or 'being a pair of [T] and [X]'.
  Let's call the least/greatest fixed point μF/νF.
  Finding the smallest set means we accept elements (as of μF) only when inevitable by the fixpoint rule.
  For example, suppose nᵢ are in T. By the rule, [(tt : unit)] is in μF.
  Then (n₁, tt) is in μF. Applying the rule to (n₁, tt), (n₂, (n₁, tt)) is also in μF.
  Repeating this process, we can conclude that μF is equivalent to the set [list T]. *)

Inductive list (T : Type) : Type :=
  | lnil
  | lcons (hd : T) (tl : list T).

(** What about νF? It means we accept elements (as of νF) always, unless they violate the fixpoint rule.
  For example, take x = (n₀, (n₁, (n₂, ...))).
  To check whether x is in νF, we check whether (n₁, (n₂, ...)) is in νF.
  And for that, we check whether (n₂, (n₃, ...)) is in νF.
  Even if we repeat this process forever, we cannot find a violation of the fixpoint rule.
  So x is in νF, though it is not in μF.
  νF is equivalent to the coinductive type [colist T], which can be defined in Rocq as follows: *)

CoInductive colist (T : Type) : Type :=
  | cnil
  | ccons (hd : T) (tl : colist T).

(* ################################################################# *)
(* Strictly Positivity and Semantic Polynomial Functor *)

(** So far we talked about defining inductive/coinductive type as
  a initial algebra / final coalgebra (or just least/greatest fixed point) of a type functor [F : Type -> Type].
  However, not all type functors can be used to define inductive/coinductive type.
  Think about [F1] which cannot generate inductive/coinductive type. *)

Definition F1 : Type -> Type := fun X => X -> bool.

Fail Inductive F1_ind : Type :=
  | _Fa_ind_cons (x : F1 F1_ind).

Fail CoInductive F1_coind : Type :=
  | _Fa_ind_cons (x : F1 F1_coind).

(** The error message mentions "Non strictly positive occurrence of F1_(co)ind in F1 F1_(co)ind -> F1_(co)ind".
  Mathematically, [F1] has no fixed point since [X] and [F1 X] have different cardinality.
  Rocq's compiler uses a syntactic property called 'strictly positive'.
  It is well known that strictly positive functors can define (co)inductive types.
  Therefore, Rocq accepts only strictly positive functors for defining (co)inductive types. *)

(** To give structure to strictly positive functors, Coco uses the established concept of polynomial functors.
  This means the functor has polynomial form: algebraic structure of (dependent) arrow, (dependent) product, sum, and (co)induction.
  In Coco, we call a functor an SPE (semantic polynomial endofunctor) if it is isomorphic to a polynomial functor.
  We use SPE to define coinductive types and use their properties. *)

(** For example:
  - [list T] and [colist T] are isomorphic to the (co)inductive type defined by SPE (λX. unit + (T * X))
  - Binary tree is isomorphic to the inductive type defined by SPE (λX. unit + (T * X * X))
  - [stream T] is isomorphic to the coinductive type defined by SPE (λX. T * X)
  Let's look at a real example of defining coinductive types using Coco. *)

(* ################################################################# *)
(* Example of Coinductive Type Stream *)

Require Import coco.
Open Scope cocosym_scope.

(** Stage 0. State the spec of the coinductive type using Module Type. *)

(* Base Module Type for Stream *)
Module Type StreamType.
  Parameter stream : Type -> Type.
  Parameter sunfold : forall {T : Type}, stream T -> T * stream T.
  Parameter sfold : forall {T : Type}, T * stream T -> stream T.
  Parameter head : forall {T : Type}, stream T -> T.
  Parameter tail : forall {T : Type}, stream T -> stream T.
  Parameter cons : forall {T : Type}, T * stream T -> stream T.
  Parameter headcons_simpl : forall (T : Type) (n : T) (s : stream T), head (cons (n, s)) = n.
  Parameter tailcons_simpl : forall (T : Type) (n : T) (s : stream T), tail (cons (n, s)) = s.
  Parameter consheadtail_simpl : forall (T : Type) (s : stream T), cons (head s, tail s) = s.
  Parameter stream_bisim_then_eq : forall {T : Type}
    (Q : stream T -> stream T -> Prop)
    (Q_cond : forall (s1 s2 : stream T) (Q_rel : Q s1 s2), (head s1) = (head s2) /\ Q (tail s1) (tail s2))
    (s1 s2 : stream T)
    (Q_rel : Q s1 s2),
    s1 = s2.
  (** Here the tactic [cosimpl_stream] is optional. *)
  Tactic Notation "cosimpl_stream" :=
    repeat match goal with
    | |- context[@head ?T (@cons _ ?s)] =>
      rewrite (headcons_simpl T)
    | |- context[@tail ?T (@cons _ ?s)] =>
      rewrite (tailcons_simpl T)
    | |- context[@cons ?T (@head _ ?s, @tail _ ?s)] =>
      rewrite (consheadtail_simpl T)
    end.
  Tactic Notation "cosimpl_stream" "in" ident(H) :=
    repeat match type of H with
    | context[@head ?T (@cons _ ?s)] =>
      rewrite (headcons_simpl T) in H
    | context[@tail ?T (@cons _ ?s)] =>
      rewrite (tailcons_simpl T) in H
    | context[@cons ?T (@head _ ?s, @tail _ ?s)] =>
      rewrite (consheadtail_simpl T) in H
    end.
End StreamType.

(* Implementation Module for Stream *)
Module StreamImpl.
(** Stage 1. Build coinductive types using SPE, whose fixed point is your target coinductive type.
  You can build it from a Raw Structure. *)
(** [ρ⟬] and [⟭] wrap [cRawU] notations, and [(-)] denotes recursive accurance.
  For example, [streamR] represents coinductive type [stream T] where [stream T = T * (stream T)]. *)
Definition streamR (T : Type) : cRawU := ρ ⟬ T * (-) ⟭.
Arguments streamR : simpl never.
(** The coinductive type follows directly from the Raw Structure. *)
Definition stream T : Type := <[ streamR T ]>.
Arguments stream : simpl never.

(** The 'U' in [cRawU] indicates that the dimension of the coinductive family is [unit].
  This means that we are constructing a single coinductive type, not a family of coinductive types.
  To work with families of coinductive types, see [t6_Indexed.v]. *)

(** Stage 2. State fold and unfold for the target coinductive type.
  [cfold(U)] is always 1-productive and [cunfold(U)] is always (-1)-productive. *)
Definition sunfold {T : Type} : streamR T --> T [*] streamR T :=
  (streamR T).(cunfoldU).
Definition sfold {T : Type} : T [*] streamR T --> streamR T :=
  (streamR T).(cfoldU).
(** Add unfold hints for automation. *)
Hint Unfold sunfold : cococonsdes.
Hint Unfold sfold : cococonsdes.

Lemma productive_sunfold {T : Type} : productive (uniformP (consume 1)) (@sunfold T).
Proof. coauto. Qed.
Lemma productive_sfold {T : Type} : productive (uniformP (produce 1)) (@sfold T).
Proof. coauto. Qed.
(** Put the productivity information into the Hint Database. *)
Hint Extern 0 (productive _ sunfold) => (aprd @productive_sunfold) : cocoprd.
Hint Extern 0 (productive _ sfold) => (aprd @productive_sfold) : cocoprd.

(** Stage 3. State and prove bisimulation lemma,
  which will be used in proofs of properties of corecursive functions. (See [t5_Bsim.v] for details.)
  It states the condition of a relation [Q] to be a bisimulation (in stream).
  In simple cases, [coauto] will prove it automatically. *)
Lemma stream_bisim_then_eq_base {T : Type}
  (Q : <[ streamR T ]> -> <[ streamR T ]> -> Prop)
  (Q_cond : forall (s1 s2 : <[ streamR T ]>) (Q_rel : Q s1 s2),
    match (sunfold s1), (sunfold s2) with
    | (h1, t1), (h2, t2) =>
      h1 = h2 /\ Q t1 t2
    end) :
  forall (s1 s2 : <[ streamR T ]>)
  (Q_rel : Q s1 s2),
  s1 = s2.
Proof. coauto. Qed.

(** Stage 4. Define user-defined destructors and constructors, possibly using function combinators from the library.
  Using these blocks and combinators is highly recommended for automation.
  If you think that [sfold] and [sunfold] are enough, you can skip this stage.
  Here we use uncurried form of [cons] to state productivity easily, just as [sfold]. *)
Definition head {T : Type} : streamR T --> T :=
  cfst ⊚ sunfold.
Definition tail {T : Type} : streamR T --> streamR T :=
  csnd ⊚ sunfold.
Definition cons {T : Type} : T [*] streamR T --> streamR T :=
  sfold.
(** Add unfod hints for automation. *)
Hint Unfold head : cococonsdes.
Hint Unfold tail : cococonsdes.
Hint Unfold cons : cococonsdes.

(** Stage 4-1. Prove useful lemmas about the destructors and constructors. *)
(** For this kind of lemmas, the [counwinds] tactic is used to unfolds function combinator definitions and rewrites some basic related lemmas.
  If it can be solved by `solve [counwinds]`, then it can be also solved by `coauto`. *)
Lemma headcons_simpl {T : Type} (n : <[ T ]>) (s : <[ streamR T ]>) : head (cons ⦅n, s⦆) = n.
Proof.
  (* algebraically *)
  (* unfold head, cons. unfold fcompose. unfold sunfold, sfold.
  rewrite cunfoldU_cfoldU. reflexivity. *)
  coauto. Qed.
Lemma tailcons_simpl {T : Type} (n : <[ T ]>) (s : <[ streamR T ]>) : tail (cons ⦅n, s⦆) = s.
Proof. coauto. Qed.
Lemma consheadtail_simpl {T : Type} (s : <[ streamR T ]>) : cons ⦅head s, tail s⦆ = s.
Proof. coauto. Qed.

(** Stage 4-2. Build productivities of the destructors and constructors. *)
Lemma productive_head {T : Type} : productive (uniformP (consume 1)) (@head T).
Proof. coauto. Qed.
Lemma productive_tail {T : Type} : productive (uniformP (consume 1)) (@tail T).
Proof. coauto. Qed.
Lemma productive_cons {T : Type} : productive (uniformP (produce 1)) (@cons T).
Proof. coauto. Qed.
(** Put the productivity information into the Hint Database. *)
Hint Extern 0 (productive _ head) => (aprd @productive_head) : cocoprd.
Hint Extern 0 (productive _ tail) => (aprd @productive_tail) : cocoprd.
Hint Extern 0 (productive _ cons) => (aprd @productive_cons) : cocoprd.

(** Stage 4-3. Re-state bisimulation lemma using new constructors/destructors. *)
Lemma stream_bisim_then_eq {T : Type}
  (Q : <[ streamR T ]> -> <[ streamR T ]> -> Prop)
  (Q_cond : forall (s1 s2 : <[ streamR T ]>) (Q_rel : Q s1 s2),
    head s1 = head s2 /\ Q (tail s1) (tail s2)) :
  forall (s1 s2 : <[ streamR T ]>)
  (Q_rel : Q s1 s2),
  s1 = s2.
Proof. coauto. Qed.

(** Optional: The following tactics will be helpful in proofs,
  though manually rewriting lemmas is also acceptable. *)
Tactic Notation "cosimpl_stream" :=
  repeat match goal with
  | |- context[@head ?T (@cons _ ?s)] =>
    rewrite (@headcons_simpl T)
  | |- context[@tail ?T (@cons _ ?s)] =>
    rewrite (@tailcons_simpl T)
  | |- context[@cons ?T ⦅@head _ ?s, @tail _ ?s⦆] =>
    rewrite (@consheadtail_simpl T)
  end.
Tactic Notation "cosimpl_stream" "in" ident(H) :=
  repeat match type of H with
  | context[@head ?T (@cons _ ?s)] =>
    rewrite (@headcons_simpl T) in H
  | context[@tail ?T (@cons _ ?s)] =>
    rewrite (@tailcons_simpl T) in H
  | context[@cons ?T ⦅@head _ ?s, @tail _ ?s⦆] =>
    rewrite (@consheadtail_simpl T) in H
  end.

End StreamImpl.

(** Stage 5. Abstract the module.
  An external user may want to use the coinductive type (such as stream) without directly using the Coco library.
  The user can achieve it, even with no knowledge of coco, by importing the 'abstract' module instead of its implementation module. *)
Module Stream : StreamType :=
  StreamImpl.

(** This is identical to the definition in [LibStream.v] that we used in [t2_FO.v] and [t3_SO.v].
  Let's examine another example. *)

(* ################################################################# *)
(* Example of Coinductive Type Rosetree *)

(** Now we will define the coinductive type [rosetree], where [rosetree T = T * List.list (rosetree T)].
  This represents a coinductive type for trees with infinite depth,
  where each node can have any finite number of children.
  See the equivalent definition in [rosetree']. *)
CoInductive rosetree' (T : Type) : Type :=
  | rcons (v : T) (ch : List.list (rosetree' T)).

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

(* ################################################################# *)
(* Exercises for defining coinductive types *)

(** Exercise 4-1:
  Define coinductive type [bintreep] that satisfy the specifications given in the Module Type.
  It is a type of binary trees whose depth can be infinite.
  [bintreep T = unit + T * (bintreep T * bintreep T)] *)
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
  (* Parameter bintree_bisim_then_eq : (* FILL IN HERE *) . *)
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

Definition bintreeR (T : Type) : cRawU. (* FILL IN HERE *) Admitted.
Arguments bintreeR : simpl never.
Definition bintree (T : Type) : Type. (* FILL IN HERE *) Admitted.
Arguments bintree : simpl never.

Definition bunfold {T : Type} : bintreeR T --> T [*] bintreeR T [*] bintreeR T.
  (* FILL IN HERE *) Admitted.
Definition bfold {T : Type} : T [*] bintreeR T [*] bintreeR T --> bintreeR T.
  (* FILL IN HERE *) Admitted.
Hint Unfold bunfold : cococonsdes.
Hint Unfold bfold : cococonsdes.

Lemma bunfoldbfold_simpl {T : Type} (b : <[ T [*] bintreeR T [*] bintreeR T ]>) : bunfold (bfold b) = b.
Proof. (* FILL IN HERE *) Admitted.
Lemma bfoldbunfold_simpl {T : Type} (b : <[ bintreeR T ]>) : bfold (bunfold b) = b.
Proof. (* FILL IN HERE *) Admitted.

Lemma productive_bunfold {T : Type} : productive (uniformP (consume 1)) (@bunfold T).
Proof. (* FILL IN HERE *) Admitted.
Lemma productive_bfold {T : Type} : productive (uniformP (produce 1)) (@bfold T).
Proof. (* FILL IN HERE *) Admitted.

Hint Extern 0 (productive _ bunfold) => (aprd @productive_bunfold) : cocoprd.
Hint Extern 0 (productive _ bfold) => (aprd @productive_bfold) : cocoprd.

Global Opaque bunfold bfold.

Definition bhead {T : Type} : bintreeR T --> T.
  (* FILL IN HERE *) Admitted.
Definition bleft {T : Type} : bintreeR T --> bintreeR T.
  (* FILL IN HERE *) Admitted.
Definition bright {T : Type} : bintreeR T --> bintreeR T.
  (* FILL IN HERE *) Admitted.
Definition bcons {T : Type} : T [*] bintreeR T [*] bintreeR T --> bintreeR T.
  (* FILL IN HERE *) Admitted.
Hint Unfold bhead : cococonsdes.
Hint Unfold bleft : cococonsdes.
Hint Unfold bright : cococonsdes.
Hint Unfold bcons : cococonsdes.

Lemma bheadbcons_simpl {T : Type} (n : <[ T ]>) (l r : <[ bintreeR T ]>) : bhead (bcons ⦅n, l, r⦆) = n.
Proof. (* FILL IN HERE *) Admitted.
Lemma bleftbcons_simpl {T : Type} (n : <[ T ]>) (l r : <[ bintreeR T ]>) : bleft (bcons ⦅n, l, r⦆) = l.
Proof. (* FILL IN HERE *) Admitted.
Lemma brightbcons_simpl {T : Type} (n : <[ T ]>) (l r : <[ bintreeR T ]>) : bright (bcons ⦅n, l, r⦆) = r.
Proof. (* FILL IN HERE *) Admitted.
Lemma bconsbunfold_simpl {T : Type} (b : <[ bintreeR T ]>) : bcons ⦅bhead b, bleft b, bright b⦆ = b.
Proof. (* FILL IN HERE *) Admitted.

Lemma productive_bhead {T : Type} : productive (uniformP (consume 1)) (@bhead T).
Proof. (* FILL IN HERE *) Admitted.
Lemma productive_bleft {T : Type} : productive (uniformP (consume 1)) (@bleft T).
Proof. (* FILL IN HERE *) Admitted.
Lemma productive_bright {T : Type} : productive (uniformP (consume 1)) (@bright T).
Proof. (* FILL IN HERE *) Admitted.
Lemma productive_bcons {T : Type} : productive (uniformP (produce 1)) (@bcons T).
Proof. (* FILL IN HERE *) Admitted.
Hint Extern 0 (productive _ bhead) => (aprd @productive_bhead) : cocoprd.
Hint Extern 0 (productive _ bleft) => (aprd @productive_bleft) : cocoprd.
Hint Extern 0 (productive _ bright) => (aprd @productive_bright) : cocoprd.
Hint Extern 0 (productive _ bcons) => (aprd @productive_bcons) : cocoprd.

(* Lemma bintree_bisim_then_eq : (* FILL IN HERE *)
Proof. (* FILL IN HERE *) Admitted. *)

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

(* Module Bintree : BintreeType :=
  BintreeImpl. *)

Close Scope cocosym_scope.