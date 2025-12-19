(* Coco Tutorial 2: First Order Productivity *)

(** The Coco library provides a semantic approach to defining corecursive functions
   based on the concept of _productivity_. This is sometimes called _first order (FO)
   productivity_ to distinguish it from _second order (SO) productivity_ that we will
   encounter later. *)

(* ################################################################# *)
(* Example of Srepeat and Growing function *)

Require Import coco LibStream.
Open Scope cocosym_scope.

(** We will use the coinductive type defined in the [Stream] Module (or [StreamImpl] Module) from
  [LibStream.v]. Details about defining coinductive types will be covered later in [t4_SPE.v].
  The type is very similar to the stream we saw in [t1_SynGuard.v], with one key difference:
  The constructor [cons] has type [(T * stream T) -> stream T] instead of
  [T -> stream T -> stream T]. Uncurried form is convenient in Coco. 
  We also give destructors [head] and [tail]. *)
(* Check Stream.cons. *)
(* Check Stream.head. *)
(* Check Stream.tail. *)

(** Our first examples of corecursive functions are [srepeat] and [growing].
  We recommend using Module Type to specify the target function and implementing
  it later in an Implementation Module. This separation of specification from
  implementation details benefits users who want to use the function without
  needing to understand Coco's internals. *)

(* Module Type for srepeat, growing *)
Module Type StreamGrowingType <: StreamType.
  Include StreamType.
  (** [srepeat] is a fixpoint of [srepeatF], defined as
    [srepeat n = srepeatF n (srepeat n) = cons (n, srepeat n) = cons (n, (cons (n, ...)))].
    Essentially, [srepeat n] is a stream with [n] repeating all the way. *)
  Definition srepeatF {T : Type} (n : T) (self : stream T) : stream T :=
    cons (n, self).
  Parameter srepeat : forall {T : Type}, T -> stream T.
  (** For [srepeat], we only need the [srepeat_fix] property. *)
  Parameter srepeat_fix : forall {T} (n : T), srepeatF n (srepeat n) = srepeat n.

  (** [growing g] is a fixpoint of [growingF g], defined as:
    [growing g n = growingF g (growing g) n = cons (n, growing g (g n)) = cons (n, (cons ((g n), ...)))]. *)
  Definition growingF {T : Type} (g : T -> T)
    (self : T -> stream T) (n : T) : stream T :=
    cons (n, self (g n)).
  Parameter growing : forall {T : Type} (g : T -> T), T -> stream T.
  Parameter growing_fix : forall {T : Type} (g : T -> T), growingF g (growing g) = growing g.
End StreamGrowingType.

(* Implementation Module for srepeat, growing *)
Module StreamGrowingImpl.
Import StreamImpl.

(**
  Let's define [srepeatF] again in the Implementation Module.
  By sharing the name and definition between the Implementation Module and the Specification Module type,
  Module [StreamGrowingImpl] can be set to have Module Type [StreamGrowingType].

  Note : The definition below is temporary, hence the name [srepeatF_tmp].
  The improved version, named [srepeatF] then, will be soon explained. *)
Definition srepeatF_tmp {T : Type} (n : <[ T ]>) : streamR T --> streamR T :=
  fun self => cons (n, self).
(** The type of [srepeatF_tmp T n] is [streamR T --> streamR T],
  which is definitionally equal to original [stream T -> stream T],
  but contains useful information which Coco requires for corecursive reasoning.

  [streamR T] is casted into a Coinductive-leafed Type Tree (type [CTT]),
  which serves as domain or codomain of corecursive functions.
  The [<[ ]>] notation converts [CTT] to [Type].
  Hence, [<[ streamR T ]>], of type [Type], is the type of [stream T] that the user actually wants.
  [G1 --> G2] is a notation for [<[G1]> -> <[G2]>].

  Constant types are automatically coerced to Constant CTTs.
  [<[ T ]>] is the type from the constant CTT, and is definitionally equal to [T]. *)

(** Now let us define [srepeat_tmp] as a fixpoint of [srepeatF_tmp].
  The fixpoint function needs a default element, typically provided by the [coauto] tactic.

  Note : [srepeat] will be defined as a fixpoint of [srepeatF] later. *)
Program Definition srepeat_tmp {T : Type} (n : T) : <[ streamR T ]> :=
  cfixpoint (srepeatF_tmp n) _.
Next Obligation. coauto. Qed.

(** Now we want to have the fixpoint lemma for [srepeat_tmp].
  In fact, it is the only required property for [srepeat_tmp].
  (Uniqueness of the fixpoint, though rarely used, can be manually proved from fixpoint lemma, 
    or provided by [fixpoint_unique]. )
  To have it, we need to show that [srepeat_tmp] is indeed well-defined.

  The well-definedness of [srepeat_tmp] comes from how [srepeatF_tmp] directly wraps
  the recursive call ([self]) with [cons], making it 1-productive (ignoring the constant type [T]). *)
Lemma srepeat_tmp_fix {T : Type} (n : <[ T ]>) : srepeatF_tmp n (srepeat_tmp n) = srepeat_tmp n.
Proof.
  apply fixpoint_sound.
  (** But how can we show that it is 1-productive ...? *)
Abort.

(** It is of course mathematically and practically possible to show the 1-productivity of [srepeatF_tmp].
  However, it might be slightly cumbersome to prove it manually, especially for beginners.
  Coco enables automation in this case, so let's do it the other way. *)

(** We strongly recommend the users to use _function combinators_ to define generating functions such as [srepeatF].
  The definition below uses some of them : [⊚], [⊗], [cid] and [Ⓒ].
  Do not worry. They have simple definitions, and will be explained soon. *)
Definition srepeatF {T : Type} (n : <[ T ]>) : (streamR T) --> (streamR T) :=
  cons ⊚ ((Ⓒ n) ⊗ cid).

(** Coco's tactics can automatically prove that [srepeatF] is 1-productive when defined
  using provided function combinators like [compose], [fpair], [cid] and [cconst]. *)
(* Print compose. *)
(* Print fpair. *)
(* Print cid. *)
(* Print cconst. *)

(** Here is what combinators do :
  - [compose] (with notation [⊚]) is a simple function composition : 
    [g ⊚ f = compose g f = fun x => g (f x)].
  - [fpair] (with notation [⊗]) is pairing of two functions : 
    [f1 ⊗ f2 = fpair f1 f2 = (fun x => (f1 x, f2 x))].
  - [cid] (with notation [▲]) is an identity function : 
    [▲ = cid = id].
  - [cconst] (with notation [Ⓒ]) is a constant function :
    [Ⓒ x = cconst x = (fun _ => x)].
  By unfolding any combinator, you can always restore the definition written in more customary way. *)

(** The function combinators' types involve [CTT] and related notations.
  - [T * (stream T) = <[ T [*] (streamR T) ]>]
  - [T -> (stream T) = <[ T [->] (streamR T) ]>] *)

(** We can draw a diagram to see how we can define [srepeatF n] using function combinators.
     ┌━━━━━━━━━━━┐
     │ streamR T │
     └━━━━━━━━━━━┘
   Ⓒ n│        │cid
       ↓        ↓
     ┌━━━┐     ┌━━━━━━━━━━━┐
     │ T │ [*] │ streamR T │
     └━━━┘     └━━━━━━━━━━━┘
       │        │
       ↓  cons  ↓
      ┌━━━━━━━━━━━┐
      │ streamR T │
      └━━━━━━━━━━━┘ 
*)

(** Define [srepeat] as a fixpoint of [srepeatF]. *)
Program Definition srepeat {T : Type} (n : T) : <[ streamR T ]> :=
  cfixpoint (srepeatF n) _.
Next Obligation. coauto. Qed.

(** Now we obtain the fixpoint lemma.
  While [coauto] can prove this automatically, let's examine the process: *)
Lemma srepeat_fix {T : Type} (n : <[ T ]>) : srepeatF n (srepeat n) = srepeat n.
Proof.
  (* coauto. *)
  (** [fixtac] transforms the goal into [productive (uniformP produce1)] property, 
    which means 1-productive, by [fixpoint_sound]. *)
  fixtac.
  (** [unfold_func] expands the generating function's definition *)
  unfold_func.
  (** [foinit] calculates the generating function's productivity through decomposition *)
  foinit.
  (** [solve_charm] proves that productivity implies 1-productivity.
      This is typically the most computationally intensive step. *)
  solve_charm.
Qed.
(** After establishing [srepeat_fix], we do not need the exact definition of [srepeat].
   Set it as [Opaque]. *)
Global Opaque srepeat.

(* growing *)
(** Now consider [growingF]. In the Module Type, [growingF g] has the type [(T -> stream T) -> (T -> stream T)].
  [T -> stream T] can be thought of as type from a single [CTT], [T [->] streamR T].
  To handle the exponent CTT ([->]), we introduce new combinators, [cecurry]/[cgecurry] and [ceapp]/[cgeapp].
  - [cecurry] is a currying function :
    [cecurry f = (fun x a => f (x,a))]
  - [cgecury] is a generalized version of [cecurry], copying argument for easy use : 
    [cgecurry f = (fun x a => f (a,(x,a))) ]
  - [ceapp] is a application function, coupled with [cecurry] in most cases : 
    [ceapp = (fun (f,x) => f x) ]
  - [cgeapp] is a generalized version of [ceapp], inserting [g : A1 -> A2] in domain : 
    [cgeapp g = (fun (f,x) => f (g x))]
  Also we need [fproduct] which is product of two functions : 
  [f1 ⊠ f2 = fproduct f1 f2 = (fun (x1, x2) => (f1 x1, f2 x2))].
  You can see the definition by [Print] command. *)
(* Print cecurry. *)
(* Print cgecurry. *)
(* Print ceapp. *)
(* Print cgeapp. *)
(* Print fproduct. *)

(** We can draw a diagram to see how we can define [growingF g] using function combinators.
      ┌━━━━━━━━━━━━━━━━━━┐
      │ T [->] streamR T │
      └━━━━━━━━━━━━━━━━━━┘
        │            ┌━━━┐     ┌━━━━━━━━━━━━━━━━━━━━━━━━━━┐
        │            │ T │ [*] │ (T [->] streamR T) [*] T │
        │            └━━━┘     └━━━━━━━━━━━━━━━━━━━━━━━━━━┘
        │              │cid          │cgeapp(g) 
        │              ↓             ↓  
        │            ┌━━━┐     ┌━━━━━━━━━━━┐
        │cgecurry(   │ T │ [*] │ streamR T │                 )
        │            └━━━┘     └━━━━━━━━━━━┘
        │              │             │
        │              ↓    cons     ↓  
        │            ┌━━━━━━━━━━━━━━━━━┐
        │            │    streamR T    │
        ↓            └━━━━━━━━━━━━━━━━━┘
      ┌━━━━━━━━━━━━━━━━━━┐
      │ T [->] streamR T │
      └━━━━━━━━━━━━━━━━━━┘ 
*)

Definition growingF {T : Type} (g : T --> T) : (T [->] streamR T) --> (T [->] streamR T) :=
  cgecurry (cons ⊚ (cid ⊠ (cgeapp g))).
Program Definition growing {T} g : <[ T [->] streamR T ]> :=
  cfixpoint (growingF g) _.
Next Obligation. coauto. Qed.
Lemma growing_fix {T : Type} (g : T --> T) : growingF g (growing g) = growing g.
Proof.
  (* coauto. *)
  fixtac. unfold_func.
  (** [foinit] consists of two steps: [foinit_pre] and [fo_crunch].
    [foinit_pre] applies the [productive_inclusion'] theorem
    while [fo_crunch] computes canonical productivity. *)
  foinit_pre.
  - fo_crunch.
  - solve_charm.
Qed.
Global Opaque growing.

(** In the proofs above, the [fixtac] tactic uses a lemma to convert from fixpoint
  to 1-productivity. Then [fo_crunch] computes the productivity from its structure, 
  possible because the generating function is composed of function combinators 
  whose productivity is pre-proven in the library. *)

End StreamGrowingImpl.

(** By assigning Module Type to the Implementation Module, we complete our
  corecursive function definitions. Users can now either:
  - Use [StreamGrowing] for the abstract module without Coco implementation details
  - Use [StreamGrowingImpl] to define more corecursive functions with Coco *)
Module StreamGrowing : StreamGrowingType :=
  StreamImpl <+ StreamGrowingImpl.

(* ################################################################# *)
(* Example of Map function *)

(** Let's define a mapping function for streams *)
Module Type StreamMapType <: StreamGrowingType.
  Include StreamGrowingType.
  Definition mapF {T1 T2 : Type} (g : T1 -> T2)
    (self : stream T1 -> stream T2) (x : stream T1) : stream T2 :=
    cons (g (head x), self (tail x)).
  Parameter map : forall {T1 T2 : Type} (g : T1 -> T2), stream T1 -> stream T2.
  Parameter map_fix : forall {T1 T2 : Type} (g : T1 -> T2), mapF g (map g) = map g.
End StreamMapType.

Module StreamMapImpl1.
Import StreamImpl.

(** We can draw a diagram to see how we can define [mapF g] using function combinators.
    ┌━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┐
    │ <[streamR T1]> [->] streamR T2 │
    └━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┘
      │         ┌━━━━━━━━━━━━━━━━┐     ┌━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┐
      │         │ <[streamR T1]> │ [*] │ (<[streamR T1]> [->] streamR T2) [*] <[streamR T1]> │
      │         └━━━━━━━━━━━━━━━━┘     └━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┘
      │                │↯ (fun x => g (head x))    │cgeapp(↯ tail) 
      │                ↓                                  ↓  
      │              ┌━━━━┐                    ┌━━━━━━━━━━━━┐
      │cgecurry(     │ T2 │        [*]         │ streamR T2 │                                 )
      │              └━━━━┘                    └━━━━━━━━━━━━┘
      │                │                         │
      │                ↓         cons            ↓  
      │              ┌━━━━━━━━━━━━━━━━━━━━━━━━━━━━┐
      │              │          streamR T         │
      ↓              └━━━━━━━━━━━━━━━━━━━━━━━━━━━━┘
    ┌━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┐
    │ <[streamR T1]> [->] streamR T2 │
    └━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┘
*)

(** For functions with constant type domain, we do not need to consider its productivity
  (unless the size of the image is 1).
  As [<[ streamR T1 ]>] is constant type, 
  [g ⊚ head : <[ streamR T1 ]> --> T2] and [tail : <[ streamR T1 ]> --> <[ streamR T2 ]>]
  are such examples. 

  [cany] is a function combinator that simply casts its argument,
  indicating we do not know or consider its productivity. 

  [cfalt] (with notation [↯]) is same as [cany] except that CTTs for domain and codmain are implicit. *)
(* Print cany. *)
(* Print cflat. *)

Definition mapF {T1 T2 : Type} (g : T1 --> T2) :
    (<[ streamR T1 ]> [->] streamR T2) --> (<[ streamR T1 ]> [->] streamR T2) :=
  cgecurry (cons ⊚ ((↯ (g ⊚ head)) ⊠ (cgeapp (↯ tail)))).
Program Definition map {T1 T2} g : <[ <[ streamR T1 ]> [->] streamR T2 ]> :=
  cfixpoint (mapF g) _.
Next Obligation. coauto. Qed.
Lemma map_fix {T1 T2 : Type} (g : T1 --> T2) : mapF g (map g) = map g.
Proof. coauto. Qed.
Global Opaque map.

End StreamMapImpl1.

(** While including Module Types in a Module Type, the diamond problem can occur. 
  Please stack Modules linearly. *)
Module StreamMap1 : StreamMapType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl1.

(* ################################################################# *)
(* More about Productivity *)

(** A function's m-productivity means, intuitively, that it adds at least m constructors to its argument.
  Adding the concept of depth (linked to the number of outermost constructors), we can say:
  "For all c, to ensure (f c) up to depth n, we only need to see c up to depth (n-m)."
  This is called "m-productive at n".
  A function, that is m-productive at all n, is said to be m-productive.
  Formally, Coco expresses this as:
  [productive (uniformP (fun (n : nat) => if m <=? n then Some (n - m) else None)) f]
  [fun (n : nat) => if m <=? n then Some (n - m) else None)] is long, so use [consume], [produce] for negative m, non-negative m each. *)

(* Print consume. *)
(* Print produce. *)

(** [uniformP] provides standard, uniform productivity wrapping.
  [uniformP] will be enough to express productivity of simple common functions.
  'Uniform' means that we consider depth equally (uniformly) across all dimension branches.
  For example, with [f : ((streamR T) [*] (streamR T)) --> (nat [->] (streamR T))],
  [productive (uniformP (produce m) f] means:
  "For all c : <[ (streamR T) [*] (streamR T) ]>, to ensure (f c a) up to depth n
  for all a : nat, we only need to see both (fst c) and (snd c) up to depth (n-m)."
  [Some] indicates whether there is any requirement for domain.
  That is, for [p : nat -> option nat] and [n : nat],
  if [p n = None], then we can ensure [f c] up to depth n, without ensuring about [c].
  In some cases, requiring 0 ([Some 0]) and requiring nothing ([None]) are different.
  Note that [productive (uniformP (produce 1))] property suffices to give a fixed point. *)

Module Test_fo.
  Import StreamImpl.

  (** cons is 1-productive (ignoring constant type parts) *)
  Goal forall T, productive (uniformP (produce 1)) (@cons T).
  Proof. intros. coauto. Qed.

  (** tail is (-1)-productive *)
  Goal forall T, productive (uniformP (consume 1)) (@tail T).
  Proof. intros. coauto. Qed.

  (** For f n-productive and g (m)-productive, g ⊚ f is (n+m)-productive. *)
  Goal forall T n m
    (f : ((streamR T) [*] (streamR T)) --> (streamR T))
    (g : (streamR T) --> ((streamR T) [+] (streamR T))),
      (productive (uniformP (produce n)) f) ->
      (productive (uniformP (produce m)) g) ->
    productive (uniformP (produce (n+m))) (g ⊚ f).
  Proof. intros. coauto. Qed.

End Test_fo.

(* ################################################################# *)
(* Example of Growing2 function *)

Module Type StreamGrowing2Type <: StreamMapType.
  Include StreamMapType.
  Definition growing2F {T : Type} (g : T -> T) (n : T) (self : stream T) : stream T :=
    cons (n, map g self).
  Parameter growing2 : forall {T : Type} (g : T -> T) (n : T), stream T.
  Parameter growing2_fix : forall {T : Type} (g : T -> T) (n : T), growing2F g n (growing2 g n) = growing2 g n.
End StreamGrowing2Type.

Module StreamGrowing2Impl.
Import StreamImpl StreamMapImpl1.
(** Here we need [map g] of [(streamR T) --> (streamR T)] type, 
  not [<[ <[ streamR T1 ]> [->] streamR T2 ]>] type. *)
Definition map' {T1 T2} g : (streamR T1) --> (streamR T2) := map g.

(** We can draw a diagram to see how we can define [growing2F g n] using function combinators.
     ┌━━━━━━━━━━━┐
     │ streamR T │
     └━━━━━━━━━━━┘
   Ⓒ n│        │map g
       ↓        ↓
     ┌━━━┐     ┌━━━━━━━━━━━┐
     │ T │ [*] │ streamR T │
     └━━━┘     └━━━━━━━━━━━┘
       │        │
       ↓  cons  ↓
      ┌━━━━━━━━━━━┐
      │ streamR T │
      └━━━━━━━━━━━┘ 
*)

Definition growing2F {T : Type} g (n : <[[T]]>) : streamR T --> streamR T :=
  cons ⊚ ((Ⓒ n) ⊗ (map' g)).
Program Definition growing2 {T} g n : <[ streamR T ]> :=
  cfixpoint (growing2F g n) _.
Next Obligation. coauto. Qed.

Lemma growing2_fix {T} (g : T --> T) n : growing2F g n (growing2 g n) = growing2 g n.
Proof. coauto. Abort.
(** The [coauto] tactic cannot complete the fixpoint lemma proof for [growing2].
  The unresolved subgoal shows [productive ?Goal (map' g)] - we have not proven
  that [map' g] is 0-productive. Previously, we only used function combinators
  with pre-proven productivity. *)

(** We can prove 0-productivity of [map g] manually as:
  [productive (uniformP (produce 0)) (map g)]
  But manually proving productivity for recursive corecursive functions is complex. *)
Lemma map_prod {T1 T2 : Type} (g : T1 --> T2) : productive (uniformP (produce 0)) (map' g).
Proof.
  (* start induction on n : level (streamR T2) *)
  unshelve epose proof (@level_wflt_wf (streamR T1) inhabited_unit) as wf.
  intro n. induction n as [n IH] using (well_founded_ind wf).
  (* unfolds map *)
  rewrite <- map_fix.
  replace (mapF g (map g)) with
    (cons ⊚ (((↯ g) ⊚ head) ⊗ ((map' g) ⊚ tail))) by reflexivity.
  (* preprocessing, productive_at version of tactic [foinit_pre] *)
  change_G2H.
  eapply productive_at_inclusion.
  (* crunch *)
  - eapply (productive_at_composition); [| eapply productive_cons].
    intros. destruct m; [| unfold productive_at, eq_upto; simpl; eauto].
    eapply (productive_at_fpair).
    + eapply productive_at_composition; intros.
      * eapply productive_head.
      * eapply productive_cany.
    + eapply productive_at_composition; [intros; eapply productive_tail |].
      intros c1 c2 EQ. apply IH.
      * clear IH EQ. unfold level_wflt. solve_charm.
      * intros. simpl in *. eapply (EQ m). exact H0.
  (* last computation *)
  - solve_charm.
Qed.
(** Add the productivity lemma to the hint database for automation *)
Hint Extern 0 (productive _ (map' _)) => (aprd @map_prod) : cocoprd.

(** Now we can automatically prove the [growing2] fixpoint lemma *)
Lemma growing2_fix {T : Type} (g : T --> T) n : growing2F g n (growing2 g n) = growing2 g n.
Proof. coauto. Qed.
Global Opaque growing2.

End StreamGrowing2Impl.

Module StreamGrowing2 : StreamGrowing2Type :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl1 <+ StreamGrowing2Impl.

(** We have seen that using functions in other corecursive definitions requires
  proving their productivity. Manual proofs are complex even for simple
  functions like map. Fortunately, second order productivity offers
  an automatic approach for proving productivity while defining functions.
  See [t3_SO.v]. *)

(* ################################################################# *)
(* Example of Applyn *)

(** This Implementation Module states productivity of [applyn] using induction.
  [applyn] is already defined in the library, 
  so there are no Module Type for this Implementation Module. *)
(* Print applyn. *)

Module StreamTailkImpl.
Import StreamImpl.

(** Note that the extensional equality of two recursive functions 
  tends to require more than just [reflexivity]. *)
(* Print applyn. *)
Fixpoint applyn' {T} (f : (streamR T) --> (streamR T)) (n: nat) :=
  match n with
  | 0 => cid
  | S m => f ⊚ (applyn' f m)
  end.
Lemma applyn_eq {T} (f : (streamR T) --> (streamR T)) :
  applyn f = applyn' f.
Proof.
  extensionality n. induction n.
  - reflexivity.
  - simpl. unfold compose. rewrite IHn. ss.
Qed.

Lemma tailk_prod {T : Type} k :
  productive (uniformP (consume k)) (applyn (@tail T) k).
Proof.
  rewrite applyn_eq.
  (** [coauto] can not do induction automatically. *)
  induction k; coauto.
Qed.
Hint Extern 0 (productive _ (applyn tail _)) => (aprd @tailk_prod) : cocoprd.

End StreamTailkImpl.


(* ################################################################# *)
(** Exercise 2-1:
  Define corecursive function [fibonacci] that satisfy
  the specifications given in the Module Type.
  Replace the definition of the generating functions and prove the admitted lemmas.
  Here we assume that we've already defined 0-productive corecursive function [zip]: 
  [zip] is a corecursive function which zips two input streams into a stream with [g : T * T -> T].
  We will implement [zip] and prove its productivity in [t3_SO.v]. *)

Definition nadd : (nat * nat) -> nat := fun x => match x with (n,m) => n+m end.

Module Type StreamFibType <: StreamType.
  Include StreamGrowing2Type.
  Definition zipF {T} (g: T * T -> T)
    (self : stream T * stream T -> stream T) (sp : stream T * stream T) :=
    cons (g (head (fst sp), head (snd sp)), self (tail (fst sp), tail (snd sp))).
  Parameter zip : forall {T : Type} (g: T * T -> T), stream T * stream T -> stream T.
  Parameter zip_fix : forall {T : Type} (g: T * T -> T), zipF g (zip g) = zip g.

  Definition fibonacciF (self : stream nat) : stream nat :=
    cons (0, (cons (1, (zip nadd (self, (tail self)))))).
  Parameter fibonacci : stream nat.
  Parameter fibonacci_fix : fibonacciF fibonacci = fibonacci.
End StreamFibType.

Module StreamFibImpl.
Import StreamImpl.

Definition zipF {T} (g: T * T -> T)
  (self : stream T * stream T -> stream T) (sp : stream T * stream T) :=
  cons (g (head (fst sp), head (snd sp)), self (tail (fst sp), tail (snd sp))).
Definition zip : forall {T : Type} (g: T * T -> T), streamR T [*] streamR T --> streamR T. Admitted.
Lemma zip_fix : forall {T : Type} (g: T * T -> T), zipF g (zip g) = zip g. Admitted.
Lemma zip_prod {T : Type} (g: T [*] T --> T) : productive (uniformP (produce 0)) (zip g). Admitted.
Hint Extern 0 (productive _ (zip _)) => (aprd @zip_prod) : cocoprd.

Definition fibonacciF : streamR nat --> streamR nat :=
  (* REPLACE THE DEFINITION USING FUNCTION COMBINATORS *)
  fun self => cons (0, (cons (1, (zip nadd (self, (tail self)))))).

Program Definition fibonacci : <[ streamR nat ]> :=
  cfixpoint fibonacciF _.
Next Obligation. (* FILL IN HERE *) Admitted.

Lemma fibonacci_fix : fibonacciF fibonacci = fibonacci.
Proof. (* FILL IN HERE *) Admitted.
Global Opaque fibonacci.

End StreamFibImpl.

Module StreamFib : StreamFibType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl1 <+ StreamGrowing2Impl <+ StreamTailkImpl <+ 
  StreamFibImpl.


(* ################################################################# *)
(* 1/n-productivity *)

(** Though many corecursive definitions are from 1-productive generating functions, 
  sometimes using non 1-productive generating function is more convinient. 
  One of the example is recursive-corecursive function case, which needs some manual intervention (See [t9_SAcc.v]). 
  Another example is mutual corecursive function case. 
  Coco handles this case with 1/n-productivity with same automation as 1-productive case. *)

(** A function is 1/n-productive if it is p-prouctive where p^n implies 1-productivity.
  (p^n = p <.> p <.> ... <.> p) 
  For 1/n-productive function f, f^n is 1-productive: we get unique fixed point of f^n. 
  Coco ensures that the fixed point is also a unique fixed point of f. *)


(* ################################################################# *)
(* Example of Tweedle *)

(** [tweedle] is a wrapping of a pair of mutual corecursive functions: 
  [tweedledum (n : T) : stream T := tweedledee n]
  [tweedledee (n : T) : stream T := cons (n, tweedledum n)]
  [tweedle = (tweedledum, tweedledee)]. 
  
  If we use form of [tweedledum = F1 ⊚ tweedledee] and [tweedledee = F2 ⊚ tweedledum], 
  [F1 = id] is 0-productive and [F2 = fun x => con (n, x)] is 1-productive.
  One may define [tweedledum] as a fixed point of [F1 ⊚ F2], which is 1-productive.
  However, this kind of method may not work for more general cases.
  So we define [tweedle] as a fixedpoint of 1/2-productive function. *)

Module Type StreamTweedleType <: StreamType.
  Include StreamFibType.
  Definition tweedleF {T}
    (self : (T -> stream T) * (T -> stream T)) : (T -> stream T) * (T -> stream T) :=
    (snd self, fun n => cons (n, fst self n)).
  Parameter tweedle : forall {T}, (T -> stream T) * (T -> stream T).
  Parameter tweedle_fix : forall {T}, @tweedleF T tweedle = tweedle.
  Definition tweedledum {T} : T -> stream T := fst tweedle.
  Definition tweedledee {T} : T -> stream T := snd tweedle.
End StreamTweedleType.

Module StreamTweedleImpl.
Import StreamImpl.

Definition tweedleF {T : Type} : (T [->] streamR T) [*] (T [->] streamR T) --> (T [->] streamR T) [*] (T [->] streamR T) :=
  (cid ⊠ (cgecurry (cons ⊚ (cid ⊠ ceapp)))) ⊚ ccommutator.

(** After defining generating function with function combinators, 
  define its fixed point using [cfixpoint_n] instead of [cfixpoint] and add argument [n] (here, 2). *)
Program Definition tweedle {T : Type} : <[ (T [->] streamR T) [*] (T [->] streamR T) ]> :=
  cfixpoint_n tweedleF 2 _.
Next Obligation. coauto. Qed.

(** Then fixed point theorem is free from 1/2-productivity. *)
Lemma tweedle_fix {T : Type} : @tweedleF T tweedle = tweedle.
Proof. coauto. Qed.
Global Opaque tweedle.

Definition tweedledum {T} : <[T [->] stream T]> := cfst tweedle.
Hint Unfold tweedledum : cocounfold.
Definition tweedledee {T} : <[T [->] stream T]> := csnd tweedle.
Hint Unfold tweedledee : cocounfold.

End StreamTweedleImpl.

Module StreamTweedle : StreamTweedleType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl1 <+ StreamGrowing2Impl <+ StreamTailkImpl <+ 
  StreamFibImpl <+ StreamTweedleImpl.


(* ################################################################# *)
(** Exercise 2-2:
  Define corecursive function [pingpong] that satisfy
  the specifications given in the Module Type.
  Replace the definition of the generating functions and prove the admitted lemmas.
  Here we assume that we've already defined 0-productive corecursive function [zip].

  [pingpong] is a wrapping of a pair of mutual corecursive functions: 
  [ping (n : T) : stream T := pong (g1 n)]
  [pong (n : T) : stream T := cons (n, zip g2 (ping n, pong n))]
  [pingpong n = (ping n, pong n)]. *)

Module Type StreamPingpongType <: StreamType.
  Include StreamTweedleType.
  Definition pingpongF {T} (g1 : T -> T) (g2 : T * T -> T) (self : T -> (stream T * stream T)) (n : T) : stream T * stream T :=
    (snd (self (g1 n)), cons (n, zip g2 (self n))).
  Parameter pingpong : forall {T} (g1 : T -> T) (g2 : T * T -> T), T -> (stream T * stream T).
  Parameter pingpong_fix : forall {T} (g1 : T -> T) (g2 : T * T -> T), pingpongF g1 g2 (pingpong g1 g2) = pingpong g1 g2.
  Definition ping {T} (g1 : T -> T) (g2 : T * T -> T) (n : T) : stream T := fst (pingpong g1 g2 n).
  Definition pong {T} (g1 : T -> T) (g2 : T * T -> T) (n : T) : stream T := snd (pingpong g1 g2 n).
End StreamPingpongType.

Module StreamPingpongImpl.
Import StreamImpl StreamFibImpl.

(** Hint : use [cfst], [csnd] as function combinators for [fst] and [snd]. *)
(* Print cfst. *)
(* Print csnd. *)
Definition pingpongF {T} (g1 : T -> T) (g2 : T * T -> T) : (T [->] (streamR T [*] streamR T)) --> (T [->] (streamR T [*] streamR T)) :=
  (* REPLACE THE DEFINITION USING FUNCTION COMBINATORS *)
  fun self n => (snd (self (g1 n)), cons (n, zip g2 (self n))).

Program Definition pingpong {T : Type} (g1 : T -> T) (g2 : T * T -> T) : <[ (T [->] (streamR T [*] streamR T)) ]> :=
  cfixpoint_n (pingpongF g1 g2) 2 _.
Next Obligation. (* FILL IN HERE *) Admitted.

Lemma pingpong_fix {T : Type} (g1 : T -> T) (g2 : T * T -> T) : pingpongF g1 g2 (pingpong g1 g2) = pingpong g1 g2.
Proof. (* FILL IN HERE *) Admitted.
Global Opaque pingpong.

Definition ping {T} (g1 : T -> T) (g2 : T * T -> T) (n : T) : stream T := fst (pingpong g1 g2 n).
Hint Unfold ping : cocounfold.
Definition pong {T} (g1 : T -> T) (g2 : T * T -> T) (n : T) : stream T := snd (pingpong g1 g2 n).
Hint Unfold pong : cocounfold.

End StreamPingpongImpl.

Module StreamPingpong : StreamPingpongType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl1 <+ StreamGrowing2Impl <+ StreamTailkImpl <+ 
  StreamFibImpl <+ StreamTweedleImpl <+ StreamPingpongImpl.

Close Scope cocosym_scope.