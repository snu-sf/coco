(* Coco Tutorial 1: Syntactic Guard and Productivity *)

(** Coco is a Rocq library for defining corecursive functions.
  While native Rocq has a functionality of defining coinductive types and corecursive functions,
  Coco extends these capabilities.
  Let's look at some examples. *)

(* ################################################################# *)
(* Defining Coinductive Types *)

Module Stream_t0.
(** The [stream] type is the fundamental example of a coinductive type.
  You can think of it as an infinite list.
  For any type [T], if [x] has type [stream T], then [cons n x] also has type [stream T],
  where [n] is of type [T]. *)
CoInductive stream (T : Type) : Type :=
  | cons (n : T) (tl : stream T).
Arguments cons {T} n tl.

(** [cons] serves as the constructor for the coinductive type [stream T]. *)
(* Print cons. *)

(** Using [head] and [tail] as destructors provides a more intuitive interface
  compared to direct pattern matching. *)
Definition head {T} (s : stream T) : T :=
  match s with
  | cons n _ => n
  end.
Definition tail {T} (s : stream T) : stream T :=
  match s with
  | cons _ tl => tl
  end.

End Stream_t0.

Module Stream2_t0.
(** You can also define coinductive types with explicit destructors. *)
Variant stream_des {T : Type} (self : Type) : Type :=
  | _stream_des (n : T) (s : self).
CoInductive stream (T : Type) : Type :=
  cons {des : @stream_des T (stream T)}.
Arguments cons {T}.
Arguments des {T}.

Definition head {T : Type} (s : stream T) : T :=
  match des s with
  | _stream_des _ n _ => n
  end.
Definition tail {T : Type} (s : stream T) : stream T :=
  match des s with
  | _stream_des _ _ t => t
  end.

End Stream2_t0.

(* ################################################################# *)
(* Defining Corecursive Functions *)

Import Stream_t0.
(** A corecursive function is a self-referential function that produces values of a coinductive type.
  These functions can be defined as unique fixpoints of a generating function.
  For example, [growing] is a corecursive function in stream.
  [growing g n] represents the stream [cons n (cons (g n) (cons (g^2 n) ...))]
  You can understand [growing g] as the unique fixed point of [growingF g]. *)
CoFixpoint growing {T} (g : T -> T) (n : T) : stream T :=
  cons n (growing g (g n)).

Definition growingF {T} (g : T -> T) (self : T -> stream T) (n : T) : stream T :=
  cons n (self (g n)).

Lemma growing_fix {T} (g : T -> T) :
  forall n, (growingF g) (growing g) n = (growing g) n.
Proof.
  (** Proving this lemma requires bisimulation, which represents equality in coinductive types.
    Bisimulation is not included in native Rocq.
    See [t5_Bisim.v] for more. *)
Abort.

(** Here is another example of a corecursive function - a simple mapping function for [stream T].
  This can be understood as the unique fixed point of [mapF]. *)
CoFixpoint map {T} (g : T -> T) (x : stream T) : stream T :=
  cons (g (head x)) (map g (tail x)).

Definition mapF {T} (g : T -> T) (self : stream T -> stream T) (x : stream T) :=
  cons (g (head x)) (self (tail x)).

(* ################################################################# *)
(* Syntactic Guard *)

(** Native Rocq imposes certain restrictions on defining corecursive functions.
  For instance, [growing2], though mathematically equivalent to [growing],
  is rejected by the compiler. *)
Fail CoFixpoint growing2 {T} (g : T -> T) (n : T) : stream T :=
  cons n (map g (growing2 g n)).

(** Native Rocq implements these restrictions to ensure that output terms have valid coinductive types.
  To verify if a term [x] has type [stream T], we must first check if it has the form [cons n1 x1].
  Then we need to verify that [x1] has type [stream T].
  For [growing], we can easily verify that [growing g n : stream T] if [growing g (g n) : stream T].
  Similarly for [map], [map g x : stream T] if [map g (tail x) : stream T].
  From another perspective, we can lazily compute these functions:
  - [growing g n = cons n (cons (g n) (cons (g^2 n) ...))]
  - [map g x = cons (g (head x)) (cons (g (head (tail x))) (cons (g (head (tail^2 x))) ...))] *)

(** We can attempt to define corecursive functions that are not well-defined: *)
Fail CoFixpoint strange {T} : stream T := strange.
Fail CoFixpoint strange2 {T} : stream T := tail strange2.
(** These definitions lack unique fixpoints and cannot be computed lazily:
  - [strange = strange = strange = ...]
  - [strange2 = tail strange = tail^2 strange = ...] (what would [head strange2] be?) *)

(** What about [growing2]? Mathmatically, we can compute [growing2 g] and thus it is well-defined
  as a unique fixed point of [growing2F g].
  - [growing2 g n = cons n (map g (growing2 g n)) = cons n (map g (cons n (map g (growing2 g n)))) =
    cons n (cons (g n) (map g (map g (growing2 g n)))) = ...] *)
Definition growing2F {T} (g : T -> T) (n : T) (self : stream T) : stream T :=
  cons n (map g self).

(** The challenge is that understanding well-definedness of [growing2] requires knowledge of [map]'s semantics,
  not just its type. Native Rocq's syntactic guard can only check structural properties,
  which is why [growing2] is rejected despite being mathematically sound. *)

(** Coco provides a semantic approach to defining corecursive functions,
  extending beyond Rocq's syntactic restrictions. Let's first understand
  Rocq's syntactic guardedness before exploring Coco's capabilities. *)

(** The syntactic guard accepts [growing] and [map] because the constructor [cons]
  directly wraps recursive calls. In [growing2], the recursive call is wrapped
  by [map g] before [cons], and the guard cannot verify that this preserves
  the number of constructors. Consider replacing [map g] with [tail]: *)
Fail CoFixpoint growing3 {T} (g : T -> T) (n : T) : stream T :=
  cons n (tail (growing3 g n)).

(** The key difference between [map g] and [tail] affects the well-definedness:
  [map g] preserves constructors while [tail] removes one.
  Functions that add constructors, like [cons (g n)], enable well-defined
  corecursive functions. Here is an example: *)
CoFixpoint growing4 {T} (g : T -> T) (n : T) : stream T :=
  cons n (cons (g n) (growing4 g (g (g n)))).
Definition growing4F {T} (g : T -> T) (n : T) (self : stream T) : stream T :=
  cons n (cons n self).

(** This leads to an important insight: adding at least one constructor to recursive calls
  results in well-defined corecursive functions. We can formalize this with the concept
  of 'n-productivity':
  - [cons n] is 1-productive
  - [tail] is (-1)-productive
  - [map g] is 0-productive
  - λx. cons n (cons n x) is 2-productive

  For functions f (n-productive) and g (m-productive), their composition f ∘ g
  is (n+m)-productive. 1-productive generating functions like [growingF g], [mapF g],
  [growing2F g n], and [growing4F g n] each have unique fixed point. *)

(** Coco formalizes this intuition into a comprehensive theory implemented in Rocq.
  Let's explore how to use this library. *)