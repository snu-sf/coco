(* Coco tutorial 3: Second Order Productivity *)

(** Using (first order) productivity, we can define corecursive functions as the fixpoints of generating functions,
  which is constructed by function combinators.
  However, we needed to prove a function's productivity to use it in the definition of other corecursive functions.
  By using SO (second order) productivity, we can prove productivity of such corecursive functions
  automatically, even simultaneously while defining the function. *)

(* ################################################################# *)
(* Second Order Productivity *)

(** SO productivity is essentially a property where the generating function preserves
  the productivity of the input function in the output function.
  In the beginning of [StreamGrowing2Impl.map_prod]'s proof,
  the induction on n proves that [forall n, productive_at (uniformP (fun n => Some n)) n (map g)].
  Every function is p productive at 0 for all p trivially, since checking up to depth 0 means checking nothing.
  If [map g] is 0-productive at n, then [map g = mapF g (map g)] is 0-productive at (n+1).
  So by induction, we conclude [map g] is 0 productive at n for all n, meaning [map g] is 0-productive.
  
  SO productivity captures this intuition as follows:
  A generating function [F] is [so_productive p1 p2 q] if for all n, given [f] which is p1 productive_at n,
  [F f] is p2 productive at (n+1).
  [q] specifies some relation about [n] and [n+1], but understanding it deeply is not necessary here. *)

Require Import coco LibStream t2_FO.
Open Scope cocosym_scope.

(* ################################################################# *)
(* Example of Map function *)

(** Let's use same Module Type [StreamMapType] and make new Implementation Module. *)

(* Implementation Module for map using SO *)
Module StreamMapImpl2.
Import StreamImpl.

(** For SO productivity, we need new function combinators like [sfcompose], [sfindep], [sfself], etc.
  In many cases, SO combinators are more intuitive than FO combinators.
  Here [G1 --> G2 ==> G3 --> G4 := (G1 --> G2) -> (G3 --> G4)]. *)

(** [sfcompose] and [sfpair] are just SO versions of [compose] and [fpair]. 
  - [sfcompose F1 F2 = fun f => (F1 f) ⊚ (F2 f)]
  - [sfcompose F1 F2 = fun f => (F1 f) ⊗ (F2 f)]
*)
(* Print sfcompose. *)
(* Print sfpair. *)
(** [sfindep] means we ignore the [self] (in the [StreamMapType.mapF]) function,
  and [sfself] represents the [self] function.
  Inside [sfindep], you can use FO function combinators. 
  - [sfindep f = fun _ => f]
  - [sfself = fun f => f]
*)
(* Print sfindep. *)
(* Print sfself. *)

(** We can draw a diagram to see how we can define [mapF g self] using function combinators.
          ┌━━━━━━━━━━━━┐
          │ streamR T1 │
          └━━━━━━━━━━━━┘
        head│        │tail
            ↓        ↓
        ┌━━━━┐     ┌━━━━━━━━━━━━┐
        │ T1 │ [*] │ streamR T1 │
        └━━━━┘     └━━━━━━━━━━━━┘
        ↯ g│        │self
           ↓        ↓
        ┌━━━━┐     ┌━━━━━━━━━━━━┐
        │ T2 │ [*] │ streamR T2 │
        └━━━━┘     └━━━━━━━━━━━━┘
            │        │
            ↓  cons  ↓
          ┌━━━━━━━━━━━━┐
          │ streamR T2 │
          └━━━━━━━━━━━━┘ 
*)

Definition mapF {T1 T2 : Type} (g : T1 --> T2) : streamR T1 --> streamR T2 ==> streamR T1 --> streamR T2 :=
  (λ- cons) ⊚2 ((λ- ↯g ⊚ head) ⊗2 (sfself ⊚2 (λ- tail))).

(** [mapP] is the productivity we want for [map] (0 productivity).
  While its type is complex, just remember to specify CTT of domain & codomain. *)
(** 0-productivity is represented by [uniformP (fun n => Some n)], but you can also use [uniformP (produce 0)].
  Since [(produce 0)] is exactly [fun n => Some n], it is merely for convenience. *)
Definition mapP {T1 T2 : Type} : streamR T1 -P-> streamR T2 :=
  uniformP (produce 0).
(** Add unfolding hint for automation. *)
Hint Unfold mapP : cocounfold.

(** [cfixpoint_so ?F ?p _] is the fixpoint of [?F], which has [?p] as the productivity. *)
Program Definition map {T1 T2} g : streamR T1 --> streamR T2 :=
  cfixpoint_so (mapF g) mapP _.
(** Defining [cfixpoint_so] also needs a default element, typically provided by the [coauto] tactic. *)
Next Obligation. coauto. Qed.

Lemma map_so_one_productive {T1 T2 : Type} (g : T1 --> T2) : so_one_productive mapP (mapF g).
(** While [coauto] can automatically prove second order productivity,
  let's examine the internal process. *)
Proof.
  (* coauto. *)
  unfold_func.
  (** These tactics preprocess by applying [so_productive_inclusion_two]. *)
  eapply so_productive_inclusion_at;
  [eapply so_productive_inclusion' | change_trivial | change_G2H].
  (** [so_crunch] computes the generating function's canonical productivity through decomposition *)
  - so_crunch.
  (** [solve_charm] proves canonical SO productivity implies [so_one_productive] *)
  - solve_charm.
  (* [solve_charm] also proves that FO productivity implies [mapP] *)
  - solve_charm.
Qed.
Hint Resolve map_so_one_productive : cocoprd.

(** After proving [so_productive], the fixed point and productivity lemmas follow as corollaries.
  [coauto] tactic automatically proves it from the hint we gave right before. *)
Lemma map_fix {T1 T2 : Type} (g : T1 --> T2) : mapF g (map g) = map g.
Proof. coauto. Qed.
Lemma map_prod {T1 T2} (g : T1 --> T2) : productive mapP (map g).
Proof. coauto. Qed.
Global Opaque map.
(** Remember to add the productivity lemma to the hint base. *)
Hint Extern 0 (productive _ (map _)) =>
 (aprd @map_prod) : cocoprd.

End StreamMapImpl2.

Module StreamMap2 : StreamMapType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl2.

(* ################################################################# *)
(* Example of Growing2 function *)

(** Now we can define [growing2] without manually proving productivity of [map]. *)

(* Implementation Module for growing2 from [StreamMapImpl2] *)
Module StreamGrowing2Impl2.
Import StreamImpl StreamMapImpl2.
Definition growing2F {T : Type} g (n : T) : streamR T --> streamR T :=
  cons ⊚ ((Ⓒ (n : <[T]>)) ⊗ (map g)).
Program Definition growing2 {T} g n : <[ streamR T ]> :=
  cfixpoint (growing2F g n) _.
Next Obligation. coauto. Qed.

Lemma growing2_fix {T : Type} (g : T --> T) (n : T) : growing2F g n (growing2 g n) = growing2 g n.
Proof. coauto. Qed.
Global Opaque growing2.

End StreamGrowing2Impl2.

Module StreamGrowing2 : StreamGrowing2Type :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl2 <+ StreamGrowing2Impl2.

(* ################################################################# *)
(* Example of Growing1 function with SO productivity *)

(** SO productivity can be used even when the productivity of the fixpoint is not needed.
  [productive trivialP] means that seeing the domain up to full depth ensures the codomain.
  This property holds for any corecursive function, so use it when tight productivity is not needed. *)
Module StreamGrowingImpl2.
Import StreamImpl StreamMapImpl2.

(** Boilerplate code, as StreamGrowingType also has srepeat. *)
Definition srepeatF {T : Type} (n : <[ T ]>) : (streamR T) --> (streamR T) :=
  cons ⊚ ((Ⓒ n) ⊗ cid).
Program Definition srepeat {T : Type} (n : T) : <[ streamR T ]> :=
  cfixpoint (srepeatF n) _.
Next Obligation. coauto. Qed.
Lemma srepeat_fix {T : Type} (n : <[ T ]>) : srepeatF n (srepeat n) = srepeat n.
Proof. coauto. Qed.
Global Opaque srepeat.

(** We can draw a diagram to see how we can define [growing2F g self] using function combinators.
            ┌━━━━━━━━━━━┐
            │     T     │
            └━━━━━━━━━━━┘
             │         │↯g
             │         ↓
             │       ┌━━━━━━━━━━━┐
          cid│  [*]  │ streamR T │
             │       └━━━━━━━━━━━┘
             │         │self
             ↓         ↓
           ┌━━━┐     ┌━━━━━━━━━━━┐
           │ T │ [*] │ streamR T │
           └━━━┘     └━━━━━━━━━━━┘
             │         │
             ↓  cons   ↓
            ┌━━━━━━━━━━━┐
            │ streamR T │
            └━━━━━━━━━━━┘ 
*)

(** Specifying type of [T] is crucial here.
  Implicit type might be inferred as [CTT] instead of [Type] due to coercion. *)
Definition growingF {T : Type} (g : T --> T) : T --> streamR T ==> T --> (streamR T) :=
  (λ- cons) ⊚2 ((λ- cid) ⊗2 (sfself ⊚2 (λ- ↯g))).

Definition growingP {T : Type} : T -P-> streamR T :=
  trivialP.
Hint Unfold growingP : cocounfold.

Program Definition growing {T : Type} g : T --> streamR T :=
  cfixpoint_so (growingF g) growingP _.
Next Obligation. coauto. Qed.

Lemma growing_so_one_productive {T : Type} (g : T --> T) : so_one_productive growingP (growingF g).
Proof. coauto. Qed.
Hint Resolve growing_so_one_productive : cocoprd.

Lemma growing_fix {T : Type} (g : T --> T) : growingF g (growing g) = growing g.
Proof. coauto. Qed.
Global Opaque growing.

End StreamGrowingImpl2.

Module StreamGrowing' : StreamGrowingType :=
  StreamImpl <+ StreamMapImpl2 <+ StreamGrowingImpl2.

(* ################################################################# *)
(* List of CTTs and function combinators *)

(** Here is a comprehensive list of CTTs and function combinators we've used,
  with brief explanations. For detailed definitions, use the [Print] command.
  If these are not sufficient for your needs, you can extend them as shown in [t7_Extend1.v] and [t8_Extend2.v]. *)

(** CTTs :
  - [IdentCTT(U)] (coerced from SPEU, or SPE with index): represents a coinductive type
  - [SelfCTT(U)]: represents domain of fold (and codomain of unfold) derived by CTT
  - [ConstCTT] (coerced from constant type): represents a constant type
  - [ProdCTT] (notation [[*]]): represents product of two CTTs
  - [SumCTT] (notation [[+]]): represents sum of two CTTs
  - [ListCTT] (notation [[list]]): represents list of a CTT 
  - [ExpnCTT] (notation [[->]]): represents arrow type from a constant type to a CTT (ignores left side value in productivity)
  - [NonDgnFunCTT] (notation [[|->>]]): represents dependent arrow type from a constant type to CTTs
    we also use notation [[|->]] : [T [|->] C = T [|->>] (fun _ => C)]
  - [NonDgnPairCTT] (notation [[|-*]]): represents dependent arrow type from a constant type to CTTs *)

(** Basic blocks and (first-order) function combinators :
  - [cunfold(U)], [cfold(U)]: unfold and fold functions derived from the (set of) coinductive type(s)
  - [cid] (notation [▲]): identity function 
  - [cif], [cnif]: conditional function, respectively degenerate/nondegenerate
  - [ccompose] (notation [⊚])
  - [fpair] (notation [⊗]), [fproduct] (notation [⊠]): for ProdCTT operations
  - [cpair] (notation [⦅x, y⦆]), [cfst], [csnd]: for ProdCTT operations
  - [fcopair] (notation [⊕]), [fcoproduct] (notation [⊞]): for SumCTT operations
  - [cinl], [cinr], [ccopair]: for SumCTT operations
  - [fmap], [flmap], [femap]: mapping functions for CTTs (general, ListCTT, ExpnCTT respectively)
  - [cecurry], [cgecury], [ceapp], [cgeapp], [ceswap] (with notation [⤩]), [ceproj]: for ExpnCTT operations
  - [cnswap] (with notation [|⤩]), [cnproj]: for NonDgnFunCTT operations
  - [ccommutator], [cassociator], [cantiassociator], [cldistributor], [clantidistributor]: 
      for modifying argument order or precedence
  - [ccurry], [cuncurry]: for curry/uncurry operations
  - [cconst]: for constant functions
  - [cany], [cflat] (notation [↯]): casting, ignoring its productivity (consider with trivial productivity)
  *)

(** Second-order function combinators :
  - [sfself]: indicates self - position of fixed point
  - [sfindep] (notation [λ-]): represents function without self reference
  - [sfcompose] (notation [⊚2]): second-order version of compose
  - [sfpair] (notation [⊗2]): second-order version of fpair
  - [sfproduct] (notation [⊠2]): second-order version of fproduct
  - [sfcopair] (notation [⊕2]): second-order version of fcopair
  - [sfcoproduct] (notation [⊞2]): second-order version of fcoproduct
  - [sfmap]: second-order version of fmap
  - [sflmap]: second-order version of flmap
  - [sfemap]: second-order version of femap *)

(* ################################################################# *)
(* Exercises for defining corecursive functions *)

(** Exercise 3-1~3:
  Define corecursive functions [half], [double] and [srepeat2] that satisfy
  the specifications given in the Module Type.
  Replace the definition of the generating functions and prove the admitted lemmas. *)

Module Type StreamHalfDoubleType <: StreamGrowing2Type.
  Include StreamGrowing2Type.

  (** Exercise 3-1:
    [half] is a corecursive function which leaves even indexed element from the (zero-based indexed) input stream. *)
  Definition halfF {T} (self : stream T -> stream T) (x: stream T) : stream T :=
    cons (head x, self (tail (tail x))).
  Parameter half : forall {T : Type}, stream T -> stream T.
  Parameter half_fix : forall {T : Type}, @halfF T half = half.

  (** Exercise 3-2:
    [double] is a corecursive function which repeats every element twice from the input stream. *)
  Definition doubleF {T} (self : stream T -> stream T) (x: stream T) : stream T :=
    cons (head x, cons (head x, self (tail x))).
  Parameter double : forall {T : Type}, stream T -> stream T.
  Parameter double_fix : forall {T : Type}, @doubleF T double = double.

  (** Exercise 3-2:
    [srepeat2] is a corecursive function which returns a stream repeating input element. *)
  Definition srepeat2F {T} (n : T) (self : stream T) : stream T :=
    cons (n, cons (n, double (half self))).
  Parameter srepeat2 : forall {T}, T -> stream T.
  Parameter srepeat2_fix : forall {T} (n : T), srepeat2F n (srepeat2 n) = srepeat2 n.
End StreamHalfDoubleType.

Module StreamHalfDoubleImpl.
Import StreamImpl.

(* half *)
Definition halfF {T} : streamR T --> streamR T ==> streamR T --> streamR T :=
  (* REPLACE THE DEFINITION USING FUNCTION COMBINATORS *)
  fun self x => cons (head x, self (tail (tail x))).

Definition halfP {T} : streamR T -P-> streamR T :=
  uniformP (fun n => Some (2*n)).
Hint Unfold halfP : cocounfold.

Program Definition half {T} : streamR T --> streamR T :=
  cfixpoint_so halfF halfP _.
Next Obligation. (* FILL IN HERE *) Admitted.

Lemma half_so_one_productive {T} : so_one_productive halfP (@halfF T).
Proof. (* FILL IN HERE *) Admitted.
Hint Resolve half_so_one_productive : cocoprd.

Lemma half_fix {T} : @halfF T half = half.
Proof. (* FILL IN HERE *) Admitted.

Lemma half_prod {T} : productive halfP (@half T).
Proof. (* FILL IN HERE *) Admitted.

Global Opaque half.
Hint Extern 0 (productive _ half) => (aprd @half_prod) : cocoprd.

(* double *)
Definition doubleF {T} : streamR T --> streamR T ==> streamR T --> streamR T :=
  (* REPLACE THE DEFINITION USING FUNCTION COMBINATORS *)
  fun self x => cons (head x, cons (head x, self (tail x))).

(** Notation [//] is for [div'], defined as simpl division in natural number.
  Coco uses tactic [dnia] which extends [nia] with some handling of [div']. *)
(* Locate "//". *)
(* Print div'. *)
Definition doubleP {T} : streamR T -P-> streamR T :=
  uniformP (fun n => Some ((n+1)//2)).
Hint Unfold doubleP : cocounfold.

Program Definition double {T} : streamR T --> streamR T :=
  cfixpoint_so doubleF doubleP _.
Next Obligation. (* FILL IN HERE *) Admitted.

Lemma double_so_one_productive {T} : so_one_productive doubleP (@doubleF T).
Proof. (* FILL IN HERE *) Admitted.
Hint Resolve double_so_one_productive : cocoprd.

Lemma double_fix {T} : @doubleF T double = double.
Proof. (* FILL IN HERE *) Admitted.

Lemma double_prod {T} : productive doubleP (@double T).
Proof. (* FILL IN HERE *) Admitted.

Global Opaque double.
Hint Extern 0 (productive _ double) => (aprd @double_prod) : cocoprd.

(* srepeat2 *)
Definition srepeat2F {T : Type} (n : <[ T ]>) : streamR T --> streamR T :=
  (* REPLACE THE DEFINITION USING FUNCTION COMBINATORS *)
  fun self => cons (n, cons (n, double (half self))).

Program Definition srepeat2 {T : Type} (n : <[ T ]>) : <[ streamR T ]> :=
  cfixpoint (srepeat2F n) _.
Next Obligation. (* FILL IN HERE *) Admitted.

Lemma srepeat2_fix {T : Type} (n : <[ T ]>) : srepeat2F n (srepeat2 n) = srepeat2 n.
Proof. (* FILL IN HERE *) Admitted.

Global Opaque srepeat2.

End StreamHalfDoubleImpl.

Module StreamHalfDouble : StreamHalfDoubleType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl2 <+ StreamGrowing2Impl2 <+ StreamHalfDoubleImpl.

(** Exercise 3-4:
  Define corecursive functions [zip] that satisfy the specifications given in the Module Type.
  Replace the definition of the generating function and prove the admitted lemmas.
  [zip] is a corecursive function which zips two input streams into a stream with [g : T * T -> T]. *)
Module Type StreamZipType <: StreamHalfDoubleType.
  Include StreamHalfDoubleType.
  Definition zipF {T} (g: T * T -> T)
    (self : stream T * stream T -> stream T) (sp : stream T * stream T) :=
    cons (g (head (fst sp), head (snd sp)), self (tail (fst sp), tail (snd sp))).
  Parameter zip : forall {T : Type} (g: T * T -> T), stream T * stream T -> stream T.
  Parameter zip_fix : forall {T : Type} (g: T * T -> T), zipF g (zip g) = zip g.
End StreamZipType.

(* Implementation Module for zip *)
Module StreamZipImpl.
Import StreamImpl.

Definition zipF {T : Type} (g: T [*] T --> T) :
    streamR T [*] streamR T --> streamR T ==> streamR T [*] streamR T --> streamR T :=
  (* REPLACE THE DEFINITION USING FUNCTION COMBINATORS *)
  fun self sp => cons (g (head (fst sp), head (snd sp)), self (tail (fst sp), tail (snd sp))).

Definition zipP {T} : streamR T [*] streamR T -P-> streamR T  :=
  uniformP (produce 0).
Hint Unfold zipP : cocounfold.

Program Definition zip {T} g : streamR T [*] streamR T --> streamR T :=
  cfixpoint_so (zipF g) zipP _.
Next Obligation. (* FILL IN HERE *) Admitted.

Lemma zip_so_one_productive {T : Type} (g: T [*] T --> T) : so_one_productive zipP (zipF g).
Proof. (* FILL IN HERE *) Admitted.
Hint Resolve zip_so_one_productive : cocoprd.

Lemma zip_fix {T : Type} (g: T [*] T --> T) : zipF g (zip g) = zip g.
Proof. (* FILL IN HERE *) Admitted.

Lemma zip_prod {T : Type} (g: T [*] T --> T) : productive zipP (zip g).
Proof. (* FILL IN HERE *) Admitted.

Global Opaque zip.
Hint Extern 0 (productive _ (zip _)) => (aprd @zip_prod) : cocoprd.

End StreamZipImpl.

Module StreamZip : StreamZipType :=
  StreamImpl <+ StreamGrowingImpl <+ StreamMapImpl2 <+ StreamGrowing2Impl2 <+ StreamHalfDoubleImpl <+ StreamZipImpl.
Close Scope cocosym_scope.


Require Import LibBintree.
Open Scope cocosym_scope.
(** We can also define corecursive functions for [bintree], 
  a coinductive type of binary trees of infinite depth (and all of its children have infinte depth). 
  It is defined in the [Bintree] Module (or [BintreeImpl] Module) from [LibBintree.v]. *)

(** Exercise 3-5:
  Define corecursive functions [bmap] that satisfy the specifications given in the Module Type.
  Replace the definition of the generating function and prove the admitted lemmas.
  [bmap] is the mapping function of [bintree]. *)

Module Type BintreeMapType <: BintreeType.
  Include BintreeType.
  Definition bmapF {T : Type} (g : T -> T)
    (self : bintree T -> bintree T) (x : bintree T) : bintree T :=
    bcons (g (bhead x), self (bleft x), self (bright x)).
  Parameter bmap : forall {T : Type}, (T -> T) -> bintree T -> bintree T.
  Parameter bmap_fix : forall {T : Type} (g : T -> T), bmapF g (bmap g) = bmap g.
End BintreeMapType.

Module BintreeMapImpl.
Import BintreeImpl.

Definition bmapF {T : Type} (g : T --> T) : bintreeR T --> bintreeR T ==> bintreeR T --> bintreeR T :=
  (* REPLACE THE DEFINITION USING FUNCTION COMBINATORS *)
  fun self x => bcons (g (bhead x), self (bleft x), self (bright x)).

Definition bmapP {T} : bintreeR T -P-> bintreeR T :=
  uniformP (produce 0).
Hint Unfold bmapP : cocounfold.

Program Definition bmap {T : Type} (g : T --> T) : bintreeR T --> bintreeR T := 
  cfixpoint_so (bmapF g) (bmapP) _.
Next Obligation. (* FILL IN HERE *) Admitted.

Lemma bmap_so_one_productive {T : Type} (g : T --> T) : so_one_productive (bmapP) (bmapF g).
Proof. (* FILL IN HERE *) Admitted.
Hint Resolve bmap_so_one_productive : cocoprd.

Lemma bmap_fix {T : Type} (g : T --> T) : bmapF g (bmap g) = bmap g.
Proof. (* FILL IN HERE *) Admitted.

Lemma bmap_prod {T : Type} (g : T --> T) : productive (bmapP) (bmap g).
Proof. (* FILL IN HERE *) Admitted.

  Global Opaque bmap.
Hint Extern 0 (productive _ (bmap _)) => (aprd @bmap_prod) : cocoprd.

End BintreeMapImpl.

Module BintreeMap : BintreeMapType :=
  BintreeImpl <+ BintreeMapImpl.

(** Exercise 3-6:
  Define corecursive functions [stern_brocot] that satisfy the specifications given in the Module Type.
  Replace the definition of the generating function and prove the admitted lemmas.
  [stern_brocot] is the Stern-Brocot tree, an infinite binary tree with fraction nodes presented in 
  Ralf Hinze. 2009. The bird tree. Journal of Functional Programming 19, 5 (2009), 491–508.*)

Definition frac := (nat * nat)%type.
Definition frnxt (mn : frac) : frac :=
  match mn with
  | (m, n) => (m+n, n)
  end.
Definition frswap (mn : frac) : frac :=
  match mn with
  | (m, n) => (n, m)
  end.

Module Type BintreeSbtType <: BintreeMapType.
  Include BintreeMapType.
  Definition sbtsuc : bintree frac -> bintree frac := bmap frnxt.
  Definition sbtinv : bintree frac -> bintree frac := bmap frswap.
  Definition stern_brocotF
    (self : bintree frac) : bintree frac :=
    bcons ((1, 1), sbtinv (sbtsuc (sbtinv self)), sbtsuc self).
  Parameter stern_brocot : bintree frac.
  Parameter stern_brocot_fix : stern_brocotF stern_brocot = stern_brocot.
End BintreeSbtType.

Module BintreeSbtImpl.
Import BintreeImpl BintreeMapImpl.

Definition sbtsuc : bintreeR frac --> bintreeR frac := bmap frnxt.
Hint Unfold sbtsuc : cocounfold.
Definition sbtinv : bintreeR frac --> bintreeR frac := bmap frswap.
Hint Unfold sbtinv : cocounfold.

Definition stern_brocotF : bintreeR frac --> bintreeR frac :=
  (* REPLACE THE DEFINITION USING FUNCTION COMBINATORS *)
  fun self => bcons ((1, 1), sbtinv (sbtsuc (sbtinv self)), sbtsuc self).

Program Definition stern_brocot : <[ bintreeR frac ]> :=
  cfixpoint (stern_brocotF) _.
Next Obligation. (* FILL IN HERE *) Admitted.

Lemma stern_brocot_fix : stern_brocotF (stern_brocot) = stern_brocot.
Proof. (* FILL IN HERE *) Admitted.
Global Opaque stern_brocot.

End BintreeSbtImpl.

Module BintreeSbt : BintreeSbtType :=
  BintreeImpl <+ BintreeMapImpl <+ BintreeSbtImpl.

Close Scope cocosym_scope.
