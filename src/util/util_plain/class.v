From Coq Require Import RelationClasses Relation_Definitions.
Require Import sflib.
(* Axioms *)

Class Pointed {A : Type} (R : relation A) := {
  Pointed_PreOrder :: PreOrder R;
  bot : A;
  bot_inf : forall a: A, R bot a;
}.

(* Coercion Pointed2PreOrder {C: Type} {R: relation C} (C : Pointed R) := C.(Pointed_PreOrder). *)

Class Poset {A : Type} (R : relation A) := {
  Poset_PreOrder :: PreOrder R;
  antisym : forall a b : A, R a b -> R b a -> a = b;
}.
Coercion Poset2PreOrder {C: Type} {R: relation C} (P : Poset R) := P.(Poset_PreOrder).

Class Toset {A : Type} (R : relation A) := {
  Toset_Poset :: Poset R;
  str_connected : forall a b : A, R a b \/ R b a;
}.
Coercion Toset2Poset {C: Type} {R: relation C} (T : Toset R) := T.(Toset_Poset).
Coercion Toset2PreOrder {C: Type} {R: relation C} (T : Toset R) := T.(Toset_Poset).(Poset_PreOrder).