From Coq Require Import List FinFun.
Require Import sflib.
(* Axioms *)

Class Fint (T : Type) :=
  {
    finiteness : Finite T;
  }.

#[export] Program Instance Fint_Emptyset : Fint Empty_set :=
  {
  }.
Next Obligation.
  exists nil. ss.
Defined.

#[export] Program Instance Fint_unit : Fint unit :=
  {
  }.
Next Obligation.
  exists (tt :: nil). ii. destruct a; ss; eauto.
Defined.

#[export] Program Instance Fint_bool : Fint bool :=
  {
  }.
Next Obligation.
  exists (true :: false :: nil). ii. destruct a; ss; eauto.
Defined.

#[export] Program Instance Fint_fin (n : nat) : Fint (Fin.t n) :=
  {
  }.
Next Obligation.
  apply Fin_Finite.
Defined.

#[export] Program Instance Fint_prod
  (T1 T2 : Type)
  `{FIN1 : Fint T1}
  `{FIN2 : Fint T2} : Fint (T1 * T2) :=
  {
  }.
Next Obligation.
  destruct FIN1, FIN2. unfold Finite in *. des.
  exists (list_prod l0 l). ii.
  destruct a as [a1 a2]; apply in_prod; ss.
Defined.

#[export] Program Instance Fint_sum
  (T1 T2 : Type)
  `{FIN1 : Fint T1}
  `{FIN2 : Fint T2} : Fint (T1 + T2) :=
  {
  }.
Next Obligation.
  destruct FIN1, FIN2. unfold Finite in *. des.
  exists (map inl l0 ++ map inr l). ii.
  apply in_or_app.
  destruct a as [a1 | a2]; [left | right]; apply in_map; ss.
Defined.