Require Import l0all ctt.
From Coq Require Import Lia Arith.
Require Import sflib.
(* Axioms *)

Definition coin_prime_mover (C : SPE)
  (f : forall i, C.(speF) (fun _ => unit) i) (i : C.(speI)) : <[ C | i ]> :=
  coalg_morphism C (fun _ => unit) (fun j _ => f j) i tt.

Definition coin_prime_mover' (C : SPE)
  (Pr : C.(speI) -> Prop)
  (f : forall i (Pr_i : Pr i), C.(speF) (fun j => Pr j) i) (i : C.(speI)) (Pr_i : Pr i) : <[ C | i ]> :=
  coalg_morphism C Pr f i Pr_i.

(* Definition prime_mover (C : CTT)
  (s : C.(aSPF).(shape))
  (f : forall (a : C.(sttA)) (d : degree s a), forall i, (projT1 (C.(sttC) a)).(speF) (fun _ => unit) i)
  : <[ C ]> :=
  C.(aSPF).(ISO).(NTinv) (existT _ s (fun a d => coin_prime_mover (projT1 (C.(sttC) a)) (f a d) (projT2 (C.(sttC) a)))). *)

Definition prime_mover' (C : SPE)
  (i : C.(speI))
  (f : forall i, C.(speF) (fun _ => unit) i) : <[ [/ C | i /] ]> :=
  coin_prime_mover C f i.