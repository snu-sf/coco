From Coq Require Import Bool.
Require Import sflib.
(* Axioms *)
Require Import FunctionalExtensionality.

Definition option_rel {X Y} (R: X -> Y -> Prop) : option X -> option Y -> Prop :=
  fun ox oy =>
    match ox, oy with
    | None, None => True
    | Some x, Some y => R x y
    | _, _ => False
    end.

Definition option_to_bool {A} (oa: option A) : bool :=
  match oa with
  | Some _ => true
  | _ => false
  end.

Lemma option_to_bool_map {A B} (f:A->B) b:
  option_to_bool (option_map f b) = option_to_bool b.
Proof.
  destruct b; ss.
Qed.

Lemma option_to_bool_map_fun:
  (fun A B (f:A->B) b => option_to_bool (option_map f b)) =
  (fun A B (f:A->B) b => option_to_bool b).
Proof.
  extensionality A; extensionality B; extensionality f; extensionality b.
  rewrite option_to_bool_map; eauto.
Qed.

Program Definition option_unwrap {A} (oa: option A) (Ptrue: option_to_bool oa = true) : A :=
  match oa as o return (o <> None) -> A with
  | Some a => (fun _ => a)
  | None => (fun Contra => False_rect A (Contra eq_refl))
  end _.
Next Obligation. destruct oa; ss. Qed.