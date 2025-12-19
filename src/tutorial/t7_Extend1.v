(* Coco tutorial 7: Extending Coco with New Function Combinators *)

(** Function combinators are crucial for automation in Coco.
  Coco provides automation for generating functions composed entirely of function combinators.
  However, it is impractical to provide every possible function combinator in advance.
  Coco offers a way to extend the list of function combinators. *)

(* ################################################################# *)
(* Example of Adding New Function Combinator Rdistributor *)

(** [crdistributor : ((C1 [+] C2) [*] C3) --> (C1 [*] C3 [+] C2 [*] C3)] can be built from [cldistributor] and [ccommutator].
  We will add [crdistributor] to the function combinator list to avoid explicitly using [ccommutator] many times. *)

Require Import coco LibStream.
Open Scope cocosym_scope.

(** Step 1: Define function combinator [crdistributor] and add unfolding hint *)
Definition crdistributor {C1 C2 C3 : CTT} : ((C1 [+] C2) [*] C3) --> (C1 [*] C3 [+] C2 [*] C3) :=
  (ccommutator ⊞ ccommutator) ⊚ cldistributor ⊚ ccommutator.
Hint Unfold crdistributor : cocosynconv.

(** Step 2: Define its proper productivity and add unfolding hint *)
Definition productivity_crdistributor {C1 C2 C3 : CTT} :
    Rel2 (level ((C1 [+] C2) [*] C3)) (level (C1 [*] C3 [+] C2 [*] C3)) :=
  productivity_ccommutator <.> (productivity_cldistributor <.> (productivity_ccommutator <+> productivity_ccommutator)).
Hint Unfold productivity_crdistributor : cocounfold_lib.

(** Step 3: Prove the productivity *)
Lemma productive_crdistributor (C1 C2 C3 : CTT) :
  productive productivity_crdistributor (@crdistributor C1 C2 C3).
Proof.
  (** [coauto] will not work here. *)
  unfold crdistributor, productivity_crdistributor.
  (** [fo_frunch] works since we gave the exact productivity it computes from the structure. *)
  fo_crunch.
Qed.

 (** Step 4: Extend the tactic
  Extend [fo_crunch_step] (or [so_crunch_step]/[sopi_crunch_step] depending on the function combinator type).
  Also Extend [unfold_func_instance]. *)
Tactic Notation "fo_crunch_step" :=
  lazymatch goal with
  | |- productive _ crdistributor =>
    eapply productive_crdistributor
  | _ => fo_crunch_step
  end.

Tactic Notation "unfold_func_instance" constr(h) :=
  match h with
  | @crdistributor => idtac
  | _ => unfold_func_instance h
  end.

(** You do not need to understand the details below. Just copy and paste them. *)
(** You can also find these lines to copy-and-paste in [doc/tactic_copy.v]. *)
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

(** You can check the tactics were extended properly with these examples. *)
Goal forall C1 C2 C3, @crdistributor C1 C2 C3 = (ccommutator ⊞ ccommutator) ⊚ cldistributor ⊚ ccommutator.
  i. progress counwind. reflexivity. Qed.
Goal forall C1 C2 C3 x y, @productivity_crdistributor C1 C2 C3 x y.
  i. unfold_all. Abort.
Goal forall C1 C2 C3,
  productive trivialP (@crdistributor C1 C2 C3).
  i. coauto. Qed.


(* ################################################################# *)
(* Exercises for Adding New Function Combinator *)

(** Exercise 7-1:
  Define [crantidistributor : (C1 [*] C3 [+] C2 [*] C3) --> ((C1 [+] C2) [*] C3)]
  which can be constructed from [clantidistributor] and [ccommutator].
  Add it to the function combinator list just as we did with [crdistributor].
  Note: This is the only exercise without an explicit solution. *)

(** Hint: When defining [crantidistributor] and [productivity_crantidistributor],
  be careful with parentheses if you want to use [fo_crunch] fully. *)
