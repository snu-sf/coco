(* This file explains three bugs present in Ltac1,
  especially in tactic notation with tactic arguments. *)

(* All tested in Coq 8.20.0, compiled with OCaml 4.14.2 *)



(* The first bug is that argument tactics are eagerly evaluated (executed) at the beginning of the execution of the main tactic. *)
(* This problem can be solved by adding `do 1` or `idtac` to the argument tactics. *)

Tactic Notation "test1" tactic(tac1) :=
  set (v0 := 0); (try (tac1)); set (v1 := 1).
Ltac clear_nat := match goal with v: nat |-_ => clear v end.
(* In the following line, we expect the tactic to succeed and leave only `v1`, but it fails. *)
Goal False. Fail (test1 (clear_nat)). Abort.
(* If we start with a natural number in the hypothesis, that number is cleared instead of `v0`. *)
Goal False. set (v:= 42). test1 (clear_nat). Abort.

(* By adding `do 1`, the tactic behaves as we expect. *)
Goal False. test1 (do 1 clear_nat). Abort.
(* Adding `idtac` gives same effects. *)
Goal False. test1 (idtac; clear_nat). Abort.
Goal False. test1 (clear_nat; idtac). Abort.

(* This happens even if we do not use argument tactic. *)
Tactic Notation "test_id" tactic(tac1) := set (v0 := 0).
Goal False. Fail (test_id (clear_nat)). Abort.
Goal False. set (v:= 42). test_id (clear_nat). Abort.
Goal False. test_id (do 1 clear_nat). Abort.
Goal False. test_id (idtac; clear_nat). Abort.
Goal False. test_id (clear_nat; idtac). Abort.

(* https://github.com/coq/coq/issues/19992 *)

(* This bug and the solution is well-known to coq users.
  See https://coq.inria.fr/doc/V8.20.0/refman/proof-engine/ltac2.html#ltac2-from-ltac1.
  (Note that when no variables are bound, the inner tactic expression is evaluated eagerly.) *)



(* The second bug is that parameter tactic names do not shadow tactic notations which are already defined. *)
Tactic Notation "old_tac" := set (v_old := 18).
Tactic Notation "new_tac" := set (v_new := 19).
Tactic Notation "test2" tactic(old_tac) := old_tac.
(* Here test2 use old_tac, not new_tac. *)
Goal False. test2 (new_tac). Abort.

(* This does not happen if old tactic is defined with `Ltac` keyword, not `Tactic Notation`. *)
Ltac old_tac2 := set (v_old := 18).
Tactic Notation "test3" tactic(old_tac2) := old_tac2.
Goal False. test3 (new_tac). Abort.

(* To avoid this problem, do not use an already-defined name as a parameter tactic name.
  A good convention is to prepend the name with an underscore (`_`). *)
Tactic Notation "test4" tactic(_old_tac) := _old_tac.
Goal False. test4 (new_tac). Abort.



(* The third bug is that after tactic with argument tactics, new tactics connected with `;` is executed after the last argument tactic, not after the main tactic. *)

Tactic Notation "test5" tactic(tac1) tactic(tac2) :=
  set (v0 := 0);
  tac1;
  repeat (multimatch goal with | v: bool |-_ => fail |v: nat |-_ => clear v end);
  tac2;
  repeat (match goal with v: bool |-_ => clear v end).

Goal False. test5 (do 1 set (v1 := 18)) (do 1 set (v2 := 19)). set (b1:= true); set (b2:= false). Abort.
(* Below, `b1` and `b2` are cleared, since setting them is executed right after setting `v0`. *)
Goal False. test5 (do 1 set (v1 := 18)) (do 1 set (v2 := 19)); set (b1:= true); set (b2:= false). Abort.

(* To avoid this problem, just wrap the main tactic with parentheses. *)
Goal False. (test5 (do 1 set (v1 := 18)) (do 1 set (v2 := 19))); set (b1:= true); set (b2:= false). Abort.
