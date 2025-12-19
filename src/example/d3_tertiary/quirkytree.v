Require Import coco.
Open Scope cocosym_scope.

Module Type QuirkytreeType.
  Parameter quirkytree : Type -> bool -> Type.
  (* head1, tail1 *)
  (* head2, left2, right2 *)
  (* simpl lemma *)
End QuirkytreeType.

Module QuirkytreeImpl.
Definition quirkytreeR (T : Type) : cRaw bool := ρι
  (fun b => match b with
  | true => ⟬ι |T| * (-) <true> ⟭
  | false => ⟬ι |T| * (-) <true> * (-) <false> ⟭
  end).
Arguments quirkytreeR : simpl never.
Definition quirkytree T b := <[ quirkytreeR T b ]>.
Arguments quirkytree : simpl never.

End QuirkytreeImpl.

Module Quirkytree : QuirkytreeType :=
  QuirkytreeImpl.



Module Type QuirkytreeAllType := QuirkytreeType.

Module QuirkytreeAllImpl :=
  QuirkytreeImpl.

Module QuirkytreeAll : QuirkytreeAllType :=
  QuirkytreeAllImpl.

Close Scope cocosym_scope.