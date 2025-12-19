Require Import coco.
Open Scope cocosym_scope.

Module Type DualstreamType.
  Parameter dualstream : Type -> bool -> Type.
End DualstreamType.

Module DualstreamImpl.
Definition dualstreamR (T : Type) : cRaw bool := ρι
  (fun b => match b with
  | true => ⟬ι |T| * (-) <false> ⟭
  | false => ⟬ι |T| * (-) <true> ⟭
  end).
Arguments dualstreamR : simpl never.
Definition dualstream T b := <[ dualstreamR T b ]>.
Arguments dualstream : simpl never.

End DualstreamImpl.

Module Dualstream : DualstreamType :=
  DualstreamImpl.



Module Type DualstreamAllType := DualstreamType.

Module DualstreamAllImpl :=
  DualstreamImpl.

Module DualstreamAll : DualstreamAllType :=
  DualstreamAllImpl.

Close Scope cocosym_scope.