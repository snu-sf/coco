Create HintDb cocoprd. (* productivity of functions *)
Create HintDb cocounfold. (* unfold relations *)
Create HintDb cocounfold_lib. (* unfold relations *)
Create HintDb cocorewrite. (* bijection rewrite *)
Create HintDb cocosynconv. (* STT conversion *)
Create HintDb cococonsdes. (* constructor and destructor *)

Declare Scope coco_scope.
Delimit Scope coco_scope with coco.

Declare Scope cocosym_scope.
Delimit Scope cocosym_scope with cocosym.

Declare Scope cocole_scope.
Delimit Scope cocole_scope with cocole.