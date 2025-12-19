Require Import coco.
Open Scope cocosym_scope.

Module Type RosecovecType.
  Parameter rosecovec : Type -> hnat -> Type.
  Parameter head : forall {T : Type} h, rosecovec T (1+h)%hnat -> T.
  Parameter tail : forall {T : Type} h, rosecovec T (1+h)%hnat -> List.list (rosecovec T h).
  Parameter cons : forall {T : Type} h, T * List.list (rosecovec T h) -> rosecovec T (1+h)%hnat.
  Parameter headcons_simpl : forall (T : Type) h (n : T) (l : List.list (rosecovec T h)), head h (cons h (n, l)) = n.
  Parameter tailcons_simpl : forall (T : Type) h (n : T) (l : List.list (rosecovec T h)), tail h (cons h (n, l)) = l.
  Parameter consheadtail_simpl : forall (T : Type) h (c : rosecovec T (1+h)%hnat), cons h (head h c, tail h c) = c.
End RosecovecType.

Module RosecovecImpl.
Definition rosecovecR (T : Type) : cRaw hnat := ρι
  (fun h => match h with
  | fnt 0 => ⟬ι |unit| ⟭
  | fnt (S n) => ⟬ι |T| * list (-) <(fnt n)> ⟭
  | infinity => ⟬ι |T| * list (-) <infinity> ⟭
  end).
Arguments rosecovecR : simpl never.
Definition rosecovec T h := <[ rosecovecR T h ]>.
Arguments rosecovec : simpl never.

Definition rcfold {T : Type} :
  (fun h => match h with
    | fnt 0 => unit
    | fnt (S n) => T [*] ([list] (rosecovecR T (fnt n)))
    | infinity => T [*] ([list] (rosecovecR T infinity))
    end) -ι->
  (rosecovecR T) :=
  fun h => match h with
  | fnt 0 => (rosecovecR T).(cfold) (fnt 0)
  | fnt (S n) => (rosecovecR T).(cfold) (fnt (S n))
  | infinity => (rosecovecR T).(cfold) (infinity)
  end.
Definition rcunfold {T : Type} :
  (rosecovecR T) -ι->
  (fun h => match h with
    | fnt 0 => unit
    | fnt (S n) => T [*] ([list] (rosecovecR T (fnt n)))
    | infinity => T [*] ([list] (rosecovecR T infinity))
    end) :=
  fun h => match h with
  | fnt 0 => (rosecovecR T).(cunfold) (fnt 0)
  | fnt (S n) => (rosecovecR T).(cunfold) (fnt (S n))
  | infinity => (rosecovecR T).(cunfold) (infinity)
  end.
Hint Unfold rcfold : cococonsdes.
Hint Unfold rcunfold : cococonsdes.

Lemma productive_rcfold {T : Type} (h : hnat) : productive (uniformP (produce 1)) (@rcfold T h).
Proof. coauto. Qed.
Lemma productive_rcunfold {T : Type} (h : hnat) : productive (uniformP (consume 1)) (@rcunfold T h).
Proof. coauto. Qed.
Hint Extern 0 (productive _ (rcfold _)) => (aprd @productive_rcfold) : cocoprd.
Hint Extern 0 (productive _ (rcunfold _)) => (aprd @productive_rcunfold) : cocoprd.

Definition head {T : Type} : (fun h => rosecovecR T (1+h)%hnat) -ι-> (fun _ => T) :=
  fun h => match h with
  | fnt h => cfst ⊚ (rcunfold (fnt (S h)))
  | infinity => cfst ⊚ (rcunfold infinity)
  end.
Definition tail {T : Type} : (fun h => rosecovecR T (1+h)%hnat) -ι-> (fun h => [list] (rosecovecR T h)) :=
  fun h => match h with
  | fnt h => csnd ⊚ (rcunfold (fnt (S h)))
  | infinity => csnd ⊚ (rcunfold infinity)
  end.
Definition cons {T : Type} : (fun h => T [*] [list] (rosecovecR T h)) -ι-> (fun h => rosecovecR T (1+h)%hnat) :=
  fun h => match h with
  | fnt h => rcfold (fnt (S h))
  | infinity => rcfold infinity
  end.
Definition conil {T : Type} : <[ rosecovecR T 0 ]> :=
  rcfold 0 tt.
Hint Unfold head : cococonsdes.
Hint Unfold tail : cococonsdes.
Hint Unfold cons : cococonsdes.
Hint Unfold conil : cococonsdes.

Lemma headcons_simpl {T : Type} h : forall (n : <[ T ]>) (l : <[ [list] rosecovecR T h ]>), head h (cons h ⦅n, l⦆) = n.
Proof. coauto. Qed.
Lemma tailcons_simpl {T : Type} h : forall (n : <[ T ]>) (l : <[ [list] rosecovecR T h ]>), tail h (cons h ⦅n, l⦆) = l.
Proof. coauto. Qed.
Lemma consheadtail_simpl {T : Type} h : forall (c : <[ rosecovecR T (1+h)%hnat ]>), cons h ⦅head h c, tail h c⦆ = c.
Proof. coauto. Qed.

Lemma productive_head {T : Type} (h : hnat) : productive (uniformP (consume 1)) (@head T h).
Proof. coauto. Qed.
Lemma productive_tail {T : Type} (h : hnat) : productive (uniformP (consume 1)) (@tail T h).
Proof. coauto. Qed.
Lemma productive_cons {T : Type} (h : hnat) : productive (uniformP (produce 1)) (@cons T h).
Proof. coauto. Qed.
Hint Extern 0 (productive _ (head _)) => (aprd @productive_head) : cocoprd.
Hint Extern 0 (productive _ (tail _)) => (aprd @productive_tail) : cocoprd.
Hint Extern 0 (productive _ (cons _)) => (aprd @productive_cons) : cocoprd.

End RosecovecImpl.

Module Rosecovec : RosecovecType :=
  RosecovecImpl.



Module Type RosecovecAllType := RosecovecType.

Module RosecovecAllImpl :=
  RosecovecImpl.

Module RosecovecAll : RosecovecAllType :=
  RosecovecAllImpl.

Close Scope cocosym_scope.