Require Import coco.
Open Scope cocosym_scope.

(* Base Module Type for Lang *)
Module Type LangType.
  Parameter lang : Type -> Type.
  Parameter lunfold : forall {T : Type}, lang T -> bool * (T -> lang T).
  Parameter lfold : forall {T : Type}, bool * (T -> lang T) -> lang T.
  Parameter head : forall {T : Type}, lang T -> bool.
  Parameter tail : forall {T : Type}, lang T -> T -> lang T.
  Parameter cons : forall {T : Type}, bool * (T -> lang T) -> lang T.
  Parameter headcons_simpl : forall (T : Type) (n : bool) (s : T -> lang T), head (cons (n, s)) = n.
  Parameter tailcons_simpl : forall (T : Type) (n : bool) (s : T -> lang T), tail (cons (n, s)) = s.
  Parameter consheadtail_simpl : forall (T : Type) (s : lang T), cons (head s, tail s) = s.
  Parameter lang_bisim_then_eq : forall {T : Type}
    (Q : lang T -> lang T -> Prop)
    (Q_cond : forall (s1 s2 : lang T) (Q_rel : Q s1 s2),
      head s1 = head s2 /\ forall t, Q (tail s1 t) (tail s2 t))
    (s1 s2 : lang T)
    (Q_rel : Q s1 s2),
    s1 = s2.
  Tactic Notation "cosimpl_lang" :=
    repeat match goal with
    | |- context[@head ?T (@cons _ ?s)] =>
      rewrite (headcons_simpl T)
    | |- context[@tail ?T (@cons _ ?s)] =>
      rewrite (tailcons_simpl T)
    | |- context[@cons ?T (@head _ ?s, @tail _ ?s)] =>
      rewrite (consheadtail_simpl T)
    end.
  Tactic Notation "cosimpl_lang" "in" ident(H) :=
    repeat match type of H with
    | context[@head ?T (@cons _ ?s)] =>
      rewrite (headcons_simpl T) in H
    | context[@tail ?T (@cons _ ?s)] =>
      rewrite (tailcons_simpl T) in H
    | context[@cons ?T (@head _ ?s, @tail _ ?s)] =>
      rewrite (consheadtail_simpl T) in H
    end.
End LangType.

Module LangImpl.

Definition langR (T : Type) : cRawU := ρ ⟬ bool * [T -> (-)] ⟭.
Arguments langR : simpl never.
Definition lang T : Type := <[ langR T ]>.
Arguments lang : simpl never.

Definition lunfold {T : Type} : langR T --> bool [*] (T [->] langR T) :=
  (langR T).(cunfoldU).
Definition lfold {T : Type} : bool [*] (T [->] langR T) --> langR T :=
  (langR T).(cfoldU).
Hint Unfold lunfold : cococonsdes.
Hint Unfold lfold : cococonsdes.

Lemma productive_lunfold {T : Type} : productive (uniformP (consume 1)) (@lunfold T).
Proof. coauto. Qed.
Lemma productive_lfold {T : Type} : productive (uniformP (produce 1)) (@lfold T).
Proof. coauto. Qed.
Hint Extern 0 (productive _ lunfold) => (aprd @productive_lunfold) : cocoprd.
Hint Extern 0 (productive _ lfold) => (aprd @productive_lfold) : cocoprd.

Lemma lang_bisim_then_eq_base {T : Type}
  (Q : <[ langR T ]> -> <[ langR T ]> -> Prop)
  (Q_cond : forall (s1 s2 : <[ langR T ]>) (Q_rel : Q s1 s2),
    match (lunfold s1), (lunfold s2) with
    | (h1, t1), (h2, t2) =>
      h1 = h2 /\ forall t, Q (t1 t) (t2 t)
    end) :
  forall (s1 s2 : <[ langR T ]>)
  (Q_rel : Q s1 s2),
  s1 = s2.
Proof. coauto. Qed.

Definition head {T : Type} : langR T --> bool :=
  cfst ⊚ lunfold.
Definition tail {T : Type} : langR T --> (T [->] langR T) :=
  csnd ⊚ lunfold.
Definition cons {T : Type} : bool [*] (T [->] langR T)--> langR T :=
  lfold.
Hint Unfold head : cococonsdes.
Hint Unfold tail : cococonsdes.
Hint Unfold cons : cococonsdes.

Lemma headcons_simpl {T : Type} (n : <[ bool ]>) (s : <[ T [->] langR T ]>) : head (cons ⦅n, s⦆) = n.
Proof. coauto. Qed.
Lemma tailcons_simpl {T : Type} (n : <[ bool ]>) (s : <[ T [->] langR T ]>) : tail (cons ⦅n, s⦆) = s.
Proof. coauto. Qed.
Lemma consheadtail_simpl {T : Type} (s : <[ langR T ]>) : cons ⦅head s, tail s⦆ = s.
Proof. coauto. Qed.

Lemma productive_head {T : Type} : productive (uniformP (consume 1)) (@head T).
Proof. coauto. Qed.
Lemma productive_tail {T : Type} : productive (uniformP (consume 1)) (@tail T).
Proof. coauto. Qed.
Lemma productive_cons {T : Type} : productive (uniformP (produce 1)) (@cons T).
Proof. coauto. Qed.
Hint Extern 0 (productive _ head) => (aprd @productive_head) : cocoprd.
Hint Extern 0 (productive _ tail) => (aprd @productive_tail) : cocoprd.
Hint Extern 0 (productive _ cons) => (aprd @productive_cons) : cocoprd.

Lemma lang_bisim_then_eq {T : Type}
  (Q : <[ langR T ]> -> <[ langR T ]> -> Prop)
  (Q_cond : forall (s1 s2 : <[ langR T ]>) (Q_rel : Q s1 s2),
    head s1 = head s2 /\ forall t, Q (tail s1 t) (tail s2 t)) :
  forall (s1 s2 : <[ langR T ]>)
  (Q_rel : Q s1 s2),
  s1 = s2.
Proof. coauto. Qed.

Global Opaque head tail cons.

Tactic Notation "cosimpl_lang" :=
  repeat match goal with
  | |- context[@head ?T (@cons _ ?s)] =>
    rewrite (@headcons_simpl T)
  | |- context[@tail ?T (@cons _ ?s)] =>
    rewrite (@tailcons_simpl T)
  | |- context[@cons ?T ⦅@head _ ?s, @tail _ ?s⦆] =>
    rewrite (@consheadtail_simpl T)
  end.
Tactic Notation "cosimpl_lang" "in" ident(H) :=
  repeat match type of H with
  | context[@head ?T (@cons _ ?s)] =>
    rewrite (@headcons_simpl T) in H
  | context[@tail ?T (@cons _ ?s)] =>
    rewrite (@tailcons_simpl T) in H
  | context[@cons ?T ⦅@head _ ?s, @tail _ ?s⦆] =>
    rewrite (@consheadtail_simpl T) in H
  end.

End LangImpl.

Module Lang : LangType :=
  LangImpl.



Require Import ClassicalDescription.
Definition prop_to_bool (P : Prop) : bool :=
  match (excluded_middle_informative P) with
  | left _ => true
  | right _ => false
  end.

Module Type LangFuns1Type <: LangType.
  Include LangType.
  Definition plusF {T : Type} (self : (lang T * lang T) -> lang T) (x : lang T * lang T) : lang T :=
    cons ((head (fst x) || head (snd x))%bool, fun a => self (tail (fst x) a, tail (snd x) a)).
  Parameter plus : forall {T : Type}, (lang T * lang T) -> lang T.
  Parameter plus_fix : forall {T : Type}, @plusF T plus = plus.

  Definition convolutionF {T : Type} (self : (lang T * lang T) -> lang T) (x : lang T * lang T) : lang T :=
    cons ((head (fst x) && head (snd x))%bool,
      if (head (fst x))
        then fun a => plus (self (tail (fst x) a, snd x), tail (snd x) a)
        else fun a => self (tail (fst x) a, snd x)).
  Parameter convolution : forall {T : Type}, (lang T * lang T) -> lang T.
  Parameter convolution_fix : forall {T : Type}, @convolutionF T convolution = convolution.

  Definition iterF {T : Type} (self : lang T -> lang T) (x : lang T) : lang T :=
    cons (true, fun a => convolution (tail x a, self x)).
  Parameter iter : forall {T : Type}, lang T -> lang T.
  Parameter iter_fix : forall {T : Type}, @iterF T iter = iter.

  Definition shuf {T : Type} (x : lang T * lang T) : lang T :=
    cons ((head (fst x) && head (snd x))%bool,
      fun a => plus (convolution (tail (fst x) a, snd x), convolution (fst x, tail (snd x) a))).

  Definition tabF {T : Type}
    (self : List.list T * (T -> lang T) -> lang T) (x : List.list T * (T -> lang T)) : lang T :=
    cons ((prop_to_bool ((fst x) = List.nil)),
      fun c : T =>
      if (prop_to_bool ((fst x) = List.nil \/ List.head (fst x) <> Some c)) then snd x c else self (List.tail (fst x), tail (snd x c))
    ).
  Parameter tab : forall {T : Type}, List.list T * (T -> lang T) -> lang T.
  Parameter tab_fix : forall {T : Type}, @tabF T tab = tab.

  Definition deltaF {T : Type}
    (self : List.list T * (T -> lang T) -> T -> lang T) (x : List.list T * (T -> lang T)) : T -> lang T :=
    fun t => cons (if (prop_to_bool (fst x = List.nil \/ List.head (fst x) <> Some t))
      then head (snd x t)
      else (prop_to_bool (List.tail (fst x) = List.nil)),
    if (prop_to_bool (fst x = List.nil \/ List.head (fst x) <> Some t))
      then tail (snd x t)
      else self (List.tail (fst x), tail (snd x t))).
  Parameter delta : forall {T : Type}, List.list T * (T -> lang T) -> T -> lang T.
  Parameter delta_fix : forall {T : Type}, @deltaF T delta = delta.

  Definition tableF {T : Type} (xs : List.list T) (self : lang T) : lang T :=
    cons (prop_to_bool (xs = List.nil),
      delta (xs, fun _ => self)).
  Parameter table : forall {T : Type}, List.list T -> lang T.
  Parameter table_fix : forall {T : Type} (xs : List.list T), tableF xs( table xs) = table xs.

End LangFuns1Type.

Module LangFuns1Impl.
Import LangImpl.

Definition bor : [[bool]] [*] [[bool]] --> [[bool]] :=
  fun b => (fst b || snd b)%bool.
Definition band : [[bool]] [*] [[bool]] --> [[bool]] :=
  fun b => (fst b && snd b)%bool.

Definition plusF {T : Type} : (langR T [*] langR T) --> langR T ==> (langR T [*] langR T) --> langR T :=
  sfcompose (sfcompose (sfindep cons) (sfproduct
    (sfindep (↯2 bor ⊚ (head ⊠ head)))
    (sfcompose
      (sfecurry (sfcompose sfself (sfindep (ceapp))))
      (sfindep (cepair ⊚ (tail ⊠ tail))))
  ))
  (sfindep (fpair cid cid)).
Program Definition plus {T} : (langR T [*] langR T) --> langR T :=
  cfixpoint_so plusF (uniformP (produce 0)) _.
Next Obligation. coauto. Qed.
Lemma plus_so_one_productive {T} : so_one_productive (uniformP (produce 0)) (@plusF T).
Proof. coauto. Qed.
Hint Resolve plus_so_one_productive : cocoprd.
Lemma plus_fix {T} : @plusF T plus = plus.
Proof. coauto. Qed.
Lemma plus_prod {T} : productive (uniformP (produce 0)) (@plus T).
Proof. coauto. Qed.
Global Opaque plus.
Hint Extern 0 (productive _ plus) => (aprd @plus_prod) : cocoprd.

Definition convolution_F1 {T} : (langR T [*] langR T) --> langR T ==> ((T [->] langR T) [*] (T [->] langR T) [*] (T [->] langR T)) --> ((T [->] langR T) [*] (T [->] langR T)) :=
  sfcompose
    (sfproduct
      (sfecurry (sfcompose (sfindep plus)
        (sfindep (ceapp ⊚ (cepair ⊠ cid)))))
      (sfindep cid) )
    (sfindep (cantiassociator ⊚ (cid ⊠ ccommutator) ⊚ cassociator)).
Definition convolution_F2 {T} : (langR T [*] langR T) --> langR T ==> (langR T [*] langR T) --> (T [->] langR T) :=
  sfcompose
    (sfecurry (sfcompose sfself (sfindep
      (ccommutator ⊚ (cid ⊠ ceapp) ⊚
        cassociator ⊚ (ccommutator ⊠ cid)))))
    (sfindep (tail ⊠ cid)).
Definition convolution_F3 {T} : (langR T [*] langR T) --> langR T ==> (langR T [*] langR T) --> (((T [->] langR T) [*] (T [->] langR T) [*] (T [->] langR T)) [*] langR T) :=
  sfcompose (sfproduct (sfproduct (sfpair convolution_F2 convolution_F2) (sfindep tail)) (sfindep cid))
    (sfindep (cantiassociator ⊚ (fpair cid ccommutator))).
Hint Unfold convolution_F1 : cocounfold.
Hint Unfold convolution_F2 : cocounfold.
Hint Unfold convolution_F3 : cocounfold.
Definition convolutionF {T : Type} : (langR T [*] langR T) --> langR T ==> (langR T [*] langR T) --> langR T :=
  sfcompose (sfindep cons)
    (sfpair (sfindep ((↯2 band) ⊚ (head ⊠ head)))
      (sfcompose
        (sfite (head ⊚ csnd) (sfindep (cfst ⊚ cfst)) (sfindep (csnd ⊚ cfst)))
        (sfcompose (sfproduct convolution_F1 (sfindep cid)) convolution_F3)
      )
    ).
Program Definition convolution {T} : (langR T [*] langR T) --> langR T :=
  cfixpoint_so convolutionF (uniformP (produce 0)) _.
Next Obligation. coauto. Qed.
Lemma convolution_so_one_productive {T} : so_one_productive (uniformP (produce 0)) (@convolutionF T).
Proof. coauto. Qed.
Hint Resolve convolution_so_one_productive : cocoprd.
Lemma convolution_fix {T} : @convolutionF T convolution = convolution.
Proof. coauto. Qed.
Lemma convolution_prod {T} : productive (uniformP (produce 0)) (@convolution T).
Proof. coauto. Qed.
Global Opaque convolution.
Hint Extern 0 (productive _ convolution) => (aprd @convolution_prod) : cocoprd.

Definition iterF {T : Type} : langR T --> langR T ==> langR T --> langR T :=
  sfcompose (sfindep cons)
    (sfpair
      (sfindep (cconst ↑true))
      (sfcompose
        (sfindep (cecurry
          (convolution ⊚ ccommutator ⊚ (cid ⊠ ceapp) ⊚ cassociator)))
        (sfpair sfself (sfindep tail)))).
Program Definition iter {T} : langR T --> langR T :=
  cfixpoint_so iterF (uniformP (produce 0)) _.
Next Obligation. coauto. Qed.
Lemma iter_so_one_productive {T} : so_one_productive (uniformP (produce 0)) (@iterF T).
Proof. coauto. Qed.
Hint Resolve iter_so_one_productive : cocoprd.
Lemma iter_fix {T} : @iterF T iter = iter.
Proof. coauto. Qed.
Lemma iter_prod {T} : productive (uniformP (produce 0)) (@iter T).
Proof. coauto. Qed.
Global Opaque iter.
Hint Extern 0 (productive _ iter) => (aprd @iter_prod) : cocoprd.

Definition shuf_f1 {T} : (langR T [*] langR T) --> T [->] langR T :=
  cecurry (convolution ⊚ ccommutator ⊚ (cid ⊠ ceapp) ⊚
      cassociator ⊚ (ccommutator ⊠ cid)) ⊚
    (tail ⊠ cid).
Definition shuf_f2 {T} : (langR T [*] langR T) --> T [->] langR T :=
  cecurry (convolution ⊚ (cid ⊠ ceapp) ⊚ cassociator) ⊚
    (cid ⊠ tail).
Hint Unfold shuf_f1 : cocounfold.
Hint Unfold shuf_f2 : cocounfold.
Definition shuf {T : Type} : (langR T [*] langR T) --> langR T :=
  cons ⊚
    (fpair
      ((↯2 band) ⊚ (head ⊠ head))
      ((cecurry (plus ⊚ ceapp)) ⊚ cepair ⊚ (shuf_f1 ⊗ shuf_f2))).
Lemma shuf_prod {T} : productive (uniformP (produce 0)) (@shuf T).
Proof. coauto. Qed.

Definition tabF {T : Type} : List.list T * (T -> lang T) [->] langR T --> List.list T * (T -> lang T) [->] langR T :=
  fun self x => cons ((prop_to_bool ((fst x) = List.nil)),
    fun c : T =>
    if (prop_to_bool ((fst x) = List.nil \/ List.head (fst x) <> Some c)) then snd x c else self (List.tail (fst x), tail (snd x c))
  ).
Definition ctabF {T : Type} : List.list T * (T -> lang T) [->] langR T --> List.list T * (T -> lang T) [->] langR T :=
  ⤩ (fun x : (List.list T * (T -> lang T)) => cons ⊚ ((Ⓒ ↑(prop_to_bool ((fst x) = List.nil))) ⊗ (
    ⤩ (fun c : T => cif (prop_to_bool ((fst x) = List.nil \/ List.head (fst x) <> Some c))
      (Ⓒ (snd x c))
      (ceproj (List.tail (fst x), tail (snd x c))))
  ))).
Lemma tabF_eq {T} :
  @tabF T = ctabF.
Proof. coauto. Qed.
Program Definition tab {T : Type} : <[ List.list T * (T -> lang T) [->] langR T ]> :=
  cfixpoint (ctabF) _.
Next Obligation. coauto. Qed.
Lemma tab_fix {T : Type} : @tabF T tab = tab.
Proof. rewrite tabF_eq. coauto. Qed.

Definition tab2F {T : Type} : List.list T [*] (T [->] langR T) --> langR T ==> List.list T [*] (T [->] langR T) --> langR T :=
  sfcompose (sfindep cons)
    (sfpair
      (sfindep ((cany (List.list T) bool (fun x : <[[ List.list T ]]> => prop_to_bool (x = List.nil))) ⊚ cfst))
      (sfecurry (sfite
        ((cany ([[T]] [*] [[List.list T]]) bool (fun x : <[ T [*] List.list T ]> => prop_to_bool (snd x = List.nil \/ List.head (snd x) <> Some (fst x)))) ⊚ cfst ⊚ cantiassociator ⊚ ccommutator)
        (sfindep (ceapp ⊚ csnd ⊚ cassociator))
        (sfcompose sfself (sfindep (((cany (List.list T) (List.list T) (@List.tail T)) ⊠ (tail ⊚ ceapp)) ⊚ cassociator))))
      )
    ).
Lemma tab2F_eq {T} :
  @tab2F T = tabF.
Proof. reflexivity. Qed.
Definition tab2P {T : Type} : List.list T [*] (T [->] langR T) -P-> langR T :=
  uniformP (produce 1).
Hint Unfold tab2P : cocounfold.
Program Definition tab2 {T : Type} : List.list T [*] (T [->] langR T) --> langR T :=
  cfixpoint_so (@tab2F T) (tab2P) _.
Next Obligation. coauto. Qed.
Lemma tab2_so_one_productive {T : Type} : so_one_productive (tab2P) (@tab2F T).
Proof. coauto. Qed.
Hint Resolve tab2_so_one_productive : cocoprd.
Lemma tab2_fix {T : Type} : @tab2F T tab2 = tab2.
Proof. coauto. Qed.
Lemma tab2_prod {T : Type} : productive (tab2P) (@tab2 T).
Proof. coauto. Qed.
Global Opaque tab2.
Hint Extern 0 (productive _ tab2) => (aprd @tab2_prod) : cocoprd.

Definition delta2 {T : Type} : List.list T [*] (T [->] langR T) --> T [->] langR T :=
  tail ⊚ tab2.
Hint Unfold delta2 : cococonsdes.
Lemma productive_delta2 {T : Type} : productive (uniformP (produce 0)) (@delta2 T).
Proof. coauto. Qed.
Hint Extern 0 (productive _ delta2) => (aprd @productive_delta2) : cocoprd.

Definition deltaF {T : Type} : List.list T [*] (T [->] langR T) --> T [->] langR T ==> List.list T [*] (T [->] langR T) --> T [->] langR T :=
  sfecurry (
    sfcompose (sfindep cons)
    (sfpair
      (sfindep
        (cnif (fun x : <[ T [*] List.list T ]> => prop_to_bool ((snd x) = List.nil \/ List.head (snd x) <> Some (fst x)))
          (head ⊚ ceapp ⊚ ccommutator ⊚ (cany ([[T]] [*] [[List.list T]]) (T) fst ⊠ cid))
          (cany ([[T]] [*] [[List.list T]]) bool (fun x : <[ T [*] List.list T ]> => prop_to_bool (List.tail (snd x) = List.nil)) ⊚ cfst)
        ⊚ (cany ([[T]] [*] [[List.list T]]) ([[T * List.list T]]) id ⊠ cid) ⊚ cassociator ⊚ ((cid ⊗ cid) ⊠ cid) ⊚ cantiassociator ⊚ ccommutator
        )
      )
      (sfite
        ((cany ([[T]] [*] [[List.list T]]) bool (fun x : <[ [[T]] [*] [[List.list T]] ]> => prop_to_bool ((snd x) = List.nil \/ List.head (snd x) <> Some (fst x)))) ⊚ cfst ⊚ cantiassociator ⊚ ccommutator)
        (sfindep (tail ⊚ ceapp ⊚ csnd ⊚ cassociator))
        (sfcompose sfself (sfindep (((cany (List.list T) (List.list T) (@List.tail T)) ⊚ cfst ⊚ cfst) ⊗ (tail ⊚ ceapp ⊚ csnd ⊚ cassociator))))
      )
    )
  ).
Definition deltaP {T : Type} : List.list T [*] (T [->] langR T) -P-> T [->] langR T :=
  uniformP (produce 0).
Hint Unfold deltaP : cocounfold.
Program Definition delta {T : Type} : List.list T [*] (T [->] langR T) --> T [->] langR T :=
  cfixpoint_so (@deltaF T) (deltaP) _.
Next Obligation. coauto. Qed.
Lemma delta_so_one_productive {T : Type} : so_one_productive (deltaP) (@deltaF T).
Proof. coauto. Qed.
Hint Resolve delta_so_one_productive : cocoprd.
Lemma delta_fix {T : Type} : @deltaF T delta = delta.
Proof. coauto. Qed.
Lemma delta_prod {T : Type} : productive (deltaP) (@delta T).
Proof. coauto. Qed.
Global Opaque delta.
Hint Extern 0 (productive _ delta) => (aprd @delta_prod) : cocoprd.

Definition tableF {T : Type} (xs : List.list T) : langR T --> langR T :=
  cons ⊚ (cconst (↑(prop_to_bool (xs = List.nil))) ⊗
    delta ⊚ (cconst ↑xs ⊗ (cecurry cfst))).
Program Definition table {T : Type} (xs : List.list T) : <[ langR T ]> :=
  cfixpoint (tableF xs) _.
Next Obligation. coauto. Qed.
Lemma table_fix {T : Type} (xs : List.list T) :
  tableF xs (table xs) = table xs.
Proof. coauto. Qed.

End LangFuns1Impl.

Module LangFuns1 : LangFuns1Type :=
  LangImpl <+ LangFuns1Impl.



Module Type LangAllType := LangFuns1Type.

Module LangAllImpl :=
  LangImpl <+ LangFuns1Impl.

Module LangAll : LangAllType :=
  LangAllImpl.

Close Scope cocosym_scope.