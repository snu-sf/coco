(* Coco tutorial 6: Indexed Coinductive Types and their Corecursive Functions *)

(** So far we have worked with non-indexed coinductive types.
  In this chapter, we will define indexed (dependent) coinductive types.
  This is a generalization of what we covered from [t2_FO.v] to [t5_Bisim.v],
  as non-indexed coinductive types are just a special case of indexed coinductive types
  with index type [unit]. *)

(* ################################################################# *)
(* Defining Indexed Coinductive Type Covector *)

Require Import coco.
Require Import Coq.Program.Equality. (* to use tactic [dependent destruction] *)
Open Scope cocosym_scope.

(** Our example is [covector], which represents an array of fixed size that may be infinite.
  In equation form:
  [covector T h =
    match (h : hnat) with
    | fnt 0 => unit
    | fnt (S n) => T * (covector T (fnt n))
    | infinity => T * (covector T infinity)
    end]
  where [hnat] is the type for hyper-natural numbers - essentially natural numbers plus infinity.
  Note that there's a coercion from [nat] to [hnat] in the following code. *)

(* Print hnat. *)
Goal forall n:nat, (n : hnat) <> infinity.
Proof. intros n H. inversion H. Qed.

CoInductive covector' (T : Type) : hnat -> Type :=
  | conil : covector' T (fnt 0)
  | cons_fnt n : (covector' T (fnt n)) -> covector' T (fnt (S n))
  | cons_inf : covector' T infinity -> covector' T infinity.

Module Type CovectorType.
  Parameter covector : Type -> hnat -> Type.
  Parameter head : forall {T : Type} h, covector T (1+h)%hnat -> T.
  Parameter tail : forall {T : Type} h, covector T (1+h)%hnat -> covector T h.
  Parameter cons : forall {T : Type} h, T * (covector T h) -> covector T (1+h)%hnat.
  Parameter conil : forall {T : Type}, covector T 0.
  Parameter headcons_simpl : forall (T : Type) h (n : T) (c : covector T h), head h (cons h (n, c)) = n.
  Parameter tailcons_simpl : forall (T : Type) h (n : T) (c : covector T h), tail h (cons h (n, c)) = c.
  Parameter consheadtail_simpl : forall (T : Type) h (c : covector T (1+h)%hnat), cons h (head h c, tail h c) = c.
  Variant covector_bisim_gen {T : Type} self :
    forall h, covector T h -> covector T h -> Prop :=
  | _covector_bisim_gen0 c1 c2 :
    covector_bisim_gen self 0 c1 c2
  | _covector_bisim_gen1 h c1 c2
    (covector_bisim_Gen: (head h c1 = head h c2) /\ self h (tail h c1) (tail h c2)) :
    covector_bisim_gen self (1+h)%hnat c1 c2.
  Parameter covector_bisim_then_eq : forall {T}
    (Q : forall h, covector T h -> covector T h -> Prop)
    (Q_cond : forall h (c1 c2 : covector T h) (Q_rel : Q h c1 c2), covector_bisim_gen Q h c1 c2)
    h (c1 c2 : covector T h)
    (Q_rel : Q h c1 c2),
    c1 = c2.
  Tactic Notation "cosimpl_covector" :=
    repeat match goal with
    | |- context[@head ?T _ (@cons _ _ ?s)] =>
      rewrite (@headcons_simpl T)
    | |- context[@tail ?T _ (@cons _ _ ?s)] =>
      rewrite (@tailcons_simpl T)
    | |- context[@cons ?T _ (@head _ _ ?s, @tail _ _ ?s)] =>
      rewrite (@consheadtail_simpl T)
    end.
  Tactic Notation "cosimpl_covector" "in" ident(H) :=
    repeat match type of H with
    | context[@head ?T _ (@cons _ _ ?s)] =>
      rewrite (@headcons_simpl T) in H
    | context[@tail ?T _ (@cons _ _ ?s)] =>
      rewrite (@tailcons_simpl T) in H
    | context[@cons ?T _ (@head _ _ ?s, @tail _ _ ?s)] =>
      rewrite (@consheadtail_simpl T) in H
    end.
End CovectorType.

Module CovectorImpl.
(** For indexed coinductive types, we use [cRaw] instead of [cRawU].
  Unlike [cRawU], we need pattern matching to build the R.
  [⟬ι] and [⟭] wrap cRaw notations, just as [⟬] and [⟭] wrap cRawU notations.
  At the begining, start with [ρι] instead of [ρ].
  Note that now recursive accurance [(-)] needs index for instantiation, denoted as [<i>]. *)
Definition covectorR (T : Type) : cRaw hnat := ρι
  (fun h => match h with
  | fnt 0 => ⟬ι |unit| ⟭
  | fnt (S n) => ⟬ι |T| * (-) <(fnt n)> ⟭
  | infinity => ⟬ι |T| * (-) <infinity> ⟭
  end).
Hint Unfold covectorR : cocosynconv.

(** Note that [covector T] is of type [hnat -> Type], not [Type]. *)
Definition covector T h := <[ covectorR T h ]>.
Arguments covector : simpl never.

(** Use [_ -ι-> _] instead of [_ --> _] and [_ -ι-> _ ==> _ -ι-> _] instead of [_ --> _ ==> _ --> _] *)
(** Function combinators are same, but you need pattern matching about the index. *)

Definition cvfold {T : Type} :
  (fun h => match h with
    | fnt 0 => unit
    | fnt (S n) => T [*] (covectorR T (fnt n))
    | infinity => T [*] (covectorR T infinity)
    end) -ι-> 
  (covectorR T) :=
  fun h => match h with
  | fnt 0 => (covectorR T).(cfold) (fnt 0)
  | fnt (S n) => (covectorR T).(cfold) (fnt (S n))
  | infinity => (covectorR T).(cfold) (infinity)
  end.
Definition cvunfold {T : Type} :
  (covectorR T) -ι->
  (fun h => match h with
    | fnt 0 => unit
    | fnt (S n) => T [*] (covectorR T (fnt n))
    | infinity => T [*] (covectorR T infinity)
    end) :=
  fun h => match h with
  | fnt 0 => (covectorR T).(cunfold) (fnt 0)
  | fnt (S n) => (covectorR T).(cunfold) (fnt (S n))
  | infinity => (covectorR T).(cunfold) (infinity)
  end.
Hint Unfold cvfold : cococonsdes.
Hint Unfold cvunfold : cococonsdes.

Lemma productive_cvfold {T : Type} (h : hnat) : productive (uniformP (produce 1)) (@cvfold T h).
(** Destruct index before using [counwinds] or [coauto]. *)
Proof. destruct h; [destruct n|]; coauto. Qed.
Lemma productive_cvunfold {T : Type} (h : hnat) : productive (uniformP (consume 1)) (@cvunfold T h).
Proof. destruct h; [destruct n|]; coauto. Qed.
Hint Extern 0 (productive _ (cvfold _)) => (aprd @productive_cvfold) : cocoprd.
Hint Extern 0 (productive _ (cvunfold _)) => (aprd @productive_cvunfold) : cocoprd.

Variant covector_bisim_base_gen {T : Type} self : 
  forall h, <[ covectorR T h ]> -> <[ covectorR T h ]> -> Prop :=
| _covector_bisim_base_gen0 c1 c2 :
  covector_bisim_base_gen self 0 c1 c2
| _covector_bisim_base_gen1 n c1 c2
  (covector_bisim_Gen: match cvunfold (fnt (S n)) c1, cvunfold (fnt (S n)) c2 with
    | (h1,t1), (h2,t2) => h1 = h2 /\ self (fnt n) t1 t2
    end) :
  covector_bisim_base_gen self (fnt (S n)) c1 c2
| _covector_bisim_base_gen2 c1 c2
  (covector_bisim_Gen: match cvunfold infinity c1, cvunfold infinity c2 with
    | (h1,t1), (h2,t2) => h1 = h2 /\ self infinity t1 t2
    end) :
  covector_bisim_base_gen self infinity c1 c2.
Lemma covector_bisim_then_eq_base {T}
  (Q : forall h, <[ covectorR T h ]> -> <[ covectorR T h ]> -> Prop)
  (Q_cond : forall h (c1 c2 : <[ covectorR T h ]>) (Q_rel : Q h c1 c2), covector_bisim_base_gen Q h c1 c2) :
  forall h (c1 c2 : <[ covectorR T h ]>)
  (Q_rel : Q h c1 c2),
  c1 = c2.
Proof. coauto. Qed.

Definition head {T : Type} : (fun h => covectorR T (1+h)%hnat) -ι-> (fun _ => T) :=
  fun h => match h with
    | fnt n => cfst ⊚ cvunfold (fnt (S n))
    | infinity => cfst ⊚ cvunfold infinity
    end.
Definition tail {T : Type} : (fun h => covectorR T (1+h)%hnat) -ι-> (covectorR T) :=
  fun h => match h with
    | fnt n => csnd ⊚ cvunfold (fnt (S n))
    | infinity => csnd ⊚ cvunfold infinity
    end.
Definition cons {T : Type} :
  (fun h => T [*] (covectorR T h)) -ι-> (fun h => covectorR T (1+h)%hnat) :=
  fun h => match h with
    | fnt n => cvfold (fnt (S n))%hnat
    | infinity => cvfold infinity
    end.
Definition conil {T : Type} : <[ covectorR T 0 ]> :=
  cvfold 0 tt.
Hint Unfold head : cococonsdes.
Hint Unfold tail : cococonsdes.
Hint Unfold cons : cococonsdes.
Hint Unfold conil : cococonsdes.

Lemma headcons_simpl {T : Type} h : forall (n : <[ T ]>) (c : <[ covectorR T h ]>), head h (cons h ⦅n, c⦆) = n.
Proof.
  destruct h; coauto.
Qed.
Lemma tailcons_simpl {T : Type} h : forall (n : <[ T ]>) (c : <[ covectorR T h ]>), tail h (cons h ⦅n, c⦆) = c.
Proof.
  destruct h; coauto.
Qed.
Lemma consheadtail_simpl {T : Type} h : forall (c : <[ covectorR T (1+h)%hnat ]>), cons h ⦅head h c, tail h c⦆ = c.
Proof.
  destruct h; coauto.
Qed.

Lemma productive_head {T : Type} (h : hnat) : productive (uniformP (consume 1)) (@head T h).
Proof. destruct h; coauto. Qed.
Lemma productive_tail {T : Type} (h : hnat) : productive (uniformP (consume 1)) (@tail T h).
Proof. destruct h; coauto. Qed.
Lemma productive_cons {T : Type} (h : hnat) : productive (uniformP (produce 1)) (@cons T h).
Proof. destruct h; coauto. Qed.
Hint Extern 0 (productive _ (head _)) => (aprd @productive_head) : cocoprd.
Hint Extern 0 (productive _ (tail _)) => (aprd @productive_tail) : cocoprd.
Hint Extern 0 (productive _ (cons _)) => (aprd @productive_cons) : cocoprd.

Variant covector_bisim_gen {T : Type} self :
  forall h, <[ covectorR T h ]> -> <[ covectorR T h ]> -> Prop :=
| _covector_bisim_gen0 c1 c2 :
  covector_bisim_gen self 0 c1 c2
| _covector_bisim_gen1 h c1 c2
  (covector_bisim_Gen: (head h c1 = head h c2) /\ self h (tail h c1) (tail h c2)) :
  covector_bisim_gen self (1+h)%hnat c1 c2.
Lemma covector_bisim_then_eq {T}
  (Q : forall h, <[ covectorR T h ]> -> <[ covectorR T h ]> -> Prop)
  (Q_cond : forall h (c1 c2 : <[ covectorR T h ]>) (Q_rel : Q h c1 c2), covector_bisim_gen Q h c1 c2) :
  forall h (c1 c2 : <[ covectorR T h ]>)
  (Q_rel : Q h c1 c2),
  c1 = c2.
Proof. coauto. Qed.

Tactic Notation "cosimpl_covector" :=
  repeat match goal with
  | |- context[@head ?T _ (@cons _ _ ?s)] =>
    rewrite (@headcons_simpl T)
  | |- context[@tail ?T _ (@cons _ _ ?s)] =>
    rewrite (@tailcons_simpl T)
  | |- context[@cons ?T _ ⦅@head _ _ ?s, @tail _ _ ?s⦆] =>
    rewrite (@consheadtail_simpl T)
  end.
Tactic Notation "cosimpl_covector" "in" ident(H) :=
  repeat match type of H with
  | context[@head ?T _ (@cons _ _ ?s)] =>
    rewrite (@headcons_simpl T) in H
  | context[@tail ?T _ (@cons _ _ ?s)] =>
    rewrite (@tailcons_simpl T) in H
  | context[@cons ?T _ ⦅@head _ _ ?s, @tail _ _ ?s⦆] =>
    rewrite (@consheadtail_simpl T) in H
  end.

End CovectorImpl.

Module Covector : CovectorType :=
  CovectorImpl.

(* ################################################################# *)
(* Bisimulation for Indexed Coinductive Type Covector *)

Module Type CovectorBisimType <: CovectorType.
  Include CovectorType.
  Parameter covector_bisim_mon : forall {T : Type}, monotone3 (@covector_bisim_gen T).
  Hint Resolve covector_bisim_mon: paco.
  Definition covector_bisim {T : Type} : forall h, covector T h -> covector T h -> Prop :=
    paco3 (@covector_bisim_gen T) bot3.
  Parameter covector_bisim_eq : forall (T : Type) h (c1 c2 : covector T h),
    covector_bisim h c1 c2 <-> c1 = c2.
End CovectorBisimType.

Module CovectorBisimImpl.
Import CovectorImpl.

Lemma covector_bisim_mon : forall {T : Type}, monotone3 (@covector_bisim_gen T).
Proof.
  unfold monotone3. intros. induction IN.
  - econstructor.
  - econstructor. destruct covector_bisim_Gen. split; eauto.
Qed.
Hint Extern 0 (monotone3 covector_bisim_gen) =>
  apply covector_bisim_mon : paco.
Definition covector_bisim {T : Type} : forall h, <[ covectorR T h ]> -> <[ covectorR T h ]> -> Prop :=
  paco3 (@covector_bisim_gen T) bot3.
Lemma covector_bisim_eq : forall (T : Type) h (c1 c2 : <[ covectorR T h ]>),
  covector_bisim h c1 c2 <-> c1 = c2.
Proof.
  split; intros.
  - apply (covector_bisim_then_eq covector_bisim); auto.
    intros. punfold Q_rel. dependent destruction Q_rel.
    + econstructor.
    + econstructor. destruct covector_bisim_Gen.
      inversion H1; split; try solve [auto]. destruct H2.
  - generalize dependent c2. generalize dependent c1. generalize dependent h.
    pcofix CIH; intros. pfold.
    assert (hP : h = 0 \/ exists h', h = (1+h')%hnat). {
      destruct h. destruct n.
      - left. reflexivity.
      - right. exists (fnt n). reflexivity.
      - right. exists infinity. reflexivity.
    }
    destruct hP.
    + subst. econstructor.
    + destruct H as [h']. subst. econstructor.
      destruct h'; split; eauto.
Qed.

End CovectorBisimImpl.

Module CovectorBisim : CovectorBisimType :=
  CovectorImpl <+ CovectorBisimImpl.

(* ################################################################# *)
(* Corecursive Function Growing in Indexed Coinductive Type Covector *)

(** The only index value that [growing] uses is [infinity].
  Since there are no index changes, you can proceed just as you did with non-indexed types. *)

Module Type CovectorGrowingType <: CovectorType.
  Include CovectorBisimType.
  Definition growingF {T} (g : T -> T) :=
    fun (self : T -> covector T infinity) (n : T) => cons infinity (n, self (g n)).
  Parameter growing : forall {T} (g : T -> T), T -> covector T infinity.
  Parameter growing_fix : forall {T} (g : T -> T), growingF g (growing g) = growing g.
End CovectorGrowingType.

Module CovectorGrowingImpl.
Import CovectorImpl.

Definition growingF {T} (g : T -> T) : (T [->] covectorR T infinity) --> (T [->] covectorR T infinity) :=
  cgecurry ((cons infinity) ⊚ (cid ⊠ cgeapp g)).
Program Definition growing {T} (g : T -> T) : <[ T [->] covectorR T infinity ]> :=
  cfixpoint (growingF g) _.
Next Obligation. coauto. Qed.
Lemma growing_fix {T} (g : T -> T) : growingF g (growing g) = growing g.
Proof. coauto. Qed.
Global Opaque growing.

End CovectorGrowingImpl.

Module CovectorGrowing : CovectorGrowingType :=
  CovectorImpl <+ CovectorBisimImpl <+ CovectorGrowingImpl.

(* ################################################################# *)
(* Corecursive Function Map in Indexed Coinductive Type Covector *)

(* [map] is a mapping function for [covector].
  Unlike [growing], here we need to handle index changes. *)

Module Type CovectorMapType <: CovectorType.
  Include CovectorType.
  Definition mapF {T1 T2} (g : T1 -> T2) (self : forall (h : hnat), covector T1 h -> covector T2 h) (h : hnat) : covector T1 h -> covector T2 h :=
    match h with
    | fnt 0 => fun x => conil
    | fnt (S h') =>
        fun x => cons h' (g (head h' x), self h' (tail h' x))
    | infinity =>
        fun x => cons infinity (g (head infinity x), self infinity (tail infinity x))
    end.
  Parameter map : forall {T1 T2} (g : T1 -> T2) (h : hnat), covector T1 h -> covector T2 h.
  Parameter map_fix : forall {T1 T2} (g : T1 -> T2), mapF g (map g) = map g.
End CovectorMapType.

Module CovectorMapImpl.
Import CovectorImpl.

(* Define generating function using spi combinators.
  For indexed corecursive functions, we need to use [so_productiveI].
  However, we first use [so_productivepI] as an intermediate step,
  where 'p' stands for partial, and wrap it with [⩗]. *)

(* This allows us to use plain productivity without defining a new indexed version.
  Use [⩗] (notation for [c2FunpI_to_c2FunI]), and spi (second-order partial indexed) function combinators for generating functions.
  Each SO combinator has a corresponding spi combinator:
  - [sfself] <=> [spifself]
  - [sfindep] <=> [spifindep]
  - [sfcompose] <=> [spifcompose]
  etc. *)
(* Print cFunI. *)
(* Print c2FunI. *)
(* Print c2FunpI. *)
(* Check so_productiveI. *)
(* Check so_productivepI. *)
(* Check c2FunpI_to_c2FunI. *)

(** Due to index pattern matching, we do not have definitional equality
  between [mapF] (generating function in Module Type) and [cmapF] (generating function in Implementation Module). *)
Definition cmapF {T1 T2 : Type} (g : T1 --> T2) : covectorR T1 -ι-> covectorR T2 ==> covectorR T1 -ι-> covectorR T2 :=
  ⩗ (
    fun h => match h with
    | fnt 0 =>
      λ-pi (Ⓒconil)
    | fnt (S h') =>
      (λ-pi (cons h')) ⊚2pi
        ((λ-pi (↯g ⊚ (head h'))) ⊗2pi ((spifself (fnt h')) ⊚2pi (λ-pi (tail h'))))
    | infinity =>
      (λ-pi (cons infinity)) ⊚2pi
        ((λ-pi (↯g ⊚ (head infinity))) ⊗2pi ((spifself infinity) ⊚2pi (λ-pi (tail infinity))))
    end
  ).
Definition mapF {T1 T2} (g : T1 -> T2) (self : forall (h : hnat), <[ covectorR T1 h ]> -> <[ covectorR T2 h ]>) (h : hnat) : <[ covectorR T1 h ]> -> <[ covectorR T2 h ]> :=
  match h with
  | fnt 0 => fun x => conil
  | fnt (S h') =>
      fun x => cons h' (g (head h' x), self h' (tail h' x))
  | infinity =>
      fun x => cons infinity (g (head infinity x), self infinity (tail infinity x))
  end.
Lemma mapF_eq {T1 T2} (g : T1 -> T2) :
  mapF g = cmapF g.
Proof.
  unfold mapF, cmapF.
  counwinds.
Qed.

Definition mapP {T1 T2} : forall h, (covectorR T1 h) -P-> (covectorR T2 h) :=
  fun h => uniformP (produce 0).
Hint Unfold mapP : cocounfold.

Program Definition map {T1 T2} (g : T1 -> T2) : (covectorR T1) -ι-> (covectorR T2) :=
  cfixpoint_soi (cmapF g) mapP _.
Next Obligation.
  coauto.
Qed.

Lemma map_so_one_productive {T1 T2} (g : T1 -> T2) :
  so_one_productiveI mapP (cmapF g).
Proof. coauto. Qed.
Hint Resolve map_so_one_productive : cocoprd.

Lemma map_fix {T1 T2} (g : T1 -> T2) : mapF g (map g) = map g.
Proof.
  (** Use [mapF_eq] to convert [mapF] to [cmapF]. *)
  rewrite mapF_eq. coauto.
Qed.
Lemma map_prod {T1 T2} (g : T1 -> T2) : forall i, productive (mapP i) (map g i).
Proof. coauto. Qed.
Global Opaque map.
Hint Extern 0 (productive _ (map _ _)) => (aprd @map_prod) : cocoprd.

End CovectorMapImpl.

Module CovectorMap : CovectorMapType :=
  CovectorImpl <+ CovectorBisimImpl <+ CovectorGrowingImpl <+ CovectorMapImpl.



(* append *)
Module Type CovectorAppendType <: CovectorType.
  Include CovectorMapType.
  Program Definition appendF {T} (f : forall nm, covector T (fst nm) * covector T (snd nm) -> covector T (fst nm + snd nm)%hnat) nm : covector T (fst nm) * covector T (snd nm) -> covector T (fst nm + snd nm)%hnat :=
    match nm with
    | (fnt 0, _) => snd
    | (infinity, _) => fst
    | (fnt (S n'), m) => fun v => cons (fnt n' + m)%hnat (head (fnt n') (fst v), f (fnt n', m) (tail (fnt n') (fst v), snd v))
    end.
  (** You may need to use [Program Deifinition] because of dependent types. *)
  Next Obligation.
    destruct h0; auto.
  Defined.
  Next Obligation.
    destruct h0; auto.
  Defined.
  Parameter append : forall {T}, forall nm, covector T (fst nm) * covector T (snd nm) -> covector T (fst nm + snd nm)%hnat.
  Parameter append_fix : forall {T}, (@appendF T) append = append.
End CovectorAppendType.

Module CovectorAppendImpl.
Import CovectorImpl.

Program Definition cappendF {T} : (fun nm => (covectorR T (fst nm)) [*] (covectorR T (snd nm))) -ι-> (fun nm => covectorR T (fst nm + snd nm)%hnat) ==> (fun nm => (covectorR T (fst nm)) [*] (covectorR T (snd nm))) -ι-> (fun nm => covectorR T (fst nm + snd nm)%hnat) :=
  ⩗ (
    fun (nm : hnat * hnat) => match nm with
    | (fnt 0, fnt _) =>
      λ-pi csnd
    | (fnt 0, infinity) =>
      λ-pi csnd
    | (infinity, _) =>
      λ-pi cfst
    | (fnt (S n'), fnt m) =>
      (λ-pi (cons (n' + m)%hnat)) ⊚2pi
        ((λ-pi (head n' ⊚ cfst)) ⊗2pi
          ((spifself (fnt n', fnt m)) ⊚2pi (λ-pi (tail n' ⊠ cid))))
    | (fnt (S n'), infinity) =>
      (λ-pi (cons (n' + infinity)%hnat)) ⊚2pi
        ((λ-pi (head n' ⊚ cfst)) ⊗2pi
          ((spifself (fnt n', infinity)) ⊚2pi (λ-pi (tail n' ⊠ cid))))
    end
  ).
Program Definition appendF {T} (f : forall nm, <[ covectorR T (fst nm) ]> * <[ covectorR T (snd nm) ]> -> <[ covectorR T (fst nm + snd nm)%hnat ]>) nm : <[ covectorR T (fst nm) ]> * <[ covectorR T (snd nm) ]> -> <[ covectorR T (fst nm + snd nm)%hnat ]> :=
  match nm with
  | (fnt 0, _) => snd
  | (infinity, _) => fst
  | (fnt (S n'), m) => fun v => cons (fnt n' + m)%hnat (head (fnt n') (fst v), f (fnt n', m) (tail (fnt n') (fst v), snd v))
  end.
Next Obligation.
  destruct h0; auto.
Defined.
Next Obligation.
  destruct h0; auto.
Defined.
Lemma appendF_eq {T} :
  @appendF T = cappendF.
Proof.
  unfold appendF, cappendF.
  extensionality self. extensionality h. extensionality x.
  destruct h, h, h0; counwinds.
  - destruct n,n0,x; counwinds.
  - destruct n,x; counwinds.
Qed.

Definition appendP {T} : forall h, ((covectorR T (fst h)) [*] (covectorR T (snd h))) -P-> (covectorR T (fst h + snd h)%hnat) :=
  fun h => uniformP (produce 0).
Hint Unfold appendP : cocounfold.

Program Definition append {T} : (fun nm => (covectorR T (fst nm)) [*] (covector T (snd nm))) -ι-> (fun nm => covectorR T (fst nm + snd nm)%hnat) :=
  cfixpoint_soi cappendF appendP _.
Next Obligation.
  (* coauto. *)
  (** [coauto] works also in this case,
    but let's follow the proof below to see how it can be done manually. *)
  intros i x. codefault_preprimemover.
  apply_coin_fold_carefully; pose_stt_unfold_hyp.
  destruct h,h0; [destruct n0| destruct n0| |]; simpl in *; eauto.
  codefault.
Qed.

Lemma append_so_one_productive {T} :
  so_one_productiveI appendP (@cappendF T).
Proof. coauto. Qed.
Hint Resolve append_so_one_productive : cocoprd.

Lemma append_fix {T} : (@appendF T) append = append.
Proof. rewrite appendF_eq. coauto. Qed.
Lemma append_prod {T} : forall i, productive (appendP i) (@append T i).
Proof. coauto. Qed.
Global Opaque append.
Hint Extern 0 (productive _ (append _)) => (aprd @append_prod) : cocoprd.

End CovectorAppendImpl.

Module CovectorAppend : CovectorAppendType :=
  CovectorImpl <+ CovectorBisimImpl <+ CovectorGrowingImpl <+ CovectorMapImpl <+ CovectorAppendImpl.

Module Type CovectorAllType := CovectorAppendType.

Module CovectorAll : CovectorAllType :=
  CovectorAppend.

Close Scope cocosym_scope. 