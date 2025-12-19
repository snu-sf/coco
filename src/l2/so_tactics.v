Require Import l1all so cfixpoint_so soi cfixpoint_soi.
Require Import sflib.
From Coq Require Import Arith Lia Basics RelationClasses String.
From Paco Require Import paco.
(* Axioms *)
From Coq Require Import FunctionalExtensionality Eqdep.

Hint Unfold sfcompose : cocosynconv.
Hint Unfold sfself : cocosynconv.
Hint Unfold sfindep : cocosynconv.
Hint Unfold sfmap : cocosynconv.
Hint Unfold sflmap : cocosynconv.
Hint Unfold sfemap : cocosynconv.
Hint Unfold sfite : cocosynconv.
Hint Unfold sfpair : cocosynconv.
Hint Unfold sfproduct : cocosynconv.
Hint Unfold sfcopair : cocosynconv.
Hint Unfold sfcoproduct : cocosynconv.
Hint Unfold sfecurry : cocosynconv.
Hint Unfold sfgecurry : cocosynconv.
Hint Unfold sfnswap : cocosynconv.
Hint Unfold sfnif : cocosynconv.

Hint Unfold productivity_sfmap : cocounfold_lib.
Hint Unfold productivity_sfecurry : cocounfold_lib.
Hint Unfold productivity_sfnswap : cocounfold_lib.

(* aprd for apply productivity *)
Ltac aprd_pre l :=
  lazymatch type of l with
  | productive _ ?f =>
    match goal with
    | |- productive _ (_ ?j1 ?j2 ?j3 ?j4 ?j5) => apply (l j1 j2 j3 j4 j5)
    | |- productive _ (_ ?j1 ?j2 ?j3 ?j4) => apply (l j1 j2 j3 j4)
    | |- productive _ (_ ?j1 ?j2 ?j3) => apply (l j1 j2 j3)
    | |- productive _ (_ ?j1 ?j2) => apply (l j1 j2)
    | |- productive _ (_ ?j1) => apply (l j1)
    | |- productive _ ?f => apply l
    end
  | forall _, productive _ _ =>
    match goal with
    | |- productive _ (_ ?j1 ?j2 ?j3 ?j4 ?j5) => apply (l j1 j2 j3 j4 j5)
    | |- productive _ (_ ?j1 ?j2 ?j3 ?j4) => apply (l j1 j2 j3 j4)
    | |- productive _ (_ ?j1 ?j2 ?j3) => apply (l j1 j2 j3)
    | |- productive _ (_ ?j1 ?j2) => apply (l j1 j2)
    | |- productive _ (_ ?j1) => apply (l j1)
    | |- productive _ ?f => apply l
    end
  | forall _ _, productive _ _ =>
    match goal with
    | |- productive _ (_ ?j1 ?j2 ?j3 ?j4 ?j5) => apply (l j1 j2 j3 j4 j5)
    | |- productive _ (_ ?j1 ?j2 ?j3 ?j4) => apply (l j1 j2 j3 j4)
    | |- productive _ (_ ?j1 ?j2 ?j3) => apply (l j1 j2 j3)
    | |- productive _ (_ ?j1 ?j2) => apply (l j1 j2)
    | |- productive _ (_ ?j1) => apply (l j1)
    | |- productive _ ?f => apply l
    end
  | forall _ _ _, productive _ _ =>
    match goal with
    | |- productive _ (_ ?j1 ?j2 ?j3 ?j4 ?j5) => apply (l j1 j2 j3 j4 j5)
    | |- productive _ (_ ?j1 ?j2 ?j3 ?j4) => apply (l j1 j2 j3 j4)
    | |- productive _ (_ ?j1 ?j2 ?j3) => apply (l j1 j2 j3)
    | |- productive _ (_ ?j1 ?j2) => apply (l j1 j2)
    | |- productive _ (_ ?j1) => apply (l j1)
    | |- productive _ ?f => apply l
    end
  | forall _ _ _ _, productive _ _ =>
    match goal with
    | |- productive _ (_ ?j1 ?j2 ?j3 ?j4 ?j5) => apply (l j1 j2 j3 j4 j5)
    | |- productive _ (_ ?j1 ?j2 ?j3 ?j4) => apply (l j1 j2 j3 j4)
    | |- productive _ (_ ?j1 ?j2 ?j3) => apply (l j1 j2 j3)
    | |- productive _ (_ ?j1 ?j2) => apply (l j1 j2)
    | |- productive _ (_ ?j1) => apply (l j1)
    | |- productive _ ?f => apply l
    end
  | forall _ _ _ _ _, productive _ _ =>
    match goal with
    | |- productive _ (_ ?j1 ?j2 ?j3 ?j4 ?j5) => apply (l j1 j2 j3 j4 j5)
    | |- productive _ (_ ?j1 ?j2 ?j3 ?j4) => apply (l j1 j2 j3 j4)
    | |- productive _ (_ ?j1 ?j2 ?j3) => apply (l j1 j2 j3)
    | |- productive _ (_ ?j1 ?j2) => apply (l j1 j2)
    | |- productive _ (_ ?j1) => apply (l j1)
    | |- productive _ ?f => apply l
    end
  end.
Ltac aprd l :=
  (once aprd_pre l); auto.

Tactic Notation "unfold_func_instance" constr(h) := (* not exhaustive *)
  match h with
  | @cid => idtac
  | @fcompose => idtac
  | @fpair => idtac
  | @fproduct => idtac
  | @fcopair => idtac
  | @fcoproduct => idtac
  | @fmap => idtac
  | @flmap => idtac
  | @femap => idtac
  | @cgecurry_old => idtac
  | @cgecurry => idtac
  | @cecurry => idtac
  | @cany => idtac
  | @cany2 => idtac
  | @cfst => idtac
  | @csnd => idtac
  | @cpair => idtac
  | @sfcompose => idtac
  | _ => unfold h
  end.
Ltac unfold_head_nocomb _unfold_func_instance e :=
  lazymatch e with
  | ?h _ => unfold_head_nocomb _unfold_func_instance h
  | ?h => (do 1 _unfold_func_instance h)
  end.
Tactic Notation "unfold_func_main" tactic(_unfold_func_instance) :=
  try lazymatch goal with
  | |- so_one_productive ?R ?t =>
    unfold_head_nocomb (_unfold_func_instance) t
  | |- so_productive ?R1 ?R2 ?Q ?t =>
    unfold_head_nocomb (_unfold_func_instance) t
  (* | |- so_one_productiveI ?R ?t =>
    unfold_head_nocomb (_unfold_func_instance) t *)
  | |- so_productiveI ?R1 ?R2 ?Q ?t =>
    unfold_head_nocomb (_unfold_func_instance) t
  | |- productive ?R ?t =>
    unfold_head_nocomb (_unfold_func_instance) t
  | |- ?t _ = _ =>
    unfold_head_nocomb (_unfold_func_instance) t
  end.
Tactic Notation "unfold_func" :=
  (unfold_func_main (fun x => do 1 (unfold_func_instance x))).

Ltac inv_some_once :=
  lazymatch goal with
  | H : Some _ = None |- _ =>
    inv H
  | H : Some _ = Some _ |- _ =>
    inv H
  | H : None = Some _ |- _ =>
    inv H
  | H : None = None |- _ =>
    clear H
  end.
Ltac inv_some :=
  repeat inv_some_once.

Ltac try_mon_pre :=
  apply op_monotone'_then_op_monotone; ii; inv_some.
Tactic Notation "try_mon" tactic(t) :=
  try_mon_pre; split; try solve [ss; (do 1 t)]; i; inv_some; ss; try solve [(do 1 t)].
Tactic Notation "try_mon" :=
  try_mon (do 1 dnia).

Tactic Notation "solve_mon" tactic(t) :=
  lazymatch goal with
  | |- op_monotone _ =>
    try apply consume_monotone;
    try apply produce_monotone;
    try apply produce0_monotone;
    try apply produce1_monotone;
    try (try_mon (do 1 t))
  end.
Tactic Notation "solve_mon" :=
  lazymatch goal with
  | |- op_monotone _ =>
    try apply consume_monotone;
    try apply produce_monotone;
    try apply produce0_monotone;
    try apply produce1_monotone;
    try try_mon
  end.

(* v needs thorough investigation *)
Tactic Notation "change_G2H" tactic(t) :=
  repeat (apply caseP_GH2_at);
  (eapply uniformP_GH_at; try (solve_mon (do 1 (t)))).
Tactic Notation "change_H2G" tactic(t) :=
  (eapply uniformP_HG_at; try (solve_mon (do 1 (t)))).
Tactic Notation "change_G2H" :=
  repeat (apply caseP_GH2_at);
  (eapply uniformP_GH_at; try solve_mon).
Tactic Notation "change_H2G" :=
  (eapply uniformP_HG_at; try solve_mon).
Tactic Notation "change_trivial" :=
  apply rel_imply_Reflexive.

(* Init Tactic *)
Tactic Notation "destruct_dep_in_func" :=
  match goal with
  | |- productive _ (match ?x as _ return _ with _ => _ end) =>
    destruct x
  end.
Tactic Notation "foinit_pre" tactic(_unfold_func) :=
  autounfold with cocounfold;
  try match goal with
  |- productive (uniformP _) _ =>
    eapply uniformP_GH; try solve_mon
  end;
  try (
    (do 1 _unfold_func); counfold;
    (repeat (do 1 destruct_dep_in_func));
    unshelve eapply productive_inclusion'; shelve_unifiable;
    try eapply rel_imply_Reflexive
  ).
Tactic Notation "foinit_pre" :=
  (foinit_pre (do 1 unfold_func)).

Tactic Notation "foinit_main" tactic(_unfold_func) tactic(_fo_crunch_step) :=
  once ((foinit_pre (do 1 _unfold_func)); once try (fo_crunch_main (do 1 _fo_crunch_step))).
Tactic Notation "foinit" := foinit_main (do 1 unfold_func) (do 1 fo_crunch_step).

Ltac unfold_all_pre :=
  autounfold with cocounfold_lib in *.
Ltac unfold_all :=
  simpl in * ; counfolds; unfold_all_pre.

Ltac specialize_funeq :=
  repeat lazymatch goal with H : ?f = _ |- _ => (
      match type of f with
      | forall a : Empty_set, _ => clear H; ss
      | forall a : unit, _ => epose proof (equal_f_dep H tt); clear H; ss
      | forall a : bool, _ => epose proof (equal_f_dep H true); epose proof (equal_f_dep H false); clear H; ss
    end)
  end.

Ltac destruct_sigT :=
  let aa := fresh "aa" in
  repeat (ss; lazymatch goal with a : sigT _ |- _ => destruct a as [aa]; try (
    match type of a with
    | Empty_set => destruct aa
    end)
  end); ss.
Ltac destruct_unit :=
  repeat match goal with
  | d: Empty_set |- _ => destruct d
  | d: unit |- _ => destruct d
  | d: _ + Empty_set |- _ => destruct d
  | d: Empty_set + _ |- _ => destruct d
  end.
Ltac destruct_bool :=
  repeat match goal with
  | d: bool |- _ => destruct d
  end.
Ltac destruct_types :=
  destruct_sigT; destruct_unit; destruct_bool.

Ltac btp := (* bool to Prop, to help nia *)
  repeat lazymatch goal with
    | H : (_ <=? _) = true |- _ =>
      apply Nat.leb_le in H
    | H : (_ <=? _) = false |- _ =>
      apply Nat.leb_nle in H
    | H : (_ <? _) = true |- _ =>
      apply Nat.ltb_lt in H
    | H : (_ <? _) = false |- _ =>
      apply Nat.ltb_nlt in H
  end.

Ltac specialize_types :=
  repeat multimatch goal with
  | d: (forall _: ?T, _) |- _ =>
    match T with
    | Empty_set => try clear d
    | unit => try specialize (d tt)
    (* | { _ : unit & unit } => try specialize (d (existT _ tt tt))
    | { _ : unit & { _ : unit & unit } } => try specialize (d (existT _ tt (existT _ tt tt))) *)
    | bool => try (pose proof (d true); specialize (d false))
    (* | (?T1+?T2)%type => try (pose proof (forall_distr1 d); pose proof (forall_distr2 d); clear d) *)
    (* | { _ : bool & unit } => try (pose proof (d (existT _ true tt)); specialize (d (existT _ false tt)))
    | { _ : bool & { _ : unit & unit } } => try (pose proof (d (existT _ true (existT _ tt tt))); specialize (d (existT _ false (existT _ tt tt)))) *)
    | { _ : unit & _ } => try (pose proof (forall_distr0 d); clear d)
    | { _ : bool & _ } => try (pose proof (forall_distr1 d); pose proof (forall_distr2 d); clear d)
    end
  end.

(* Crunch Tactic *)
Tactic Notation "so_crunch_step_main" tactic(_fo_crunch_step) :=
  lazymatch goal with
  | |- so_productive _ _ _ (sfself) =>
    (eapply so_productive_inclusion_at; [eapply so_productive_self | change_G2H | eapply rel_imply_Reflexive]) +
      eapply so_productive_self
  | |- so_productive _ _ _ (sfindep _) =>
    try (
      (eapply so_productive_independent_false + eapply so_productive_independent);
      try (fo_crunch_main (do 1 _fo_crunch_step)); try coprd
    )
  | |- so_productive _ _ _ (sfcompose _ _) =>
     eapply so_productive_composition
  | |- so_productive _ _ _ (sfpair _ _) =>
    eapply so_productive_fpair
  | |- so_productive _ _ _ (sfproduct _ _) =>
    eapply so_productive_fproduct
  | |- so_productive _ _ _ (sfcopair _ _) =>
    eapply so_productive_fcopair
  | |- so_productive _ _ _ (sfcoproduct _ _) =>
    eapply so_productive_fcoproduct
  | |- so_productive _ _ _ (sfecurry _) =>
    eapply so_productive_fecurry
  | |- so_productive _ _ _ (sfgecurry _) =>
    eapply so_productive_fgecurry
  | |- so_productive _ _ _ (sfnswap _) =>
    eapply so_productive_fnswap; i; des_ifs; [|eapply so_productive_inclusion']
  | |- so_productive _ _ _ (sfnif _ _ _) =>
    eapply so_productive_fnif
  | |- so_productive _ _ _ (sfite _ _ _) =>
    eapply so_productive_sfite;
      try (fo_crunch_main (do 1 _fo_crunch_step)); try coprd
  | |- so_productive _ _ _ (sfemap _ _) =>
    eapply so_productive_femap
  | |- so_productive _ _ _ (sflmap _) =>
    eapply so_productive_flmap
  | |- so_productive _ _ _ (sfmap _ _ _) =>
    eapply so_productive_fmap
end.
Ltac so_crunch_step := so_crunch_step_main (do 1 fo_crunch_step).

Tactic Notation "so_crunch_main" tactic(_so_crunch_step) :=
  repeat _so_crunch_step.
Tactic Notation "so_crunch" := so_crunch_main (do 1 so_crunch_step).

Ltac pi_refl := match goal with |- ?R =R> _ _ => instantiate (1:= fun _ => R) end; ss.
Tactic Notation "sopi_crunch_step_main" tactic(_fo_crunch_step) :=
  lazymatch goal with
  | |- so_productivepI ?R _ _ (spifself ?j) => eapply (so_productivepI_self R j); pi_refl
  | |- so_productivepI _ _ _ (spifindep _) =>
    try (
      (eapply so_productivepI_independent_false + eapply so_productivepI_independent);
      try (fo_crunch_main (do 1 _fo_crunch_step)); try coprd
    )
  | |- so_productivepI _ _ _ (spifcompose _ _) =>
     eapply so_productivepI_composition; i; [| | eapply rel_imply_Reflexive | eapply rel_imply_Reflexive]
  | |- so_productivepI _ _ _ (spifpair _ _) =>
    eapply so_productivepI_fpair; i; [| | eapply rel_imply_Reflexive]
  | |- so_productivepI _ _ _ (sfproduct _ _) =>
    eapply so_productivepI_fproduct; i; [| | eapply rel_imply_Reflexive]
  | |- so_productivepI _ _ _ (spifcopair _ _) =>
    eapply so_productivepI_fcopair; i; [| | eapply rel_imply_Reflexive]
  | |- so_productivepI _ _ _ (spifcoproduct _ _) =>
    eapply so_productive_fcoproduct
  | |- so_productivepI _ _ _ (spifemap _ _) =>
    eapply so_productivepI_femap; i; [| pi_refl]
  | |- so_productivepI _ _ _ (spiflmap _) =>
    eapply so_productivepI_flmap; i; [| pi_refl]
  | |- so_productivepI _ _ _ (spifmap _ _ _) =>
    eapply so_productivepI_fmap; i; [| pi_refl]
end.
Ltac sopi_crunch_step := sopi_crunch_step_main (do 1 fo_crunch_step).

Tactic Notation "sopi_crunch_main" tactic(_sopi_crunch_step) :=
  repeat _sopi_crunch_step.
Tactic Notation "sopi_crunch" := sopi_crunch_main (do 1 sopi_crunch_step).

Tactic Notation "solve_weakly_asymptotically_stabilizes_trivial" :=
  solve [ii; right; i; eauto]. (* can omit due to trivialP_weakly_asymptotically_stabilizes? *)
Tactic Notation "solve_weakly_asymptotically_stabilizes" tactic(t) :=
  lazymatch goal with
  | |- weakly_asymptotically_stabilizes _ =>
    try solve_weakly_asymptotically_stabilizes_trivial;
    try apply trivialP_weakly_asymptotically_stabilizes;
    try apply asymptotically_stabilizes_then_weakly_asymptotically_stabilizes;
    try solve [apply findim_asymptotically_stabilizes; apply finiteness];
    repeat apply caseP_asymptotically_stabilizes;
    repeat apply caseP_G_asymptotically_stabilizes;
    try (apply uniformP_G_asymptotically_stabilizes; (solve_mon (do 1 t)));
    try (apply uniformP_asymptotically_stabilizes; (solve_mon (do 1 t)))
  end.
Tactic Notation "solve_weakly_asymptotically_stabilizes" :=
  solve_weakly_asymptotically_stabilizes (do 1 dnia).

Tactic Notation "soauto_pre" tactic(_t) :=
  lazymatch goal with
  | |- _ ?t = ?t =>
    try (unfold_head t);
    match goal with
    | |- _ = cfixpoint_so ?F ?R ?d =>
      apply (so_fixpoint_sound F R d)
    | |- _ = cfixpoint_soi ?F ?R ?d =>
      apply (soi_fixpoint_sound F R d)
    end
  | |- productive ?f ?t =>
    try (unfold_head t);
    match goal with
    | |- productive _ (cfixpoint_so ?F ?R ?d) =>
      apply (so_fixpoint_productive F R d); try (solve_weakly_asymptotically_stabilizes (do 1 _t))
    | |- productive _ (cfixpoint_soi ?F ?R ?d ?j) =>
      eapply (soi_fixpoint_productive F R _ d); i; try (solve_weakly_asymptotically_stabilizes (do 1 _t))
    end
  | |- forall _, productive _ _ =>
    i;
    match goal with
    | |- productive ?f ?t =>
    try (unfold_head t)
    end;
    match goal with
    | |- productive _ (cfixpoint_soi ?F ?R ?d ?j) =>
      eapply (soi_fixpoint_productive F R _ d); i; try (solve_weakly_asymptotically_stabilizes (do 1 _t))
    end
  end.
Tactic Notation "soauto_pre" :=
  soauto_pre (do 1 dnia).

Tactic Notation "soinit_main" tactic(_unfold_func) tactic(_so_crunch_step) tactic(t) :=
  try (eapply so_productive_inclusion_at;
  [| change_trivial
  | (change_G2H (do 1 t))]);
  (do 1 _unfold_func); counfold; unshelve eapply so_productive_inclusion'; shelve_unifiable;
  try (so_crunch_main (do 1 _so_crunch_step)).
Tactic Notation "soinit" tactic(t) := soinit_main (do 1 unfold_func) (do 1 so_crunch_step) (do 1 t).
Tactic Notation "soinit" := soinit (do 1 dnia).

Tactic Notation "sopiinit_main" tactic(_sopi_crunch_step) tactic(t) :=
  eapply so_productivepI_to_so_productiveI; i; des_ifs;
  (eapply so_productivepI_inclusion_two_Rsat;
  [(change_G2H (do 1 t))
  | eapply so_productivepI_inclusion_two';
    try (sopi_crunch_main (do 1 _sopi_crunch_step)); ss;
    try (sopi_crunch_main (do 1 _sopi_crunch_step)) ]).

Tactic Notation "sopiinit" tactic (t) :=
  sopiinit_main (do 1 t) (do 1 sopi_crunch_step).
Tactic Notation "sopiinit" :=
  sopiinit (do 1 dnia).

Tactic Notation "soauto" tactic(t) :=
  once ((soauto_pre (do 1 t)); coprd 5).
Tactic Notation "soauto" :=
  once (soauto_pre; coprd 5).

Tactic Notation "captureR" ident(Hname) :=
  match type of Hname with
  | productive ?R _ =>
    exact R
  end.
Ltac deal :=
  unfold_func; counfold; fo_crunch.
Ltac deal1 :=
  eapply productive_inclusion; [deal | reflexivity].
Ltac deal0 l := let H := fresh "__PROD" in
  eassert (productive _ l) as __PROD by deal; captureR __PROD.

Ltac apply_srwf_fixpoint_sound_pre :=
  eapply (srwf_fixpoint_sound_pre); [coprd|];
  eapply _sacc_cmp; [|coprd].
Ltac srwfinit :=
  (try match goal with
  | |- _ ?x = ?x =>
    apply srwf_fixpoint_sound; coprd
  end);
  i;
  match goal with
  | |- ?c1 ?a = ?c2 ?a => (match type of c1 with
    | <[ ?A [|->>] ?C ]> => eapply (@NonDgnFunCTT_dimeq A C); i
    end)
  | |- _ => eapply full_eq_upto_unif
  end;
  apply_srwf_fixpoint_sound_pre.


(* Spell and Charm *)
Ltac rewrite_is_effective_hyp_step :=
  match goal with
  | H : is_effective ?l |- _ =>
      rewrite_is_effective in H; simpl in *; repeat desbutor1; subst
  end.
Ltac rewrite_is_effective_hyp := repeat rewrite_is_effective_hyp_step.
Ltac remove_deadend_step := let l' := fresh "l'" in
  match goal with
  | H : (match ?l with | Some _ => _ | None => False end) |- _ =>
    first [is_var l; destruct l; ss | remember l as l'; destruct l'; ss]
  | H : (match ?l with | O => None | S _ => Some _ end) = None |- _ =>
    first [is_var l; destruct l; inv_some | remember l as l'; destruct l'; inv_some]
  | H : (match ?l with | O => None | S _ => Some _ end) = Some _ |- _ =>
    first [is_var l; destruct l; inv_some | remember l as l'; destruct l'; inv_some]
  end.
Ltac remove_deadend := repeat remove_deadend_step.
Tactic Notation "clear_trivials" :=
  repeat match goal with
  | d: True |- _ => try clear d
  | d: None = None |- _ => try clear d
  | d: tt = tt |- _ => try clear d
  | d: true = true |- _ => try clear d
  | d: false = false |- _ => try clear d
  | d: 0 < S _ |- _ => try clear d
  | d: S _ > 0 |- _ => try clear d
  end.
Ltac treat_produce1 := let a := fresh "a" in let Heqa := fresh "Heqa" in
  match goal with
  | H : ?x > 0, H1 : (if match ?x with | 0 => false | S _ => true end then Some _ else None) = Some _ |- _ =>
    remember x as a eqn: Heqa; destruct a; inv_some
  | H : 0 < ?x, H1 : (if match ?x with | 0 => false | S _ => true end then Some _ else None) = Some _ |- _ =>
    remember x as a eqn: Heqa; destruct a; inv_some
  end.
Ltac magica_step := let a := fresh "a" in let Heqa := fresh "Heqa" in
  match goal with
  | H : ?x = ?y, H' : ?y = Some _ |- _ =>
    remember y as a eqn: Heqa; destruct a; inv_some
  | H : ?x = ?y, H' : ?y = None |- _ =>
    remember y as a eqn: Heqa; destruct a; inv_some
  | H : ?y = ?x, H' : ?y = Some _ |- _ =>
    remember y as a eqn: Heqa; destruct a; inv_some
  | H : ?y = ?x, H' : ?y = None |- _ =>
    remember y as a eqn: Heqa; destruct a; inv_some
  | H : ?x = ?y, H' : Some _ = ?y |- _ =>
    remember y as a eqn: Heqa; destruct a; inv_some
  | H : ?x = ?y, H' : None = ?y |- _ =>
    remember y as a eqn: Heqa; destruct a; inv_some
  | H : ?y = ?x, H' : Some _ = ?y |- _ =>
    remember y as a eqn: Heqa; destruct a; inv_some
  | H : ?y = ?x, H' : None = ?y |- _ =>
    remember y as a eqn: Heqa; destruct a; inv_some
  end.
Ltac magica := repeat magica_step.
Ltac rewrite_lord_some_step :=
  match goal with
  | H : Some _ <l= _ |- _ =>
      rewrite_lord in H; simpl in *;
      repeat (specialize_types; simpl in *)
  | H : _ <l= ?x |- _ =>
      match type of x with
      | nat => rewrite_lord in H; simpl in *
      end
  | H : ~ _ <l= ?x |- _ =>
      match type of x with
      | nat => unfold lord in H; simpl in *
      end
  | |- Some _ <l= _ =>
      rewrite_lord; simpl in *; i; destruct_unit
  | |- level_each _ <l= _ =>
      rewrite_lord; simpl in *; i; destruct_unit
  | |- _ <l= ?x =>
      match type of x with
      | nat => rewrite_lord; simpl in *
      end
  end.
Ltac rewrite_lord_some := repeat rewrite_lord_some_step.
Ltac subst_answer_step :=
  match goal with
  | H : ?x = Some _ |- ?x <l= _ =>
      rewrite H; rewrite_lord; simpl in *; i
  | H : Some _ = ?x |- ?x <l= _ =>
      rewrite <- H; rewrite_lord; simpl in *; i
  | H : ?x = None |- ?x <l= _ =>
      rewrite H; solve [ss]
  | H : None = ?x |- ?x <l= _ =>
      rewrite <- H; solve [ss]
  | H : ?x = level_each _ |- ?x <l= _ =>
      rewrite H; rewrite_lord; simpl in *; i
  | H : level_each _ = ?x |- ?x <l= _ =>
      rewrite <- H; rewrite_lord; simpl in *; i
  | H : ?x = Some _, H1 : ?x <l= _ |- _ =>
      rewrite H in H1; rewrite_lord in H1; simpl in *;
      repeat (specialize_types; simpl in *)
  | H : Some _ = ?x, H1 : ?x <l= _ |- _ =>
      rewrite <- H in H1; rewrite_lord in H1; simpl in *;
      repeat (specialize_types; simpl in *)
  | H : ?x = None, H1 : ?x <l= _ |- _ =>
      rewrite H in H1; rewrite_lord in H1; simpl in *
  | H : None = ?x, H1 : ?x <l= _ |- _ =>
      rewrite <- H in H1; rewrite_lord in H1; simpl in *
  | H : ?x = level_each _, H1 : ?x <l= _ |- _ =>
      rewrite H in H1; rewrite_lord in H1; simpl in *;
      repeat (specialize_types; simpl in *)
  | H : level_each _ = ?x, H1 : ?x <l= _ |- _ =>
      rewrite <- H in H1; rewrite_lord in H1; simpl in *;
      repeat (specialize_types; simpl in *)
  end.
Ltac subst_answer := repeat subst_answer_step.
Tactic Notation "spell" tactic(t) :=
  repeat (
    repeat desbutor1; subst;
    remove_deadend; try treat_produce1;
    rewrite_is_effective_hyp; inv_some;
    magica; rewrite_lord_some; subst_answer;
    i; destruct_unit; specialize_types; specialize_funeq; simpl in *;
    btp; try (do 1 t)
  ).
Tactic Notation "spell" :=
  repeat (
    repeat desbutor1; subst;
    remove_deadend; try treat_produce1;
    rewrite_is_effective_hyp; inv_some;
    magica; rewrite_lord_some; subst_answer;
    i; destruct_unit; specialize_types; specialize_funeq; simpl in *;
    btp; try dnia
  ).
Tactic Notation "deslevel" :=
  match goal with
  | |- (match (if ?a then _ else _) as _ return _ with | cttLeaf _ => _ | cttNode _ _ _ => _ end) _ _ =>
    destruct a; simpl in *
  end.
Tactic Notation "deslevel" ident(H) :=
  match type of H with
  | (match (if ?a then _ else _) as _ return _ with | cttLeaf _ => _ | cttNode _ _ _ => _ end) _ =>
    destruct a; simpl in *
  end.
Tactic Notation "desdim" :=
  match goal with
  | |- _ ?x <l= _ =>
    destruct x; simpl in *
  end.

Ltac descharm :=
  match goal with
  | |- _ ?x <l= _ =>
    progress (desdim)
  | H : _ \/ _ |- _ =>
    destruct H
  | H : (match (if ?a then _ else _) as _ return _ with | cttLeaf _ => _ | cttNode _ _ _ => _ end) _ |- _ =>
    deslevel H
  | a : sigT _ |- _ =>
    let aa := fresh "aa" in let aaa := fresh "aaa" in destruct a as [aa aaa];
    destruct_unit
  | |- (match (if ?a then _ else _) as _ return _ with | cttLeaf _ => _ | cttNode _ _ _ => _ end) _ _ =>
    deslevel
  | H : context[ match ?x with _ => _ end ] |- _ =>
    des_if in H
  | |- _ <l= _ =>
    rewrite_lord; simpl in *
  | |- context[ match ?x with _ => _ end ] =>
    match (type of x) with
    | { _ } + { _ } => destruct x; clarify
    | _ => let Heq := fresh "Heq" in destruct x as [] eqn: Heq; clarify
    end; i
  end.
Tactic Notation "charm_step" tactic(t) :=
  descharm; (spell (do 1 t)).
Tactic Notation "charm_step" :=
  descharm; spell.
Tactic Notation "charm" tactic(t) int_or_var(n) := do n try (charm_step (do 1 t)).
Tactic Notation "charm" int_or_var(n) := do n try charm_step.
Ltac precharm :=
  unfold_all; repeat (i; splits); clear_trivials; unfold level_A in *.
Tactic Notation "solve_charm" tactic(t) int_or_var(n) :=
  precharm;
  (spell (do 1 t));
  (charm (do 1 t) n).
Tactic Notation "solve_charm" int_or_var(n) :=
  precharm;
  spell;
  (charm n).
Tactic Notation "solve_charm" tactic(t) :=
  precharm;
  (spell (do 1 t));
  (charm (do 1 t) 25).
Tactic Notation "solve_charm" :=
  precharm;
  spell;
  charm 25.

Tactic Notation "foinit_charm_main" tactic(_unfold_func) tactic(_fo_crunch_step) tactic(t) int_or_var(n) :=
  try fixtac; try (foinit_main (do 1 _unfold_func) (do 1 _fo_crunch_step));
  (solve_charm (do 1 t) n).
Tactic Notation "foinit_charm_main" tactic(_unfold_func) tactic(_fo_crunch_step) int_or_var(n) :=
  try fixtac; try (foinit_main (do 1 _unfold_func) (do 1 _fo_crunch_step));
  (solve_charm (do 1 dnia) n).
Tactic Notation "foinit_charm_main" tactic(_unfold_func) tactic(_fo_crunch_step) tactic(t) :=
  try fixtac; try (foinit_main (do 1 _unfold_func) (do 1 _fo_crunch_step));
  (solve_charm (do 1 t)).
Tactic Notation "foinit_charm_main" tactic(_unfold_func) tactic(_fo_crunch_step) :=
  try fixtac; try (foinit_main (do 1 _unfold_func) (do 1 _fo_crunch_step));
  (solve_charm (do 1 dnia)).
Tactic Notation "foinit_charm" tactic(t) :=
  foinit_charm_main (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 t).
Tactic Notation "foinit_charm" :=
  foinit_charm (do 1 dnia).
Tactic Notation "soinit_charm_main" tactic(_unfold_func) tactic(_so_crunch_step) tactic(t) int_or_var(n) :=
  (soinit_main (do 1 _unfold_func) (do 1 so_crunch_step) (do 1 t));
  (solve_charm (do 1 t) n).
Tactic Notation "soinit_charm_main" tactic(_unfold_func) tactic(_so_crunch_step) int_or_var(n) :=
  (soinit_main (do 1 _unfold_func) (do 1 so_crunch_step) (do 1 dnia));
  (solve_charm (do 1 dnia) n).
Tactic Notation "soinit_charm_main" tactic(_unfold_func) tactic(_so_crunch_step) tactic(t) :=
  (soinit_main (do 1 _unfold_func) (do 1 so_crunch_step) (do 1 t));
  (solve_charm (do 1 t)).
Tactic Notation "soinit_charm_main" tactic(_unfold_func) tactic(_so_crunch_step) :=
  (soinit_main (do 1 _unfold_func) (do 1 so_crunch_step) (do 1 dnia));
  (solve_charm (do 1 dnia)).
Tactic Notation "soinit_charm" tactic(t) :=
  soinit_charm_main (do 1 unfold_func) (do 1 so_crunch_step) (do 1 t).
Tactic Notation "soinit_charm" :=
  soinit_charm (do 1 dnia).
Tactic Notation "sopiinit_charm_main" tactic(_sopi_crunch_step) tactic(t) int_or_var(n) :=
  (sopiinit_main (do 1 _sopi_crunch_step) (do 1 t));
  (solve_charm (do 1 t) n).
Tactic Notation "sopiinit_charm_main" tactic(_sopi_crunch_step) int_or_var(n) :=
  (sopiinit_main (do 1 _sopi_crunch_step) (do 1 dnia));
  (solve_charm (do 1 dnia) n).
Tactic Notation "sopiinit_charm_main" tactic(_sopi_crunch_step) tactic(t) :=
  (sopiinit_main (do 1 _sopi_crunch_step) (do 1 t));
  (solve_charm (do 1 t)).
Tactic Notation "sopiinit_charm_main" tactic(_sopi_crunch_step) :=
  (sopiinit_main (do 1 _sopi_crunch_step) (do 1 dnia));
  (solve_charm (do 1 dnia)).
Tactic Notation "sopiinit_charm" tactic(t) :=
  sopiinit_charm_main (do 1 sopi_crunch_step) (do 1 t).
Tactic Notation "sopiinit_charm" :=
  sopiinit_charm (do 1 dnia).
Tactic Notation "srwfinit_charm_main" tactic(t) int_or_var(n) :=
  srwfinit; (solve_charm (do 1 t) n).
Tactic Notation "srwfinit_charm_main" int_or_var(n) :=
  srwfinit_charm_main (do 1 dnia) n.
Tactic Notation "srwfinit_charm_main" tactic(t) :=
  srwfinit; (solve_charm (do 1 t)).
Tactic Notation "srwfinit_charm_main" :=
  srwfinit_charm_main (do 1 dnia).
Tactic Notation "srwfinit_charm" tactic(t) :=
  srwfinit_charm_main (do 1 t).
Tactic Notation "srwfinit_charm" :=
  srwfinit_charm (do 1 dnia).

(* init_charm *)
Tactic Notation "init_charm_main" tactic(_unfold_func) tactic(_fo_crunch_step) tactic(_so_crunch_step) tactic(_sopi_crunch_step) tactic(t) int_or_var(n) :=
  lazymatch goal with
  | |- so_one_productive ?R ?F =>
    soinit_charm_main (do 1 _unfold_func) (do 1 _so_crunch_step) (do 1 t) n
  | |- so_productive ?R1 ?R2 ?Q ?F =>
    soinit_charm_main (do 1 _unfold_func) (do 1 _so_crunch_step) (do 1 t) n
  | |- so_one_productiveI ?R ?F =>
    sopiinit_charm_main (do 1 _sopi_crunch_step) (do 1 t) n
  | |- so_productiveI ?R1 ?R2 ?Q ?F =>
    sopiinit_charm_main (do 1 _sopi_crunch_step) (do 1 t) n
  | |- _ =>
    (srwfinit_charm_main (do 1 t) n) +
    (foinit_charm_main (do 1 _unfold_func) (do 1 _fo_crunch_step) (do 1 t) n)
  end.
Tactic Notation "init_charm_main" tactic(_unfold_func) tactic(_fo_crunch_step) tactic(_so_crunch_step) tactic(_sopi_crunch_step) tactic(t) :=
  lazymatch goal with
  | |- so_one_productive ?R ?F =>
    soinit_charm_main (do 1 _unfold_func) (do 1 _so_crunch_step) (do 1 t)
  | |- so_productive ?R1 ?R2 ?Q ?F =>
    soinit_charm_main (do 1 _unfold_func) (do 1 _so_crunch_step) (do 1 t)
  | |- so_one_productiveI ?R ?F =>
    sopiinit_charm_main (do 1 _sopi_crunch_step) (do 1 t)
  | |- so_productiveI ?R1 ?R2 ?Q ?F =>
    sopiinit_charm_main (do 1 _sopi_crunch_step) (do 1 t)
  | |- _ =>
    (srwfinit_charm_main (do 1 t)) +
    (foinit_charm_main (do 1 _unfold_func) (do 1 _fo_crunch_step) (do 1 t))
  end.
Tactic Notation "init_charm_main" tactic(_unfold_func) tactic(_fo_crunch_step) tactic(_so_crunch_step) tactic(_sopi_crunch_step) int_or_var(n) :=
  init_charm_main (do 1 _unfold_func) (do 1 _fo_crunch_step) (do 1 _so_crunch_step) (do 1 _sopi_crunch_step) (do 1 dnia) n.
Tactic Notation "init_charm_main" tactic(_unfold_func) tactic(_fo_crunch_step) tactic(_so_crunch_step) tactic(_sopi_crunch_step) :=
  init_charm_main (do 1 _unfold_func) (do 1 _fo_crunch_step) (do 1 _so_crunch_step) (do 1 _sopi_crunch_step) (do 1 dnia).

Tactic Notation "init_charm" tactic(t) int_or_var(n) :=
  init_charm_main (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) (do 1 t) n.
Tactic Notation "init_charm" tactic(t) :=
  init_charm_main (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) (do 1 t).
Tactic Notation "init_charm" int_or_var(n) :=
  init_charm_main (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) n.
Tactic Notation "init_charm" :=
  init_charm_main (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step).

(* coauto : magic tactic to solve productivity / cfixpoint lemma *)
(* now, coauto = codefault + coequiv + cobsm + counwinds + soauto + init_charm *)

Tactic Notation "coauto_main" tactic(_build_cstrType) tactic(_destruct_cstrType) tactic(_unfold_func) tactic(_fo_crunch_step) tactic(_so_crunch_step) tactic(_sopi_crunch_step) tactic(_auto) tactic(t) int_or_var(n) :=
  lazymatch goal with
  | |- cttType _ =>
    try solve [codefault_main (do 1 _build_cstrType) (do 1 _destruct_cstrType)]
  | |- cFun _ _ =>
    try solve [ii; codefault_main (do 1 _build_cstrType) (do 1 _destruct_cstrType)]
  | |- cFunI _ _ =>
    try solve [ii; codefault_main (do 1 _build_cstrType) (do 1 _destruct_cstrType)]
  | |- _ =>
    match goal with
    | |- context [eq_upto] =>
      once (coequiv_main (do 1 _auto))
    | |- context [eq] =>
      once (cobsm_main (do 1 _auto))
    | |- context [eq] =>
      once (try solve [counwinds]); once (try solve [ss; counwinds]);
      once (solve [match goal with | |- ?lhs = ?rhs => (unfold_head lhs; unfold_head rhs) end; counwinds])
    | |- _ =>
      once (solve [(soauto (do 1 t))])
    | |- _ =>
      try (init_charm_main (do 1 _unfold_func) (do 1 _fo_crunch_step) (do 1 _so_crunch_step) (do 1 _sopi_crunch_step) (do 1 t) n)
    end
  end.
Tactic Notation "coauto_main" tactic(_build_cstrType) tactic(_destruct_cstrType) tactic(_unfold_func) tactic(_fo_crunch_step) tactic(_so_crunch_step) tactic(_sopi_crunch_step) tactic(_auto) tactic(t) :=
  lazymatch goal with
  | |- cttType _ =>
    try solve [codefault_main (do 1 _build_cstrType) (do 1 _destruct_cstrType)]
  | |- cFun _ _ =>
    try solve [ii; codefault_main (do 1 _build_cstrType) (do 1 _destruct_cstrType)]
  | |- cFunI _ _ =>
    try solve [ii; codefault_main (do 1 _build_cstrType) (do 1 _destruct_cstrType)]
  | |- _ =>
    match goal with
    | |- context [eq_upto] =>
      once (coequiv_main (do 1 _auto))
    | |- context [eq] =>
      once (cobsm_main (do 1 _auto))
    | |- context [eq] =>
      once (try solve [counwinds]); once (try solve [ss; counwinds]);
      once (solve [match goal with | |- ?lhs = ?rhs => (unfold_head lhs; unfold_head rhs) end; counwinds])
    | |- _ =>
      once (solve [(soauto (do 1 t))])
    | |- _ =>
      try (init_charm_main (do 1 _unfold_func) (do 1 _fo_crunch_step) (do 1 _so_crunch_step) (do 1 _sopi_crunch_step) (do 1 t))
    end
  end.
Tactic Notation "coauto_main" tactic(_build_cstrType) tactic(_destruct_cstrType) tactic(_unfold_func) tactic(_fo_crunch_step) tactic(_so_crunch_step) tactic(_sopi_crunch_step) tactic(_auto) int_or_var(n) :=
  lazymatch goal with
  | |- cttType _ =>
    try solve [codefault_main (do 1 _build_cstrType) (do 1 _destruct_cstrType)]
  | |- cFun _ _ =>
    try solve [ii; codefault_main (do 1 _build_cstrType) (do 1 _destruct_cstrType)]
  | |- cFunI _ _ =>
    try solve [ii; codefault_main (do 1 _build_cstrType) (do 1 _destruct_cstrType)]
  | |- _ =>
    match goal with
    | |- context [eq_upto] =>
      once (coequiv_main (do 1 _auto))
    | |- context [eq] =>
      once (cobsm_main (do 1 _auto))
    | |- context [eq] =>
      once (try solve [counwinds]); once (try solve [ss; counwinds]);
      once (solve [match goal with | |- ?lhs = ?rhs => (unfold_head lhs; unfold_head rhs) end; counwinds])
    | |- _ =>
      once (solve [soauto])
    | |- _ =>
      try (init_charm_main (do 1 _unfold_func) (do 1 _fo_crunch_step) (do 1 _so_crunch_step) (do 1 _sopi_crunch_step) n)
    end
  end.
Tactic Notation "coauto_main" tactic(_build_cstrType) tactic(_destruct_cstrType) tactic(_unfold_func) tactic(_fo_crunch_step) tactic(_so_crunch_step) tactic(_sopi_crunch_step) tactic(_auto) :=
  lazymatch goal with
  | |- cttType _ =>
    try solve [codefault_main (do 1 _build_cstrType) (do 1 _destruct_cstrType)]
  | |- cFun _ _ =>
    try solve [ii; codefault_main (do 1 _build_cstrType) (do 1 _destruct_cstrType)]
  | |- cFunI _ _ =>
    try solve [ii; codefault_main (do 1 _build_cstrType) (do 1 _destruct_cstrType)]
  | |- _ =>
    match goal with
    | |- context [eq_upto] =>
      once (coequiv_main (do 1 _auto))
    | |- context [eq] =>
      once (cobsm_main (do 1 _auto))
    | |- context [eq] =>
      once (try solve [counwinds]); once (try solve [ss; counwinds]);
      once (solve [match goal with | |- ?lhs = ?rhs => (unfold_head lhs; unfold_head rhs) end; counwinds])
    | |- _ =>
      once (solve [soauto])
    | |- _ =>
      try (init_charm_main (do 1 _unfold_func) (do 1 _fo_crunch_step) (do 1 _so_crunch_step) (do 1 _sopi_crunch_step))
    end
  end.

Ltac auto_rel := eauto.

Tactic Notation "coauto" tactic(t) int_or_var(n) :=
  coauto_main (do 1 build_cttType) (do 1 destruct_cttType) (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) (do 1 auto_rel) (do 1 t) n.
Tactic Notation "coauto" tactic(t) :=
  coauto_main (do 1 build_cttType) (do 1 destruct_cttType) (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) (do 1 auto_rel) (do 1 t).
Tactic Notation "coauto" int_or_var(n) :=
  coauto_main (do 1 build_cttType) (do 1 destruct_cttType) (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) (do 1 auto_rel) n.
Tactic Notation "coauto" :=
  coauto_main (do 1 build_cttType) (do 1 destruct_cttType) (do 1 unfold_func) (do 1 fo_crunch_step) (do 1 so_crunch_step) (do 1 sopi_crunch_step) (do 1 auto_rel).

(* Only for debugging for users : do not leave this tactic in final modules. *)
Tactic Notation "magic" :=
  timeout 3 coauto.