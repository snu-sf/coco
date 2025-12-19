Require Import l0all ctt productivity prime_mover stt cfixpoint cfixpoint_srwf function_combinator level_if.
Require Import sflib.
From Coq Require Import Basics.
From Paco Require Import paco.
(* Axioms *)
Require Import Eqdep.

(* auto Tactic using Hint Database *)
Tactic Notation "coprd" :=
  trivial with cocoprd. (* auto 1 with cocoprd. *)
Tactic Notation "coprd0" :=
  trivial with cocoprd.
Tactic Notation "coprd" natural(n) :=
  auto n with cocoprd.
Ltac counfold :=
  autounfold with cocounfold.
Ltac counfolds :=
  autounfold with cocounfold in *.
Ltac corewrite :=
  autorewrite with cocorewrite.
Ltac corewrites :=
  autorewrite with cocorewrite in *.
Ltac unfold_combinator_post :=
  unfold cfst, csnd, cinl, cinr, cpair, ccopair in *.
Ltac corewritess :=
  once corewrites;
  try solve [reflexivity];
  try solve [repext; ss; des_ifs; ss; once corewrites; ss];
  try solve [repext; ss; unfold_combinator_post; repeat repeat apply f_equal; repext; des_ifs; ss; once corewrites; ss];
  try solve [match goal with
  | H : ?x = ?y |- context[?x] =>
    rewrite H; reflexivity
  end];
  ss.
Ltac counfoldconv :=
  autounfold with cocosynconv in *.
Ltac counfoldconsdes :=
  autounfold with cococonsdes in *.
Ltac counwind :=
  i; counfoldconsdes;
  counfoldconv.
Ltac counwinds :=
  counwind;
  corewritess;
  unfold_combinator_post.

Ltac desbutor1 :=
  match goal with
    | H : NW _ |- _ => red in H
    | H : exists x, NW (fun y => _) |- _ =>
      let x' := fresh x in let y' := fresh y in destruct H as [x' y']; red in y'
    | H : exists x, ?p |- _ =>
      let x' := fresh x in destruct H as [x' H]
    | H : ?p /\ ?q |- _ =>
      let x' := match p with | NW (fun z => _) => fresh z | _ => H end in
      let y' := match q with | NW (fun z => _) => fresh z | _ => fresh H end in
      destruct H as [x' y'];
      match p with | NW _ => red in x' | _ => idtac end;
      match q with | NW _ => red in y' | _ => idtac end
  end.

Tactic Notation "fixtac" :=
  let a := fresh "x" in
  match goal with
  | |- ?A ?B = ?B =>
    match goal with
    | |- _ (cfixpoint ?F _) = _ =>
      pose (fixpoint_sound A) as a; apply a; clear a
    | |- _ (cfixpoint_srwf ?F _ _) = _ =>
      pose (srwf_fixpoint_sound A) as a; eapply a; clear a
    | |- _ (cfixpoint_n ?F _ _) = _ =>
      pose (srwf_n_fixpoint_sound A) as a; eapply a; clear a
    | |- _ ?x = _ =>
      (unfold_head x);
      match goal with
      | |- _ (cfixpoint ?F _) = _ =>
        pose (fixpoint_sound A) as a; apply a; clear a
      | |- _ (cfixpoint_srwf ?F _ _) = _ =>
        pose (srwf_fixpoint_sound A) as a; eapply a; clear a
      | |- _ (cfixpoint_n ?F _ _) = _ =>
        pose (srwf_n_fixpoint_sound A) as a; eapply a; clear a
      end
    end
  end.

Tactic Notation "use_stt" tactic(t) :=
  with_strategy transparent [STT_to_SPF STTU_to_SPF] (t).
Tactic Notation "simpl_stt" :=
  use_stt (simpl).
Tactic Notation "simpl_stt" "in" ident(H) :=
  use_stt (simpl in H).

Tactic Notation "coconv" :=
  use_stt
  (try (unfold conv2U in *;
    unfold eq_rect_r in *;
    rewrite <- eq_rect_eq in *;
    unfold id in *; simpl in * );
  try (unfold conv2 in *;
    unfold eq_rect_r in *; des_ifs;
    rewrite <- eq_rect_eq in *;
    unfold id in *; simpl in * );
  try (unfold conv1U in *;
    unfold eq_rect_r in *;
    rewrite <- eq_rect_eq in *;
    unfold id in *; simpl in * );
  try (unfold conv1 in *;
    unfold eq_rect_r in *;
    des_ifs;
    rewrite <- eq_rect_eq in *;
    unfold id in *; simpl in * )).

Tactic Notation "rewrite_bsm_gen" :=
  try (rewrite bsm_gen_eq in *);
  try (rewrite rbsm_genU_eq in *);
  try (rewrite bsm_gen_eq_pre in * );
  try (rewrite bsm_genU_eq in * );
  coconv.
(* Tactic Notation "rewrite_bsm_gen" ident(T) :=
  try (rewrite bsm_gen_eq in * );
  try (rewrite rbsm_genU_eq in * );
  try (rewrite bsm_gen_eq_pre in * );
  try (rewrite bsm_genU_eq in * );
  coconv T. *)
Tactic Notation "rewrite_bsm_gen'" :=
  once rewrite_bsm_gen; try solve [ss].
(* Tactic Notation "rewrite_bsm_gen'" ident(T) :=
  once rewrite_bsm_gen T; try solve [ss]. *)
Tactic Notation "cobsm_help" :=
  i; counfoldconsdes; rewrite_bsm_gen'.
(* Tactic Notation "cobsm_help" ident(T) :=
  i; counfoldconsdes; rewrite_bsm_gen' T. *)
Tactic Notation "cobsm_post" ident(CIH) :=
  repeat lazymatch goal with
    H: upaco2 _ _ _ _ |- _ => inv H
  end;
  repeat lazymatch goal with
    H: upaco3 _ _ _ _ _ |- _ => inv H
  end;
  right; eapply CIH; ss.

Ltac handle_stt_unfold :=
  repeat rewrite cunfold_stt_unfold in *;
  repeat lazymatch goal with H : stt_unfold _ = _ |- context[@stt_unfold ?A ?s ?a ?c] =>
    (match type of H with context[@stt_unfold ?A' ?s' ?a' ?c] =>
      replace (@stt_unfold A s a c) with (@stt_unfold A' s' a' c) by reflexivity
    end)
  end;
  repeat (lazymatch goal with
    | H : stt_unfold _ = _ |- _ => rewrite H in *; clear H
    end); ss.

Tactic Notation "autoorg_main" tactic(_auto) :=
  try splits; ss;
  (repeat match goal with
  | H : inl _ = inl _ |- _ => inv H
  | H : inl _ = inr _ |- _ => inv H
  | H : inr _ = inl _ |- _ => inv H
  | H : inr _ = inr _ |- _ => inv H
  | H : ?x = inl _, H' : ?x = inr _ |- _ => rewrite H' in H; inv H
  | H : ?x = inl _, H' : ?x = inl _ |- _ => rewrite H' in H; inv H
  | H : ?x = inr _, H' : ?x = inr _ |- _ => rewrite H' in H; inv H
  end);
  repeat (lazymatch goal with
    | H : stt_unfoldU _ = _ |- _ => rewrite H in *; clear H
    end);
  repeat handle_stt_unfold;
  repeat desbutor1; ss;
  (try match goal with
  | |- ?a = ?b =>
    solve [destruct a, b; ss]
  end);
  (try match goal with
  | |- List.Forall2 _ _ _ => eapply forall2_impl; swap 1 2; i
  end); _auto;
  try solve [right; eauto].
Tactic Notation "autoorg" := autoorg_main (do 1 eauto).
Tactic Notation "cobsm_main" tactic(_auto) :=
  use_stt (i;
  let CIH := fresh "CIH" in
  match goal with
  | Qcond : forall _ _, ?Q _ _ -> _ |- ?s1 = ?s2 =>
    rewrite <- (bsmU_eq_equiv s1 s2);
    depgen s2 s1; pcofix CIH; i;
    match goal with Qrel : ?Q _ _ |- _ =>
      specialize (Qcond _ _ Qrel); clear Qrel
    end;
    des; pfold; cobsm_help
  | Qcond : forall _ _ _, ?Q _ _ _ -> _ |- ?c1 = ?c2 =>
    rewrite <- (bsm_eq_equiv _ c1 c2);
    match goal with _: Q ?h _ _ |- _ => depgen c2 c1 h end;
    pcofix CIH; i;
    match goal with Qrel : ?Q _ _ _ |- _ =>
      specialize (Qcond _ _ _ Qrel); clear Qrel
    end;
    try depdes Q_cond;
    des; pfold; econs; try econs; cobsm_help
  end;
  autoorg_main (do 1 _auto)).
Tactic Notation "cobsm" := cobsm_main (do 1 eauto).

Tactic Notation "coequiv_assertU" ident(H) :=
  match goal with
  | |- context[@eq_upto ?C] =>
    assert (forall x : <[ C ]>, coin_unfold x = stt_unfoldU x) as H;
    [i; try solve [rewrite rewrite_stt_unfoldU; rewrite_ctt_unfold; unfold "⊚"; coconv; ss] |]
  end.
Tactic Notation "coequiv_assert" ident(H) :=
  match goal with
  | |- context[@eq_upto ?C] =>
    assert (forall x : <[ C ]>, coin_unfold x = stt_unfold x) as H;
    [i; try solve [rewrite rewrite_stt_unfold; rewrite_ctt_unfold; unfold "⊚"; coconv; ss] |]
  end.
Tactic Notation "coequiv_main" tactic(_auto) :=
  let UNFOLD_EQ := fresh "UNFOLD_EQ" in
  let EQH := fresh "EQH" in
  (once ((coequiv_assertU UNFOLD_EQ) + (coequiv_assert UNFOLD_EQ) + idtac);
  split; ss; i;
  split; intro EQH;
  match goal with
  | H : eq_upto (S ?n) _ _ |- _ =>
    rewrite_eq_upto in H; simpl in H;
    try (progress (repeat rewrite UNFOLD_EQ in H);
      simpl_stt in H; counwinds;
      repeat rewrite cunfold_stt_unfold; repeat rewrite cunfoldU_stt_unfoldU;
      try solve [des_ifs; autoorg_main (do 1 _auto)];
      try solve [econs; autoorg_main (do 1 _auto)] )
  | |- eq_upto (S ?n) _ _ =>
    rewrite_eq_upto; simpl;
    try (progress (repeat rewrite UNFOLD_EQ);
      simpl_stt; counwinds;
      repeat rewrite cunfold_stt_unfold in EQH; repeat rewrite cunfoldU_stt_unfoldU in EQH;
      try solve [des_ifs; autoorg_main (do 1 _auto)];
      try solve [depdes EQH; autoorg_main (do 1 _auto)] )
  end).
Tactic Notation "coequiv" := coequiv_main (do 1 eauto).

Hint Unfold ccommutator : cocosynconv.
Hint Unfold cassociator : cocosynconv.
Hint Unfold cantiassociator : cocosynconv.
Hint Unfold fproduct : cocosynconv.
Hint Unfold fcoproduct : cocosynconv.
Hint Unfold fpair : cocosynconv.
Hint Unfold fcopair : cocosynconv.
Hint Unfold femap : cocosynconv.
Hint Unfold flmap : cocosynconv.
Hint Unfold fmap : cocosynconv.
Hint Unfold ceswap : cocosynconv.
Hint Unfold ceproj : cocosynconv.
Hint Unfold ceself_old : cocosynconv.
Hint Unfold celift : cocosynconv.
Hint Unfold cepair : cocosynconv.
Hint Unfold ceapp : cocosynconv.
Hint Unfold cgeapp : cocosynconv.
Hint Unfold cecurry : cocosynconv.
Hint Unfold cgecurry : cocosynconv.
Hint Unfold cgecurry_old : cocosynconv.
Hint Unfold cncond : cocosynconv.
Hint Unfold cnproj : cocosynconv.
Hint Unfold cnswap : cocosynconv.
Hint Unfold cneconv : cocosynconv.
Hint Unfold cenconv : cocosynconv.
Hint Unfold cncomposition : cocosynconv.
Hint Unfold cnself : cocosynconv.
Hint Unfold cnlift : cocosynconv.
Hint Unfold cany : cocosynconv.
Hint Unfold cany2 : cocosynconv.
Hint Unfold cflat : cocosynconv.
Hint Unfold cflat2 : cocosynconv.
Hint Unfold cif : cocosynconv.
Hint Unfold cnif : cocosynconv.
Hint Unfold cnif' : cocosynconv.
Hint Unfold cmatch : cocosynconv.
Hint Unfold cid : cocosynconv.
Hint Unfold cconst : cocosynconv.
Hint Unfold id : cocosynconv.
Hint Unfold fcompose : cocosynconv.
Hint Unfold ccommutator : cocosynconv.
Hint Unfold cassociator : cocosynconv.
Hint Unfold cantiassociator : cocosynconv.
Hint Unfold cldistributor : cocosynconv.
Hint Unfold clantidistributor : cocosynconv.
Hint Unfold ccurry : cocosynconv.
Hint Unfold cuncurry : cocosynconv.
Hint Unfold cconst : cocosynconv.
Hint Unfold copairing : cocosynconv.
Hint Unfold cstrType_lift : cocosynconv.
Hint Unfold cstrType_fundomlift : cocosynconv.

Hint Unfold Ident : cocosynconv.
Hint Unfold iso.Comp : cocosynconv.
Hint Unfold iso.Prod : cocosynconv.
Hint Unfold iso.Coprod : cocosynconv.
Hint Unfold iso.Binprod : cocosynconv.
Hint Unfold iso.Bincoprod : cocosynconv.
Hint Unfold Unexpn : cocosynconv.
Hint Unfold Unlist : cocosynconv.
Hint Unfold Const : cocosynconv.
Hint Unfold List : cocosynconv.

Hint Unfold rel_ands : cocounfold_lib.
Hint Unfold rel_ors : cocounfold_lib.
Hint Unfold rel_and : cocounfold_lib.
Hint Unfold rel_or : cocounfold_lib.
Hint Unfold rel_if : cocounfold_lib.
Hint Unfold rel_iff : cocounfold_lib.
Hint Unfold rel_cond : cocounfold_lib.
Hint Unfold rel_imply : cocounfold_lib.
Hint Unfold rel_equiv : cocounfold_lib.
Hint Unfold rel_composition : cocounfold_lib.

Hint Unfold copairing : cocounfold_lib.

Hint Unfold productivity_cgecurry_old : cocounfold_lib.
Hint Unfold productivity_cncomposition : cocounfold_lib.
Hint Unfold productivity_composition : cocounfold_lib.
Hint Unfold productivity_fproduct : cocounfold_lib.
Hint Unfold productivity_fpair : cocounfold_lib.
Hint Unfold productivity_fcoproduct : cocounfold_lib.
Hint Unfold productivity_fcopair : cocounfold_lib.
Hint Unfold productivity_fmap : cocounfold_lib.
Hint Unfold productivity_sfmap : cocounfold_lib.
Hint Unfold productivity_femap : cocounfold_lib.
Hint Unfold productivity_flmap : cocounfold_lib.
Hint Unfold productivity_cepair : cocounfold_lib.
Hint Unfold productivity_ceswap : cocounfold_lib.
Hint Unfold productivity_ceproj : cocounfold_lib.
Hint Unfold productivity_ceself_old : cocounfold_lib.
Hint Unfold productivity_celift : cocounfold_lib.
Hint Unfold productivity_eapp : cocounfold_lib.
Hint Unfold productivity_eself : cocounfold_lib.
Hint Unfold productivity_ecurry : cocounfold_lib.
Hint Unfold productivity_cgecurry : cocounfold_lib.
Hint Unfold productivity_cnself : cocounfold_lib.
Hint Unfold productivity_cnlift : cocounfold_lib.
Hint Unfold productivity_cncond : cocounfold_lib.
Hint Unfold productivity_cnproj : cocounfold_lib.
Hint Unfold productivity_cnswap : cocounfold_lib.
Hint Unfold productivity_cneconv : cocounfold_lib.
Hint Unfold productivity_cenconv : cocounfold_lib.
Hint Unfold productivity_ccommutator : cocounfold_lib.
Hint Unfold productivity_cassociator : cocounfold_lib.
Hint Unfold productivity_cantiassociator : cocounfold_lib.
Hint Unfold productivity_cldistributor : cocounfold_lib.
Hint Unfold productivity_clantidistributor : cocounfold_lib.
Hint Unfold productivity_cfst : cocounfold_lib.
Hint Unfold productivity_csnd : cocounfold_lib.
Hint Unfold productivity_cpair_arg1 : cocounfold_lib.
Hint Unfold productivity_ccurry_arg1 : cocounfold_lib.
Hint Unfold productivity_cuncurry_arg1 : cocounfold_lib.
Hint Unfold productivity_cuncurry : cocounfold_lib.
Hint Unfold productivity_cid : cocounfold_lib.
Hint Unfold productivity_cinl : cocounfold_lib.
Hint Unfold productivity_cinr : cocounfold_lib.
Hint Unfold productivity_cnif : cocounfold_lib.
Hint Unfold productivity_cnif' : cocounfold_lib.
Hint Unfold productivity_cmatch : cocounfold_lib.

Hint Unfold trivialP : cocounfold_lib.
Hint Unfold caseP : cocounfold_lib.
Hint Unfold caseP_G : cocounfold_lib.
Hint Unfold uniformP : cocounfold_lib.
Hint Unfold uniformP_G : cocounfold_lib.
Hint Unfold uniformP_G' : cocounfold_lib.
Hint Unfold propagateP_G : cocounfold_lib.
Hint Unfold consume : cocounfold_lib.
Hint Unfold produce : cocounfold_lib.
Hint Unfold produce0 : cocounfold_lib.
Hint Unfold produce1 : cocounfold_lib.
Hint Unfold compn : cocounfold_lib.
Hint Unfold level_if : cocounfold_lib.
Hint Unfold level_ifelif : cocounfold_lib.
Hint Unfold level_ififel : cocounfold_lib.
Hint Unfold level_ifel : cocounfold_lib.
Hint Unfold level_lefter_rel : cocounfold_lib.
Hint Unfold level_righter_rel : cocounfold_lib.

Hint Rewrite @stt_unfold_stt_fold : cocorewrite.
Hint Rewrite @stt_fold_stt_unfold : cocorewrite.
Hint Rewrite @stt_unfoldU_stt_foldU : cocorewrite.
Hint Rewrite @stt_foldU_stt_unfoldU : cocorewrite.
Hint Rewrite @cunfold_cfold : cocorewrite.
Hint Rewrite @cfold_cunfold : cocorewrite.
Hint Rewrite @cunfoldU_cfoldU : cocorewrite.
Hint Rewrite @cfoldU_cunfoldU : cocorewrite.

Ltac depdes_Inh :=
  repeat lazymatch goal with
  | H : Inh _ |- _ => depdes H
  end.
Ltac codefault_pose :=
  pose (tt: unit);
  pose (true: bool);
  pose (0: nat).
Tactic Notation "unfold_Fcombinator" :=
  unfold Ident, iso.Comp, iso.Prod, iso.Coprod, iso.Binprod, iso.Bincoprod, Unexpn, Unlist, Const.
Tactic Notation "unfold_Fcombinator" ident(H) :=
  unfold Ident, iso.Comp, iso.Prod, iso.Coprod, iso.Binprod, iso.Bincoprod, Unexpn, Unlist, Const in H.
Tactic Notation "unfold_Fcombinator_all" :=
  unfold Ident, iso.Comp, iso.Prod, iso.Coprod, iso.Binprod, iso.Bincoprod, Unexpn, Unlist, Const in *.
Ltac disassemble_inh :=
  match goal with
  | |- _ * _ => econs
  | |- _ + _ => left
  | |- _ -> _ => intro x
  | |- (Coq.Init.Datatypes.list _) => exact nil
  end.
Ltac disassemble_inh_hyp :=
  match goal with
  | x : _ * _ |- _ => destruct x
  | x : _ + _ |- _ => destruct x
  | x : @sigT ?A ?P |- _ => destruct x
  | x : @sig ?A ?P |- _ => destruct x
  end.
Ltac pose_stt_unfold_hyp_step :=
  match goal with
  | x : <[ ?C | ?t ]> |- _ =>
    lazymatch goal with
    | _ : (speF C _ t) |- _ =>
      fail
    | _ =>
      pose proof (@coin_unfold C t x)
    end
  end.
Ltac pose_stt_unfold_hyp :=
  repeat pose_stt_unfold_hyp_step.
Ltac build_cttType :=
  let x := fresh "x" in
  match goal with
  | |- cttType (IdentCTT _ _) => idtac
  | |- cttType (IdentCTTU _) => idtac
  | |- cttType (SelfCTT _ _) => econs
  | |- cttType (SelfCTTU _) => econs
  | |- cttType (ConstCTT _ _) => idtac
  | |- cttType (ProdCTT ?C1 ?C2) => apply (@cprod_default_builder C1 C2); econs
  | |- cttType (SumCTT ?C1 ?C2) => apply (@csum_default_builder C1 C2); left
  | |- cttType (ListCTT _) => exact nil
  | |- cttType (ExpnCTT ?E ?C) => apply (@cexpn_default_builder E C); intro x
  | |- cttType (NonDgnFunCTT ?E ?C) => apply (@cdepexpn_default_builder E C); intro x
  (* | |- cttType (DepPairCTT ?E ?C) => apply (@cdeppair_default_builder E C); econs *)
  end.
Ltac destruct_cttType :=
  let x' := fresh "x'" in match goal with
  | x : cttType (IdentCTT _ _) |- _ => fail
  | x : cttType (IdentCTTU _) |- _ => fail
  | x : cttType (SelfCTT _ _) |- _ => fail
  | x : cttType (SelfCTTU _) |- _ => fail
  | x : cttType (ConstCTT _ _) |- _ => fail
  | x : cttType (ProdCTT ?C1 ?C2) |- _ => apply (@cprod_default_destructor C1 C2) in x; destruct x
  | x : cttType (SumCTT ?C1 ?C2) |- _ => apply (@csum_default_destructor C1 C2) in x; destruct x
  | x : cttType (ListCTT _) |- _ => fail
  | x : cttType (ExpnCTT ?E ?C) |- _ => pose proof (@cexpn_default_destructor E C x) as x'; clear x
  | x : cttType (NonDgnFunCTT ?E ?C) |- _ => pose proof (@cdepexpn_default_destructor E C x) as x'; clear x
  (* | x : cttType (DepPairCTT ?E ?C) |- _ => apply (@cdeppair_default_destructor E C x) in x; destruct x *)
  end.
Ltac unfold_cttType :=
  match goal with
  | x : cttType _ |- _ =>
    unfold cttType in x
  end.

Ltac des_ifs_unless_ctt :=
    clarify; repeat match goal with
      | |- context[match ?x with _ => _ end] =>
        lazymatch (type of x) with
          | STT _ => fail
          | STTU => fail
          | { _ } + { _ } => destruct x; clarify
          | _ => let Heq := fresh "Heq" in destruct x as [] eqn: Heq; clarify
        end
      | H: context[ match ?x with _ => _ end ] |- _ =>
        lazymatch (type of x) with
          | STT _ => fail
          | STTU => fail
          | { _ } + { _ } => destruct x; clarify
          | _ => let Heq := fresh "Heq" in destruct x as [] eqn: Heq; clarify
        end
      end.

Ltac apply_coin_fold_carefully :=
  unfold cttType, cttType; ss; unfold_Fcombinator;
  apply coin_fold.

Ltac solve_prime_mover' :=
  solve [
    apply prime_mover';
    i; ss;
    once des_ifs_unless_ctt; ss;
    counfoldconv; simpl in *;
    pose_stt_unfold_hyp;
    ss;
    repeat (unfold_Fcombinator_all; simpl in * );
    repeat disassemble_inh_hyp;
    repeat disassemble_inh;
    unfold cFun, cttType, cttType in *; ss; unfold Const in *; eauto].

Tactic Notation "codefault_nodestruct_main" tactic(_build_cttType) tactic (_destruct_cttType) :=
  depdes_Inh;
  codefault_pose;
  repeat _build_cttType;
  repeat _destruct_cttType;
  try solve [ss; auto].
Tactic Notation "codefault_nodestruct" :=
  codefault_nodestruct_main (do 1 build_cttType) (do 1 destruct_cttType).

Tactic Notation "codefault_preprimemover_main" tactic(_build_cttType) tactic (_destruct_cttType) :=
  (once (codefault_nodestruct_main (do 1 _build_cttType) (do 1 _destruct_cttType)));
  repeat unfold_cttType;
  ss;
  counfoldconv; simpl in *;
  repeat disassemble_inh_hyp;
  repeat disassemble_inh;
  try solve [ss; auto].
Tactic Notation "codefault_preprimemover" :=
  codefault_preprimemover_main (do 1 build_cttType) (do 1 destruct_cttType).

Tactic Notation "codefault_main" tactic(_build_cttType) tactic (_destruct_cttType) :=
  do 10 try
  ((once (codefault_preprimemover_main (do 1 _build_cttType) (do 1 _destruct_cttType)));
    try solve_prime_mover';
    try apply_coin_fold_carefully; pose_stt_unfold_hyp; ss;
    des_ifs_unless_ctt; ss).
Tactic Notation "codefault" :=
  codefault_main (do 1 build_cttType) (do 1 destruct_cttType).

Ltac check_evar R t :=
  (* first
  [ is_evar R; t |
    not_evar R; eapply productive_inclusion; [t| ] ]. *)
  t.
(* Crunch Tactic *)
Ltac fo_crunch_step :=
  lazymatch goal with
  | |- productive ?R (@cunfoldU ?x) =>
    check_evar R ltac:(eapply (@productive_cunfoldU x))
  | |- productive ?R (@cfoldU ?x) =>
    check_evar R ltac:(eapply (@productive_cfoldU x))
  | |- productive ?R (@cunfold _ ?x _) =>
    check_evar R ltac:(eapply (@productive_cunfold _ x))
  | |- productive ?R (@cfold _ ?x _) =>
    check_evar R ltac:(eapply (@productive_cfold _ x))
  | |- productive ?R (@stt_unfoldU ?x) =>
    check_evar R ltac:(eapply (@productive_stt_unfoldU x))
  | |- productive ?R (@stt_foldU ?x) =>
    check_evar R ltac:(eapply (@productive_stt_foldU x))
  | |- productive ?R (@stt_unfold _ ?x _) =>
    check_evar R ltac:(eapply (@productive_stt_unfold _ x))
  | |- productive ?R (@stt_fold _ ?x _) =>
    check_evar R ltac:(eapply (@productive_stt_fold _ x))
  | |- productive ?R (fcompose ?f1 ?f2) =>
    check_evar R ltac:(eapply (productive_composition f2 f1))
  | |- productive ?R (fpair ?f1 ?f2) =>
    check_evar R ltac:(eapply (productive_fpair f1 f2))
  | |- productive ?R (fproduct ?f1 ?f2) =>
    check_evar R ltac:(eapply (productive_fproduct f1 f2))
  | |- productive ?R (fcopair ?f1 ?f2) =>
    check_evar R ltac:(eapply (productive_fcopair f1 f2))
  | |- productive ?R (fcoproduct ?f1 ?f2) =>
    check_evar R ltac:(eapply (productive_fcoproduct f1 f2))
  | |- productive ?R (@fmap ?C1 ?C2 ?A ?SA ?f) =>
    check_evar R ltac:(eapply (@productive_fmap C1 C2 A SA f))
  | |- productive ?R (flmap _) =>
    check_evar R ltac:(eapply productive_flmap)
  | |- productive ?R (femap _ _) =>
    check_evar R ltac:(eapply productive_femap)
  | |- productive ?R (ceswap _) =>
    check_evar R ltac:(eapply productive_ceswap; i)
  | |- productive ?R (ceproj _) =>
    check_evar R ltac:(eapply productive_ceproj; i)
  | |- productive ?R (ceself_old _) =>
    check_evar R ltac:(eapply productive_ceself_old)
  | |- productive ?R cepair =>
    check_evar R ltac:(eapply productive_cepair)
  | |- productive ?R ceapp =>
    check_evar R ltac:(eapply productive_eapp)
  | |- productive ?R (cgeapp ?g) =>
    check_evar R ltac:(eapply (productive_eself g))
  | |- productive ?R (cecurry ?f) =>
    check_evar R ltac:(eapply (productive_ecurry f))
  | |- productive ?R (cgecurry ?f) =>
    check_evar R ltac:(eapply (productive_cgecurry f))
  | |- productive ?R (cgecurry_old _ _ _) =>
    check_evar R ltac:(eapply productive_cgecurry_old)
  | |- productive ?R (celift _ _) =>
    check_evar R ltac:(eapply productive_celift)
  | |- productive ?R (@cnself ?A1 ?A2 ?C1 ?alpha) =>
    check_evar R ltac:(eapply (@productive_cnself A1 A2 C1 alpha))
  | |- productive ?R (@cncomposition ?A0 ?A1 ?A2 ?A3 ?C0 ?C1 ?C2 ?beta0 ?beta1 ?beta2 _ _) =>
    check_evar R ltac:(eapply (@productive_cncomposition A0 A1 A2 A3 C0 C1 C2 beta0 beta1 beta2); i)
  | |- productive ?R (cnlift _ _ _) =>
    check_evar R ltac:(eapply productive_cnlift)
  | |- productive ?R (@cncond ?A3 ?C1 ?C2 ?COND ?G1 ?G2) =>
    check_evar R ltac:(eapply (@productive_cncond A3 C1 C2 COND _ _ G1 G2))
  | |- productive ?R (@cnproj ?A ?C ?a) =>
    check_evar R ltac:(eapply (@productive_cnproj A C a))
  | |- productive ?R (@cnswap ?A ?C1 ?C2 ?f) =>
    check_evar R ltac:(eapply (@productive_cnswap A C1 C2 f); i)
  | |- productive ?R (@cneconv ?A ?C) =>
    check_evar R ltac:(eapply (@productive_cneconv A C))
  | |- productive ?R (@cenconv ?A ?C) =>
    check_evar R ltac:(eapply (@productive_cenconv A C))
  | |- productive ?R (@cmatch ?A ?A' ?C ?LT ?RT ?pi ?k ?F1 ?F2) =>
    check_evar R ltac:(eapply (@productive_cmatch A A' C LT RT pi k F1 F2))
  | |- productive ?R ccommutator =>
    check_evar R ltac:(eapply productive_ccommutator)
  | |- productive ?R cassociator =>
    check_evar R ltac:(eapply productive_cassociator)
  | |- productive ?R cantiassociator =>
    check_evar R ltac:(eapply productive_cantiassociator)
  | |- productive ?R cldistributor =>
    check_evar R ltac:(eapply productive_cldistributor)
  | |- productive ?R clantidistributor =>
    check_evar R ltac:(eapply productive_clantidistributor)
  | |- productive ?R ctt_unfold =>
    check_evar R ltac:(eapply productive_ctt_unfold)
  | |- productive ?R ctt_fold =>
    check_evar R ltac:(eapply productive_ctt_fold)
  | |- productive ?R (@cfst ?C1 ?C2) =>
    check_evar R ltac:(eapply (@productive_cfst C1 C2))
  | |- productive ?R (@csnd ?C1 ?C2) =>
    check_evar R ltac:(eapply (@productive_csnd C1 C2))
  | |- productive ?R (@cconst ?C1 ?C2 ?c) =>
    check_evar R ltac:(eapply (@productive_cconst C1 C2 c))
  | |- productive ?R (@cpair ?C1 ?C2 ?c) =>
    check_evar R ltac:(eapply (@productive_cpair_arg1 C1 C2 c))
  | |- productive ?R (ccurry _ _) =>
    check_evar R ltac:(eapply @productive_ccurry_arg1)
  (* | |- productive ?R (cuncurry (cttType_fundomlift ?f)) =>
    check_evar R ltac:(eapply productive_cuncurry_fundomlift) *)
  | |- productive ?R (@cuncurry ?C1 ?C2 ?C3 (fun _ => ?f)) =>
    check_evar R ltac:(eapply (@productive_cuncurry_arg1 C1 C2 C3 f))
  | |- productive ?R (@cuncurry ?C1 ?C2 ?C3 ?f) =>
    check_evar R ltac:(eapply (@productive_cuncurry C1 C2 C3 f); intro)
  | |- productive ?R (cflat _) =>
    check_evar R ltac:(unfold cflat)
  | |- productive ?R (cflat2 _) =>
    check_evar R ltac:(unfold cflat2)
  | |- productive ?R (cany ?C1 ?C2 _) =>
    check_evar R ltac:(eapply (@productive_cany C1 C2))
  | |- productive ?R (cany2 ?C1 ?C2 ?C3 _) =>
    check_evar R ltac:(eapply (@productive_cany2 C1 C2 C3))
  | |- productive ?R (cstrType_funcodomlift _) =>
    check_evar R ltac:(eapply (@productive_cstrType_funcodomlift))
  | |- productive ?R cid =>
    check_evar R ltac:(eapply productive_cid)
  | |- productive ?R cinl =>
    check_evar R ltac:(eapply productive_cinl)
  | |- productive ?R cinr =>
    check_evar R ltac:(eapply productive_cinr)
  | |- productive ?R (cif _ _ _) =>
    check_evar R ltac:(eapply productive_cif)
  | |- productive ?R (cnif _ _ _) =>
    check_evar R ltac:(eapply productive_cnif)
  | |- productive ?R (cnif' _ _ _) =>
    check_evar R ltac:(eapply productive_cnif')
  | _ => (* other options *)
    match goal with
    | |- productive ?R (fun x => x) =>
      check_evar R ltac:(eapply productive_cid)
    | |- productive ?R (fun x => ?f1 (_)) =>
      check_evar R ltac:(eapply (productive_composition _ f1))
    | |- productive ?R (fun x => cpair (_ (cfst x)) (_ (csnd x))) => (* won't work in most cases *)
      check_evar R ltac:(eapply (productive_fproduct))
    | |- productive ?R (fun x => cpair (_) (_)) =>
      check_evar R ltac:(eapply (productive_fpair))
    | |- productive ?R (fun x => ?c) =>
      is_const c; check_evar R ltac:(eapply (productive_cconst))
  end
end.
Tactic Notation "fo_crunch_main" tactic(_fo_crunch_step) :=
  unshelve (match goal with |- productive _ _ =>
    unfold cstrType_lift, cstrType_lower, cstrType_fundomlift, cstrType_fundomlower in *;
    repeat (_fo_crunch_step); coprd; eauto
  end).
Tactic Notation "fo_crunch" := fo_crunch_main (do 1 fo_crunch_step).