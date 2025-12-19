(* [TACTIC] COPY-AND-PASTE *)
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
Tactic Notation "deal" :=
  unfold_func; counfold; fo_crunch.
Tactic Notation "deal1" :=
  eapply productive_inclusion; [deal | reflexivity].
Tactic Notation "deal0" constr(l) := let H := fresh "__PROD" in
  eassert (productive _ l) as __PROD by deal; captureR __PROD.