Require Import cocopre stream.
Import StreamAll.

Theorem map_is_id {T : Type} : @map T T id = id.
Proof.
  extensionality x.
  eapply stream_bisim_eq. depgen x.
  pcofix CIH. i. pfold. econs.
  rewrite <- map_fix. unfold mapF.
  cosimpl_stream.
  split; ss.
  right. auto.
Qed.

Theorem map_map {T1 T2 T3} (f : T1 -> T2) (g : T2 -> T3) :
  (map g) ∘ (map f) = map (g ∘ f).
Proof.
  extensionality s. eapply stream_bisim_eq. depgen s.
  pcofix CIH. i.
  pfold. econs.
  rewrite <-(map_fix g). rewrite <-(map_fix f). rewrite <-(map_fix (g∘f)).
  unfold mapF. unfold compose in *. cosimpl_stream. split; ss.
  right. eauto.
Qed.

Lemma smap_of_rect_id {A A'}
  (EQ : A = A') (EQ' : stream A = stream A') :
  map (@eq_rect _ _ (fun H => A -> H) (@id A) _ EQ) = @eq_rect _ _ (fun H => stream A -> H) (@id (stream A)) _ EQ'.
Proof.
  subst. assert (EQ' = eq_refl) by apply UIP. rewrite H. ss. apply map_is_id.
Qed.

Variant map_clos {T} g (r: stream T -> stream T -> Prop) : stream T -> stream T -> Prop :=
| _map_clos a b (RAB : r a b) : map_clos g r (map g a) (map g b).

Lemma map_clos_monotone {T} g : monotone2 (@map_clos T g).
Proof.
  ii. inv IN. econs. auto.
Qed.
#[local] Hint Extern 0 (monotone2 (map_clos ?g)) =>
  apply map_clos_monotone : paco.
(* Hint Resolve map_clos_monotone: paco. *)

Lemma map_clos_spec {T} g :
  (@map_clos T) g <3= gupaco2 (stream_bisim_gen) (cpn2 stream_bisim_gen).
Proof.
  eapply wrespect2_uclo.
  - auto with paco.
  - econs.
    * auto with paco.
    * i. depdes PR. apply GF in RAB.
      rewrite <- map_fix. unfold mapF.
      depdes RAB. des.
      econs.
      cosimpl_stream.
      split. { rewrite stream_bisim_Gen. ss. }
      eapply rclo2_clo. econs. left. auto.
Qed.
Hint Resolve cpn2_wcompat : paco.

Theorem growing2_maping_S {T} : forall g n, @map T T g (growing2 g n) = growing2 g (g n).
Proof.
  i. eapply stream_bisim_eq. depgen n.
  ginit. gcofix CIH.
  rewrite <- map_fix, <- growing2_fix.
  unfold mapF, growing2F. i.
  cosimpl_stream.
  gstep. econs.
  cosimpl_stream.
  split; auto.
  guclo (@map_clos_spec T).
  econs.
  gbase. auto.
Qed.

Theorem growing_eq_growing2 {T} : forall g n, @growing T g n = growing2 g n.
Proof.
  i. eapply stream_bisim_eq. depgen n. pcofix CIH. i.
  pfold. econs.
  rewrite <- growing_fix, <- growing2_fix.
  unfold growingF. unfold growing2F.
  cosimpl_stream.
  split; auto.
  right. rewrite growing2_maping_S. auto.
Qed.

Lemma srepeat_check : forall n, growing S (S n) = zip (uncurry Nat.add) (srepeat 1, growing S n).
Proof.
  i. eapply stream_bisim_eq. depgen n. pcofix CIH. i.
  pfold. econs.
  rewrite <- growing_fix, <- zip_fix, <- srepeat_fix. unfold growingF, zipF, srepeatF.
  ss. cosimpl_stream.
  split; ss.
  right. auto.
Qed.

Theorem half_double {T} : forall s, @half T (double s) = s.
Proof.
  i. eapply stream_bisim_eq. depgen s. pcofix CIH; i.
  rewrite <- half_fix, <- double_fix.
  unfold halfF, doubleF.
  i. cosimpl_stream.
  pfold. econs.
  cosimpl_stream. split; ss.
  right. auto.
Qed.

Theorem double_half {T} : forall n, @growing T id n = double (half (growing id n)).
Proof.
  i. eapply stream_bisim_eq. depgen n. pcofix CIH. i.
  rewrite <- double_fix, <- half_fix, <- growing_fix.
  unfold doubleF, halfF, growingF.
  cosimpl_stream.
  pfold. econs.
  cosimpl_stream. split; ss.
  left. pfold. econs.
  cosimpl_stream.
  rewrite <- growing_fix. unfold growingF.
  cosimpl_stream.
  split; ss. right. auto.
Qed.

Variant dh_clos {T} (r: stream T -> stream T -> Prop) : stream T -> stream T -> Prop :=
| _dh_clos a b (RAB : r a b) : dh_clos r (double (half a)) (double (half b)).

Lemma dh_clos_monotone {T} : monotone2 (@dh_clos T).
Proof.
  ii. inv IN. econs. auto.
Qed.

Lemma stream_bisim_gen_square_mon {C} :
  monotone2 (fun r => @stream_bisim_gen C (@stream_bisim_gen C r)).
Proof.
  ii. depdes IN. des. depdes stream_bisim_Gen0. des.
  econs. split; ss. econs. split; ss. eauto.
Qed.
Hint Resolve stream_bisim_gen_square_mon : paco.

Lemma dh_clos_spec {T} :
  @dh_clos T <3= gupaco2 (fun r => stream_bisim_gen (stream_bisim_gen r)) (cpn2 (fun r => stream_bisim_gen (stream_bisim_gen r))).
Proof.
  eapply wrespect2_uclo. { auto with paco. }
  econs.
  - apply dh_clos_monotone.
  - i. depdes PR. apply GF in RAB.
    rewrite <- double_fix, <- half_fix.
    unfold doubleF, halfF.
    cosimpl_stream.
    depdes RAB. des.
    depdes stream_bisim_Gen0. des.
    econs.
    cosimpl_stream.
    split; auto.
    econs.
    cosimpl_stream.
    split; auto.
    eapply rclo2_clo.
    econs. left. auto.
Qed.
#[local] Hint Resolve cpn3_wcompat : paco.

Theorem square_has_same_gfp {A B} : forall gen x y
  (MON : monotone2 gen),
  @paco2 A B gen bot2 x y <-> paco2 (fun r => gen (gen r)) bot2 x y.
Proof.
  split; depgen x; pcofix CIH; i; pfold.
  - assert (r x y) by auto.
    punfold H0. eapply MON. apply H0.
    i. depdes PR; ss.
    punfold H1. eapply MON. apply H1.
    i. depdes PR; ss. auto.
  - punfold H0. eapply MON. apply H0.
    i. left. pfold. eapply MON. apply PR.
    i. depdes PR0; ss. auto.
Qed.

Lemma DH {T} : forall a s, s = @srepeat2 T a -> double (half s) = s.
Proof.
  i. subst. eapply stream_bisim_eq. unfold stream_bisim.
  rewrite square_has_same_gfp; auto with paco. ginit.
  gcofix CIH.
  rewrite <- double_fix, <- half_fix.
  unfold doubleF, halfF.
  rewrite <- srepeat2_fix. unfold srepeat2F.
  gstep.
  econs.
  cosimpl_stream.
  split; ss.
  econs.
  cosimpl_stream.
  split; ss.
  guclo (@dh_clos_spec T).
  econs. gbase. auto.
Qed.

Theorem srepeat2_truely_repeats {T} : forall n, @srepeat2 T n = growing id n.
Proof.
  i. eapply stream_bisim_eq. depgen n. pcofix CIH. i.
  rewrite <- srepeat2_fix, <- growing_fix. unfold srepeat2F, growingF.
  assert (double (half (srepeat2 n)) = srepeat2 n) as EQ.
  { eapply DH. reflexivity. }
  rewrite EQ.
  pfold.
  econs.
  cosimpl_stream.
  split. { reflexivity. }
  rewrite <- growing_fix. unfold growingF.
  left. pfold.
  econs.
  cosimpl_stream.
  split. { reflexivity. }
  auto.
Qed.

Lemma list_add_unfold_0 {T} l (s : stream T) :
  list_add 0 l s = s.
Proof. ss. Qed.
Lemma list_add_unfold {T} m l (s : stream T):
  list_add (S m) l s = list_add m l (cons (l m, s)).
Proof. ss. Qed.
Global Opaque list_add.

Lemma head_list_add_help {T} m l (s : stream T) :
  head (list_add (S m) l s) = l 0.
Proof.
  depgen s. induction m; i.
  { rewrite list_add_unfold. rewrite list_add_unfold_0.
    rewrite (@headcons_simpl T).
    ss. }
  rewrite list_add_unfold. ss.
Qed.
Lemma tail_list_add_help {T} m l (s : stream T) :
  tail (list_add (S m) l s) = list_add m (fun n => l (S n)) s.
Proof.
  depgen s. induction m; i.
  { rewrite list_add_unfold. rewrite list_add_unfold_0.
    rewrite (@tailcons_simpl T).
    ss. }
  rewrite list_add_unfold. rewrite (list_add_unfold m (fun n : nat => l (S n))). ss.
Qed.
Lemma head_list_add {T} m n (LE : m < n) l (s : stream T) :
  head (applyn tail m (list_add n l s)) = l m.
Proof.
  depgen s. depgen l. depgen n. induction m; i.
  { ss. destruct n; [nia|]. apply head_list_add_help. }
  simpl. rewrite (applyn_prepost (@tail T) m).
  destruct n; [nia|]. rewrite (@tail_list_add_help T). apply IHm. nia.
Qed.
Lemma tail_list_add {T} m l (s : stream T) :
  applyn tail m (list_add m l s) = s.
Proof.
  depgen s. depgen l. induction m; i.
  { ss. }
  simpl. rewrite (applyn_prepost (@tail T) m).
  rewrite (@tail_list_add_help T). apply IHm.
Qed.

Definition stream_bisim_gen_power {C} := applyn (@stream_bisim_gen C).

Lemma stream_bisim_gen_power_mon {C} : forall n : nat,
  monotone2 (@stream_bisim_gen_power C n).
Proof.
  induction n; unfold stream_bisim_gen_power; ss; auto.
  ii. depdes IN. des. depdes stream_bisim_Gen.
  econs. split; ss.
  eapply IHn; eauto.
Qed.
Hint Resolve stream_bisim_gen_power_mon : paco.

Lemma applyn_monotone {A B} : forall n gen
  (MON : @monotone2 A B gen),
  monotone2 (applyn gen n).
Proof.
  induction n; i; ss.
  - auto.
  - ii. pose (IHn _ MON).
    eapply MON. apply IN.
    i. eapply m. apply PR. auto.
Qed.

Lemma applyn_upaco_lem {A B} : forall n: nat, forall gen r x y
  (MON : @monotone2 A B gen),
  applyn gen n r x y -> upaco2 gen r x y.
Proof.
  induction n; i; ss.
  - right; auto.
  - left. pfold. eapply MON. apply H. i. apply IHn; auto.
Qed.

Theorem power_has_same_gfp {A B} : forall n: nat, forall gen x y
  (MON : monotone2 gen),
  @paco2 A B gen bot2 x y <-> paco2 (applyn gen (S n)) bot2 x y.
Proof.
  induction n; ss.
  split; depgen x; pcofix CIH; i; pfold.
  - assert (r x y) by auto.
    punfold H0. eapply MON. apply H0.
    i. depdes PR; ss.
    apply IHn in H1. 2: auto.
    punfold H1. eapply MON. apply H1.
    i.
    + assert (monotone2 (applyn gen n)) by (apply applyn_monotone; auto).
      eapply H2. apply PR.
      i. depdes PR0; ss.
      right. apply CIH. apply IHn; auto.
    + assert (monotone2 (applyn gen (S n))) by (apply applyn_monotone; auto).
      ss.
  - assert (r x y) by auto.
    assert (monotone2 (applyn gen (S n))) by (apply applyn_monotone; auto).
    ss.
    punfold H0.
    assert (gen (gen (applyn gen n r)) x y).
    { eapply MON. apply H0. i.
      eapply H1. apply PR. i.
      depdes PR0; ss. auto. }
    eapply MON. apply H2. i.
    left. pfold.
    eapply MON. apply PR. i.
    eapply applyn_upaco_lem; auto. apply PR0.
Qed.

Lemma head_nkth_1 {T} m (NONZERO : m <> 0) s : @head T (nkth m s) = head s.
Proof.
  rewrite <- nkth_fix; auto. unfold nkthF at 1.
  cosimpl_stream. auto.
Qed.
Lemma tail_nkth_1 {T} m (NONZERO : m <> 0) s : @tail T (nkth m s) = nkth m (applyn tail m s).
Proof.
  rewrite <- nkth_fix; auto. unfold nkthF at 1.
  cosimpl_stream.
  rewrite nkth_fix; auto.
Qed.
Lemma tail_nkth {T} n m (NONZERO : m <> 0) s : applyn (@tail T) n (nkth m s) = nkth m (applyn tail (n*m) s).
Proof.
  depgen s. depgen m. induction n. { ss. }
  i. eapply stream_bisim_eq. depgen s. depgen m. pcofix CIH. i.
  pfold. econs. split.
  { rewrite <- nkth_fix; auto. unfold nkthF at 2. rewrite nkth_fix; auto.
    cosimpl_stream.
    ss. rewrite IHn; auto. rewrite tail_nkth_1; auto. rewrite head_nkth_1; auto.
    pose proof (applyn_add tail m (n*m) s). pose proof (f_equal head H). ss. }
  right. pose proof (applyn_prepost tail (S n) (nkth m s)). rewrite H. clear H.
  do 2 (rewrite tail_nkth_1; auto). pose proof (CIH m NONZERO (applyn tail m s)).
  ss.
  match goal with
  | H : r _ (nkth _ ?x) |- r _ (nkth _ ?y) =>
    enough (x = y)
  end.
  { rewrite <- H0. ss. }
  pose proof (applyn_comm tail (m + n * m) m s). ss.
Qed.

(* induction on bisimulation, together with [power_has_same_gfp]. *)
Lemma stream_bisim_n {T : Type} : forall n (s1 s2 : stream T)
  (Q : stream T -> stream T -> Prop),
  ((forall m (LE : m < n), (head (applyn tail m s1)) = (head (applyn tail m s2))) /\ Q (applyn tail n s1) (applyn tail n s2))
    <-> (applyn stream_bisim_gen n Q) s1 s2.
Proof.
  induction n; split; i; des.
  - ss.
  - split; i; ss. nia.
  - ss. econs. split.
    + hexploit (H 0); try nia. i. ss.
    + apply IHn. split.
      * i. hexploit (H (S m)); try nia. i.
        do 2 rewrite <- applyn_prepost. ss.
      * do 2 rewrite <- applyn_prepost. auto.
  - simpl in H. depdes H. des. apply IHn in stream_bisim_Gen0. des. split.
    i. destruct m; ss. do 2 rewrite applyn_prepost. eapply stream_bisim_Gen0; try nia.
    ss. do 2 rewrite applyn_prepost. ss.
Qed.

Lemma roundrobinn_eq {T} n (NONZERO : n <> 0) f g (F_G_eq : forall a (LE: a < n), f a = g a) :
  roundrobin n f = @roundrobin T n g.
Proof.
  destruct n; [nia|].
  eapply stream_bisim_eq.
  eapply (power_has_same_gfp n); auto with paco.
  depgen g. depgen f. pcofix CIH; i.
  rewrite <- roundrobin_fix; auto. unfold roundrobinF.
  (* do induction on n only in [applyn stream_bisim_gen (S n)], leaving other n unchanged. *)
  pfold. eapply stream_bisim_n. split.
  - i. do 2 (rewrite head_list_add; auto). rewrite F_G_eq; ss.
  - right. do 2 rewrite tail_list_add. eapply CIH. i. rewrite F_G_eq; ss.
(*
  (* proof without [stream_bisim_n], manual abstraction *)
  destruct n; [nia|].
  eapply stream_bisim_eq.
  (* coinduction *)
  depgen g. depgen f. pcofix CIH; i.
  rewrite <- roundrobin_fix; auto. unfold roundrobinF.
  unshelve epose proof (CIH (fun n => tail (f n)) (fun n => tail (g n)) _) as CIH'. {
    i. ss. rewrite F_G_eq; ss. }
  remember (roundrobin (S n) (fun n : nat => tail (f n))).
  remember (roundrobin (S n) (fun n : nat => tail (g n))).
  clear Heqs Heqs0.
  remember (fun a1 : nat => head (f a1)) as f'.
  remember (fun a2 : nat => head (g a2)) as g'.
  assert (forall a : nat, a < S n -> f' a = g' a). {
    i. rewrite Heqf', Heqg'. rewrite F_G_eq; ss. }
  clear Heqf' Heqg' F_G_eq f g CIH NONZERO.
  (* induction *)
  depgen g'. depgen f'. induction n; i; ss.
  - do 2 (rewrite list_add_unfold; rewrite list_add_unfold_0).
    pfold. econs. split; cosimpl_stream.
    + eapply H. nia.
    + right; eauto.
  - pfold. econs. split.
    + do 2 rewrite head_list_add_help. eapply H. nia.
    + left. do 2 rewrite tail_list_add_help. eapply IHn.
      i. eapply H. nia. *)
Qed.

Lemma roundrobin_distributen {T} n (NONZERO : n <> 0) : forall s, @roundrobin T n (distribute n s) = s.
Proof.
  unfold distribute, nkpmth. i.
  unshelve erewrite (roundrobinn_eq _ NONZERO _ (fun a => nkth n (applyn tail a s))); cycle 1. {
    i. des_ifs. apply Nat.ltb_ge in Heq. nia. }
  destruct n; [nia|].
  eapply stream_bisim_eq.
  eapply (power_has_same_gfp n); auto with paco.
  depgen s. pcofix CIH. i.
  rewrite <- roundrobin_fix; auto. unfold roundrobinF.
  rewrite <- nkth_fix; auto. unfold nkthF.
  pose proof (CIH (applyn tail (S n) s)).
  (* do induction on n only in [applyn stream_bisim_gen (S n)], leaving other n unchanged. *)
  pfold. apply stream_bisim_n. split.
  - i. clear H. destruct m.
    + ss. rewrite head_list_add_help. cosimpl_stream. ss.
    + rewrite head_list_add; [|nia]. cosimpl_stream. ss.
  - right. rewrite tail_list_add.
    match goal with
    | H : r (_ _ _ ?x) _ |- r (_ _ _ ?y) _ =>
      replace y with x; auto
    end.
    extensionality a. cosimpl_stream.
    rewrite (applyn_comm). ss.
Qed.

Variant zip_clos (r: stream nat -> stream nat -> Prop) : stream nat -> stream nat -> Prop :=
| _r_clos a b (RAB : r a b) : zip_clos r a b
| _refl_clos a : zip_clos r a a
| _sym_clos a b (RAB : r a b) : zip_clos r b a
| _trans_clos a b c (RAB : r a b) (RBC : r b c) : zip_clos r a c
| _zip_clos (f : nat * nat -> nat) a b c (RAB : r b c) : zip_clos r (zip f (a, b)) (zip f (a, c))
.

Lemma zip_clos_monotone : monotone2 (zip_clos).
Proof.
  ii. inv IN.
  - econs; eauto.
  - apply _refl_clos.
  - apply _sym_clos; eauto.
  - eapply _trans_clos; eauto.
  - apply _zip_clos. auto.
Qed.
#[local] Hint Extern 0 (monotone2 zip_clos) =>
  apply zip_clos_monotone : paco.
(* Hint Resolve zip_clos_monotone: paco. *)

Lemma zip_clos_spec :
  zip_clos <3= gupaco2 (stream_bisim_gen) (cpn2 stream_bisim_gen).
Proof.
  eapply wrespect2_uclo.
  - auto with paco.
  - econs.
    * auto with paco.
    * i. depdes PR.
      + apply GF in RAB.
        depdes RAB. des.
        econs. split; ss.
        left. auto.
      + econs. split; ss.
        eapply rclo2_clo.
        eapply _refl_clos.
      + apply GF in RAB.
        depdes RAB. des.
        econs. split; ss.
        eapply rclo2_clo.
        eapply _sym_clos. left. ss.
      + apply GF in RAB, RBC.
        depdes RAB. depdes RBC. des.
        econs. split.
        { rewrite stream_bisim_Gen. ss. }
        eapply rclo2_clo.
        eapply _trans_clos. left. eauto. left. ss.
      + apply GF in RAB.
        depdes RAB. des.
        econs.
        rewrite <- zip_fix. unfold zipF.
        cosimpl_stream. ss. split.
        { rewrite stream_bisim_Gen. ss. }
        eapply rclo2_clo.
        eapply _zip_clos. left. ss.
Qed.

Lemma zip_sym {T} (g: T * T -> T) (g_sym : forall a b, g (a, b) = g (b, a)) :
  forall s1 s2 : stream T, zip g (s1, s2) = zip g (s2, s1).
Proof.
  i. eapply stream_bisim_eq. depgen s2. depgen s1. pcofix CIH. i.
  pfold.
  rewrite <- zip_fix. unfold zipF. ss.
  econs. cosimpl_stream. split.
  { rewrite g_sym. ss. }
  right. apply CIH.
Qed.
Lemma zip_assoc {T} (g: T * T -> T) (g_assoc : forall a b c, g (g (a, b), c) = g (a, g (b, c))) :
  forall s1 s2 s3 : stream T, zip g (zip g (s1, s2), s3) = zip g (s1, zip g (s2, s3)).
Proof.
  i. eapply stream_bisim_eq. depgen s3. depgen s2. depgen s1. pcofix CIH. i.
  pfold.
  rewrite <- zip_fix. unfold zipF. ss.
  econs. cosimpl_stream. split.
  { rewrite g_assoc. ss. }
  right. apply CIH.
Qed.

Lemma tail_map_commute {T1 T2} (f : T1 -> T2) (s : stream T1) :
  tail (map f s) = map f (tail s).
Proof.
  apply stream_bisim_eq. depgen s. pcofix CIH.
  i. pfold. econs. split.
  - rewrite <- map_fix. unfold mapF.
    cosimpl_stream.
    rewrite <- map_fix. unfold mapF.
    cosimpl_stream. reflexivity.
  - rewrite <- map_fix. unfold mapF.
    cosimpl_stream.
    right. auto.
Qed.

Lemma applyn_tail_map_commute {T1 T2} (f : T1 -> T2) n (s : stream T1) :
  applyn tail n (map f s) = map f (applyn tail n s).
Proof.
  depgen s. induction n; i; ss.
  i. apply stream_bisim_eq. depgen s. pcofix CIH.
  i. pfold. econs. split.
  - simpl in *.
    rewrite <- map_fix. unfold mapF.
    cosimpl_stream.
    rewrite applyn_prepost. cosimpl_stream.
    rewrite IHn.
    rewrite <- map_fix. unfold mapF.
    cosimpl_stream. rewrite applyn_prepost. reflexivity.
  - rewrite <- map_fix. unfold mapF.
    cosimpl_stream.
    rewrite applyn_prepost. cosimpl_stream.
    right. specialize (CIH (tail s)).
    rewrite <- applyn_prepost in CIH. auto.
Qed.

(* Lemma sbtuniq1F_fusc : sbtuniq1F (zip id (fusc, fusc')) = zip id (fusc, fusc'). *)

Lemma growing_check : forall n m, head (drop n (growing S m)) = n + m.
Proof.
  unfold drop.
  induction n; i.
  { ss. rewrite <- growing_fix. unfold growingF. cosimpl_stream. ss. }
  pose proof (applyn_add (@tail nat) n 1) as NA.
  replace (n + 1) with (S n) in NA by nia.
  rewrite <- NA. simpl applyn at 2.
  rewrite <- growing_fix. unfold growingF.
  cosimpl_stream. rewrite IHn. nia.
Qed.

Lemma growing_check2 : forall n, head (drop (triangular n) (cons (S n, growing S (S (S n))))) = triangular (S n).
Proof.
  i. induction n; unfold drop in *.
  { rewrite triangular_unfold_0. ss. cosimpl_stream. ss. }
  pose proof (applyn_add (@tail nat) (n + triangular n) 1) as NA.
  replace (n + triangular n + 1) with (triangular (S n)) in NA. 2 : { rewrite triangular_unfold. nia. }
  rewrite <- NA. simpl applyn at 2. cosimpl_stream.
  fold (@drop nat). rewrite growing_check. do 2 rewrite triangular_unfold. nia.
Qed.

Lemma incdiff_fix2 {T} : forall n (s : stream T), incdiff n s = cons (head s, incdiff (S n) ((applyn tail (S n)) s)).
Proof.
  i. pose proof (@incdiff_fix T) as e. unfold incdiffF in e.
  epose (equal_f e n). epose (equal_f e0 s). ss.
Qed.

Lemma incdiff_check : forall n, incdiff (S n) (applyn tail (triangular n) (growing S (S n))) = map (triangular) (growing S (S n)).
Proof.
  i. eapply stream_bisim_eq. depgen n. pcofix CIH. i.
  rewrite incdiff_fix2.
  rewrite <- map_fix, <- growing_fix. unfold mapF, growingF.
  pfold. econs. split.
  { cosimpl_stream. apply growing_check2. }
  cosimpl_stream.
  pose proof (applyn_add (@tail nat) (S (S n)) (triangular n)) as NA.
  rewrite NA.
  right.
  replace (S (S n) + triangular n) with (S (triangular (S n))) by ss.
  specialize (CIH (S n)).
  pose proof (applyn_add (@tail nat) (triangular (S n)) 1) as NA2.
  replace (triangular (S n) + 1) with (S (triangular (S n))) in NA2 by nia.
  rewrite <- NA2. simpl applyn at 2. cosimpl_stream.
  apply CIH.
Qed.

Lemma srepeat_check2 : tail (srepeat 0) = srepeat 0.
Proof.
  eapply stream_bisim_eq. pcofix CIH.
  pfold. econs.
  rewrite <- srepeat_fix. unfold srepeatF. cosimpl_stream.
  split.
  { rewrite <- srepeat_fix. unfold srepeatF. cosimpl_stream. ss. }
  right. auto.
Qed.

Lemma srepeat_check3 : forall n, applyn tail n (srepeat 0) = srepeat 0.
Proof.
  induction n; ss.
  rewrite IHn. apply srepeat_check2.
Qed.

Lemma incdiff_check2 : forall n, incdiff n (srepeat 0) = srepeat 0.
Proof.
  i. eapply stream_bisim_eq. depgen n. pcofix CIH. i.
  pfold. econs.
  rewrite incdiff_fix2, <- srepeat_fix. unfold srepeatF. split.
  { cosimpl_stream. ss. }
  cosimpl_stream.
  ss. rewrite (applyn_prepost tail n). cosimpl_stream.
  right. rewrite srepeat_check3. auto.
Qed.

Lemma incdiff_check3 : incdiff 0 (growing S 0) = map (triangular) (growing S 0).
Proof.
  rewrite incdiff_fix2.
  rewrite <- map_fix, <- growing_fix. unfold mapF, growingF.
  f_equal.
  cosimpl_stream. f_equal.
  pose proof (incdiff_check 0). ss. cosimpl_stream. ss.
Qed.

Lemma polymul_comm : forall s1 s2 : stream nat, polymul (s1, s2) = polymul (s2, s1).
Proof.
  i. eapply stream_bisim_eq. depgen s2. depgen s1.
  ginit. gcofix CIH.
  rewrite <- polymul_fix. unfold polymulF. i. ss.
  rewrite <- zip_fix. unfold zipF. ss.
  cosimpl_stream.
  gstep.
  econs.
  cosimpl_stream.
  split.
  { rewrite <- map_fix. unfold mapF.
    cosimpl_stream.
    rewrite <- map_fix. unfold mapF.
    cosimpl_stream.
    nia. }
  guclo zip_clos_spec.
  unshelve eapply _trans_clos.
  { exact (zip (uncurry Nat.add) (tail (map (Nat.mul (head s1)) s2), polymul (s2, tail s1))). }
  { guclo zip_clos_spec.
    eapply _zip_clos. gbase. auto. }
  guclo zip_clos_spec.
  unshelve eapply _trans_clos.
  { exact (zip (uncurry Nat.add) (tail (map (Nat.mul (head s2)) s1), polymul (s1, tail s2))). }
  2 : { guclo zip_clos_spec.
    eapply _zip_clos. gbase. auto. }
  rewrite <- polymul_fix. unfold polymulF.
  cosimpl_stream.
  rewrite <- zip_fix. unfold zipF.
  cosimpl_stream.
  gstep.
  econs.
  split; ss.
  { cosimpl_stream.
    rewrite <- map_fix. unfold mapF.
    cosimpl_stream.
    rewrite <- map_fix. unfold mapF.
    cosimpl_stream.
    rewrite <- map_fix. unfold mapF.
    cosimpl_stream.
    rewrite <- map_fix. unfold mapF.
    cosimpl_stream.
    nia. }
  cosimpl_stream.
  rewrite <- map_fix. unfold mapF.
  cosimpl_stream.
  rewrite <- map_fix. unfold mapF at 1. rewrite map_fix.
  cosimpl_stream.
  rewrite <- (map_fix (Nat.mul (head s2))). unfold mapF.
  cosimpl_stream.
  rewrite <- (map_fix (Nat.mul (head s2))). unfold mapF at 2. rewrite map_fix.
  cosimpl_stream.
  rewrite <- zip_assoc. 2 : unfold uncurry; nia.
  rewrite <- zip_assoc. 2 : unfold uncurry; nia.
  unshelve erewrite (zip_sym (uncurry Nat.add) _ (map (Nat.mul (head s1)) (tail (tail s2)))).
  { unfold uncurry; nia. }
  guclo zip_clos_spec.
  eapply _zip_clos. gbase. auto.
Qed.

Lemma fibonacci_2nd : head (drop 2 fibonacci) = 1.
Proof.
  unfold drop. ss.
  rewrite <- fibonacci_fix. unfold fibonacciF.
  cosimpl_stream.
  rewrite <- zip_fix. unfold zipF.
  ss. cosimpl_stream.
  rewrite <- fibonacci_fix. unfold fibonacciF.
  cosimpl_stream. ss.
Qed.
Lemma fibonacci_3rd : head (drop 3 fibonacci) = 2.
Proof.
  unfold drop. ss.
  rewrite <- fibonacci_fix. unfold fibonacciF.
  cosimpl_stream.
  rewrite <- zip_fix. unfold zipF.
  ss. cosimpl_stream.
  rewrite <- fibonacci_fix. unfold fibonacciF.
  cosimpl_stream.
  rewrite <- zip_fix. unfold zipF.
  ss. cosimpl_stream.
  rewrite <- fibonacci_fix. unfold fibonacciF.
  cosimpl_stream. ss.
Qed.
Lemma fibonacci_4th : head (drop 4 fibonacci) = 3.
Proof.
  unfold drop. ss.
  rewrite <- fibonacci_fix. unfold fibonacciF.
  cosimpl_stream.
  rewrite <- zip_fix. unfold zipF.
  ss. cosimpl_stream.
  rewrite <- fibonacci_fix. unfold fibonacciF.
  cosimpl_stream.
  rewrite <- zip_fix. unfold zipF.
  ss. cosimpl_stream.
  rewrite <- fibonacci_fix. unfold fibonacciF.
  cosimpl_stream.
  rewrite <- zip_fix. unfold zipF.
  ss. cosimpl_stream.
  rewrite <- fibonacci_fix. unfold fibonacciF.
  cosimpl_stream. ss.
Qed.

Lemma catalan_1st : head (drop 1 catalan) = 1.
Proof.
  unfold drop. ss.
  rewrite <- catalan_fix. unfold catalanF.
  cosimpl_stream.
  rewrite <- polymul_fix. unfold polymulF.
  ss.
  rewrite <- zip_fix. unfold zipF.
  ss. cosimpl_stream.
  rewrite <- map_fix. unfold mapF.
  cosimpl_stream.
  rewrite <- catalan_fix. unfold catalanF.
  cosimpl_stream. ss.
Qed.
Lemma catalan_2nd : head (drop 2 catalan) = 2.
Proof.
  unfold drop. ss.
  rewrite <- catalan_fix. unfold catalanF.
  cosimpl_stream.
  rewrite <- polymul_fix. unfold polymulF.
  ss.
  rewrite <- zip_fix. unfold zipF.
  ss. cosimpl_stream.
  rewrite <- map_fix. unfold mapF.
  cosimpl_stream.
  rewrite <- catalan_fix. unfold catalanF.
  cosimpl_stream.
  rewrite <- polymul_fix. unfold polymulF.
  ss.
  rewrite <- zip_fix. unfold zipF.
  ss. cosimpl_stream.
  rewrite <- map_fix. unfold mapF.
  cosimpl_stream.
  rewrite <- map_fix. unfold mapF.
  cosimpl_stream.
  rewrite <- map_fix. unfold mapF.
  cosimpl_stream.
  rewrite <- catalan_fix. unfold catalanF.
  cosimpl_stream. ss.
Qed.
Lemma catalan_3rd : head (drop 3 catalan) = 5.
Proof.
  unfold drop. ss.
  rewrite <- catalan_fix. unfold catalanF.
  cosimpl_stream.
  rewrite <- polymul_fix. unfold polymulF.
  ss.
  rewrite <- zip_fix. unfold zipF.
  ss. cosimpl_stream.
  rewrite <- map_fix. unfold mapF.
  cosimpl_stream.
  rewrite <- catalan_fix. unfold catalanF.
  cosimpl_stream.
  rewrite <- polymul_fix. unfold polymulF.
  ss.
  rewrite <- zip_fix. unfold zipF.
  ss. cosimpl_stream.
  rewrite <- map_fix. unfold mapF.
  cosimpl_stream.
  rewrite <- zip_fix. unfold zipF.
  ss. cosimpl_stream.
  rewrite <- map_fix. unfold mapF.
  cosimpl_stream.
  rewrite <- map_fix. unfold mapF.
  cosimpl_stream.
  rewrite <- map_fix. unfold mapF.
  cosimpl_stream.
  rewrite <- map_fix. unfold mapF.
  cosimpl_stream.
  rewrite <- map_fix. unfold mapF.
  cosimpl_stream.
  rewrite <- polymul_fix. unfold polymulF.
  ss. cosimpl_stream.
  rewrite <- zip_fix. unfold zipF.
  ss. cosimpl_stream.
  rewrite <- map_fix. unfold mapF.
  cosimpl_stream.
  rewrite <- map_fix. unfold mapF.
  cosimpl_stream.
  rewrite <- catalan_fix. unfold catalanF.
  cosimpl_stream.
  rewrite <- polymul_fix. unfold polymulF.
  ss.
  rewrite <- zip_fix. unfold zipF.
  ss. cosimpl_stream.
  rewrite <- map_fix. unfold mapF.
  cosimpl_stream.
  rewrite <- catalan_fix. unfold catalanF.
  cosimpl_stream. ss.
Qed.

Lemma differentiate_check : growing S 1 = differentiate (srepeat 1).
Proof.
  eapply stream_bisim_eq.
  ginit. gcofix CIH.
  rewrite <- growing_fix, <- differentiate_fix, <- srepeat_fix.
  unfold growingF, differentiateF, srepeatF.
  rewrite <- zip_fix. unfold zipF.
  ss. cosimpl_stream.
  rewrite <- srepeat_fix. unfold srepeatF at 1 2. rewrite srepeat_fix. cosimpl_stream.
  ss.
  gstep.
  econs. split.
  { cosimpl_stream. ss. }
  cosimpl_stream.
  guclo zip_clos_spec.
  rewrite srepeat_check.
  eapply _zip_clos.
  gbase. auto.
Qed.

(* evenb and its properties *)
Fixpoint evenb (n : nat) : bool :=
  match n with
  | O => true
  | S O => false
  | S (S m) => evenb m
  end.
Lemma evenb_alt : forall n, evenb n <> evenb (S n).
Proof.
  induction n; ss.
  symmetry; ss.
Qed.
Lemma evenb_2n_2np1 : forall n, evenb (2 * n) = true /\ evenb (S (2 * n)) = false.
Proof.
  induction n; try solve [ss].
  des.
  replace (2 * S n) with (S (S (2 * n))) by nia.
  auto.
Qed.
Lemma evenb_2n : forall n, evenb (2 * n) = true.
Proof.
  apply evenb_2n_2np1.
Qed.
Lemma evenb_2np1 : forall n, evenb (S (2 * n)) = false.
Proof.
  apply evenb_2n_2np1.
Qed.

Lemma evenb_infinite_satisfying : forall n, infinite_satisfying evenb (growing S n).
Proof.
  pcofix CIH. i.
  rewrite <- growing_fix. unfold growingF.
  pfold.
  remember (evenb n) as b. symmetry in Heqb.
  destruct b.
  - econs.
    * apply Heqb.
    * instantiate (2 := 0). instantiate (1 := growing S (S n)). reflexivity.
    * right. auto.
  - econs.
    * instantiate (1 := S n). remember (evenb (S n)). destruct b; try solve [ss].
      pose proof (evenb_alt n) as ALT. rewrite Heqb, Heqb0 in ALT. ss.
    * instantiate (2 := 1). instantiate (1 := growing S (S (S n))). ss. cosimpl_stream.
      rewrite <- growing_fix. unfold growingF at 1. rewrite growing_fix.
      cosimpl_stream.
      reflexivity.
    * right. auto.
Qed.

Lemma filter_check : forall m, growing (fun n => S (S n)) (2 * m) = filter evenb (growing S (2 * m)).
Proof.
  i. eapply stream_bisim_eq. depgen m. pcofix CIH. i.
  pfold. econs.
  rewrite <- growing_fix, <- filter_fix. 2 : apply evenb_infinite_satisfying.
  unfold growingF, filterF. cosimpl_stream.
  rewrite <- growing_fix. unfold growingF. cosimpl_stream. rewrite evenb_2n. cosimpl_stream.
  split. { ss. }
  assert (S (S (2 * m)) = 2 * (S m)) as EQ by nia. rewrite EQ.
  rewrite <- filter_fix. 2 : apply evenb_infinite_satisfying.
  unfold filterF.
  rewrite <- (growing_fix S). unfold growingF. cosimpl_stream. rewrite evenb_2np1.
  rewrite EQ.
  right. auto.
Qed.