(* Une liste fermee de maillons, a moment j fixe : la solution, son angle total exact et l'angle balaye par les trois cotes. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 Boucle10 Reseau10 Tour11 EtatJ VolsJ GlobJ ReseauJ AngleJ TourJ VolJ MaillonJ ChaineJ.
Import ListNotations. Open Scope R_scope.
Record lienj := Lj { jk:nat; jg:v4->v4; jd:v4->v4; jN:R->v4->v4->R->i5->R; jT:R->R; jth:R->v4->v4->R->R; jn:Z }.
Section J.
Variables (tm j0:R). Hypothesis t0m : 0<tm.
Definition bonlj (a:lienj) := mlJ tm j0 (jk a) (jg a) (jd a) (jN a) (jT a) (jth a) (jn a).
Fixpoint chemj (c:v4->v4) (L:list lienj) (c':v4->v4) : Prop := match L with [] => c = c' | a::r => bonlj a /\ jg a = c /\ chemj (jd a) r c' end.
Lemma chemj_app L1 : forall c c1 L2 c2, chemj c L1 c1 -> chemj c1 L2 c2 -> chemj c (L1++L2) c2.
Proof. induction L1 as [|a r IH]; intros c c1 L2 c2 H1 H2; cbn [chemj app] in *. now subst. destruct H1 as [a1 [a2 a3]]. split; auto. split; auto. now apply (IH _ c1). Qed.
(* renverse, miroir renverse, miroir *)
Definition rvj (a:lienj) := Lj (rk (jk a)) (rC (jd a)) (rC (jg a)) (rNJ (jN a)) (jT a) (rth (jth a)) (-jn a).
Definition mvj (a:lienj) := Lj (jk a) (mC (jd a)) (mC (jg a)) (mNJ (jN a)) (jT a) (mth (jth a)) (jn a).
Definition avj (a:lienj) := rvj (mvj a).
Lemma bonlj_rvj a : bonlj a -> bonlj (rvj a). Proof. unfold bonlj. cbn [rvj jk jg jd jN jT jth jn]. apply mlJ_rev. Qed.
Lemma bonlj_mvj a : bonlj a -> bonlj (mvj a). Proof. unfold bonlj. cbn [mvj jk jg jd jN jT jth jn]. apply mlJ_mir. Qed.
Lemma chemj_rvj L : forall c c', chemj c L c' -> chemj (rC c') (List.rev (map rvj L)) (rC c).
Proof. induction L as [|a r IH]; intros c c' H; cbn [chemj map List.rev] in *. now subst. destruct H as [a1 [a2 a3]]. apply (chemj_app _ _ (rC (jd a))). now apply IH. cbn [chemj rvj jg jd]. split. now apply bonlj_rvj. split; congruence. Qed.
Lemma chemj_mvj L : forall c c', chemj c L c' -> chemj (mC c') (List.rev (map mvj L)) (mC c).
Proof. induction L as [|a r IH]; intros c c' H; cbn [chemj map List.rev] in *. now subst. destruct H as [a1 [a2 a3]]. apply (chemj_app _ _ (mC (jd a))). now apply IH. cbn [chemj mvj jg jd]. split. now apply bonlj_mvj. split; congruence. Qed.
Lemma chemj_avj L : forall c c', chemj c L c' -> chemj (rC (mC c)) (map avj L) (rC (mC c')).
Proof. induction L as [|a r IH]; intros c c' H; cbn [chemj map] in *. now subst. destruct H as [a1 [a2 a3]]. split. unfold avj. now apply bonlj_rvj,bonlj_mvj. split. cbn [avj rvj mvj jg jd]. congruence. cbn [avj rvj mvj jd jg]. now apply IH. Qed.
Lemma chemj_nth a0 L : forall c c', chemj c L c' -> forall i, (i<length L)%nat -> bonlj (nth i L a0) /\ (i = 0%nat -> jg (nth i L a0) = c) /\ ((S i<length L)%nat -> jd (nth i L a0) = jg (nth (S i) L a0)) /\ (S i = length L -> jd (nth i L a0) = c').
Proof. induction L as [|a r IH]; intros c c' H i Hi; simpl in Hi. lia. destruct H as [a1 [a2 a3]]. destruct i as [|i].
 - cbn [nth]. split; auto. split; auto. split. + intro H. destruct r as [|b r]; simpl in H. lia. cbn [nth]. symmetry. apply a3. + intro H. destruct r; simpl in H; [|lia]. exact a3.
 - destruct (IH _ _ a3 i ltac:(lia)) as [b1 [b2 [b3 b4]]]. split; [exact b1|]. split; [lia|]. split; intro H; simpl in H; [apply b3; lia|apply b4; lia]. Qed.
Section B.
Variables (L:list lienj)(c:v4->v4). Hypotheses (HL:chemj c L c)(L0:L<>[]).
Definition d0 : lienj := Lj 0 c c (fun _ _ _ _ _ => 0) (fun _ => 0) (fun _ _ _ _ => 0) 0.
Definition n := length L.
Lemma n0 : (0<n)%nat. Proof. unfold n. destruct L; [congruence|simpl; lia]. Qed.
Definition rg (l:Z) : nat := Z.to_nat (l mod Z.of_nat n).
Lemma rg_lt l : (rg l<n)%nat. Proof. unfold rg. pose proof n0. pose proof (Z.mod_pos_bound l (Z.of_nat n) ltac:(lia)). lia. Qed.
Lemma rg_per l : rg (l+Z.of_nat n)%Z = rg l. Proof. unfold rg. f_equal. rewrite <- (Z_mod_plus_full l 1 (Z.of_nat n)). f_equal. lia. Qed.
Lemma rg_S l : ((S (rg l)<n)%nat /\ rg (l+1)%Z = S (rg l)) \/ (S (rg l) = n /\ rg (l+1)%Z = 0%nat).
Proof. unfold rg. pose proof n0 as M. pose proof (Z.mod_pos_bound l (Z.of_nat n) ltac:(lia)) as B. pose proof (Z.div_mod l (Z.of_nat n) ltac:(lia)) as D. destruct (Z.eq_dec (l mod Z.of_nat n) (Z.of_nat n-1)) as [E|E].
 - right. split. lia. replace ((l+1) mod Z.of_nat n)%Z with 0%Z. reflexivity. apply (Z.mod_unique _ _ (l/Z.of_nat n+1)). left; lia. lia.
 - left. replace ((l+1) mod Z.of_nat n)%Z with (l mod Z.of_nat n+1)%Z. split; lia. apply (Z.mod_unique _ _ (l/Z.of_nat n)). left; lia. lia. Qed.
Lemma rg_nat i : (i<n)%nat -> rg (Z.of_nat i) = i. Proof. intro H. unfold rg. rewrite Z.mod_small by lia. apply Nat2Z.id. Qed.
Definition at_ (l:Z) : lienj := nth (rg l) L d0.
Lemma at_per l : at_ (l+Z.of_nat n)%Z = at_ l. Proof. unfold at_. now rewrite rg_per. Qed.
Lemma at_bon l : bonlj (at_ l). Proof. apply (chemj_nth d0 L c c HL (rg l) (rg_lt l)). Qed.
Lemma at_suiv l : jd (at_ l) = jg (at_ (l+1)%Z).
Proof. unfold at_. destruct (chemj_nth d0 L c c HL (rg l) (rg_lt l)) as [_ [_ [h1 h2]]]. destruct (rg_S l) as [[a b]|[a b]]; rewrite b.
 - apply h1. exact a. - rewrite h2 by exact a. symmetry. apply (chemj_nth d0 L c c HL 0%nat n0). reflexivity. Qed.
Definition sommeR (f:nat->R) (n:nat) : R := fold_right (fun i a => f i+a) 0 (seq 0 n).
Definition sommeZ (f:nat->Z) (n:nat) : Z := fold_right (fun i a => (f i+a)%Z) 0%Z (seq 0 n).
Lemma fold_add (l:list nat) f a : fold_right (fun i b => f i+b) a l = fold_right (fun i b => f i+b) 0 l+a. Proof. induction l; simpl; lra. Qed.
Lemma fold_addZ (l:list nat) f a : (fold_right (fun i b => f i+b) a l = fold_right (fun i b => f i+b) 0 l+a)%Z. Proof. induction l; simpl; lia. Qed.
Lemma sommeR_S f n : sommeR f (S n) = sommeR f n+f n. Proof. unfold sommeR. rewrite seq_S,fold_right_app. simpl. rewrite fold_add. ring. Qed.
Lemma sommeZ_S f n : (sommeZ f (S n) = sommeZ f n+f n)%Z. Proof. unfold sommeZ. rewrite seq_S,fold_right_app. simpl. rewrite fold_addZ. ring. Qed.
Section JJ.
Variable j:R. Hypothesis Hj : Rabs j<=j0.
Notation Sol := (solch Z nx (fun l => jN (at_ l) j)).
Lemma HCj p : contr (jN (at_ p) j). Proof. apply (ml_c _ _ _ _ _ _ _ _ _ (at_bon p)). exact Hj. Qed.
Section S.
Variables (z:Z->v4)(s:Z->R). Hypothesis HS : Sol z s.
Lemma solj_per : (forall l, z (l+Z.of_nat n)%Z = z l) /\ forall l, s (l+Z.of_nat n)%Z = s l.
Proof. assert (H': Sol (fun l => z (l+Z.of_nat n)%Z) (fun l => s (l+Z.of_nat n)%Z)). { destruct HS as [a b d]. constructor; auto. intros l i. replace (l+1+Z.of_nat n)%Z with (l+Z.of_nat n+1)%Z by lia. rewrite <- (at_per l). apply d. }
 destruct (uniquej _ _ _ _ _ HCj H' HS) as [a b]. auto. Qed.
Definition Kz (l:Z) := jk (at_ l). Definition Wz (l:Z) := jg (at_ l) (z l). Definition Tz (l:Z) := jT (at_ l) (s l). Definition Az (l:Z) := jth (at_ l) j (z l) (z (l+1)%Z) (s l). Definition Nz (l:Z) := jn (at_ l).
Lemma HVJ l : volJ tm j (Kz l) (Wz l) (Wz (l+1)%Z) (Tz l) (Az l) (Nz l).
Proof. unfold Wz. rewrite <- (at_suiv l). destruct HS as [a b d]. apply (ml_v _ _ _ _ _ _ _ _ _ (at_bon l)); auto. Qed.
Lemma HV l : volj tm j (Kz l) (Wz l) (Wz (l+1)%Z) (Tz l). Proof. eapply volJ_volj. apply HVJ. Qed.
Lemma Kp l : Kz (l+Z.of_nat n)%Z = Kz l. Proof. unfold Kz. now rewrite at_per. Qed.
Lemma Wp l : Wz (l+Z.of_nat n)%Z = Wz l. Proof. unfold Wz. now rewrite at_per,(proj1 solj_per). Qed.
Lemma Tp l : Tz (l+Z.of_nat n)%Z = Tz l. Proof. unfold Tz. now rewrite at_per,(proj2 solj_per). Qed.
Notation Q := (Qj j Wz Tz). Notation tzz := (tz Tz).
Definition Am (i:nat) := sommeR (fun i => Az (Z.of_nat i)) i. Definition Nm (i:nat) := sommeZ (fun i => Nz (Z.of_nat i)) i.
(* l'angle exact a chaque alignement, et l'angle balaye depuis le debut *)
Lemma suivi i : Q (tzz (Z.of_nat i)) = rot (cos (Am i)) (sin (Am i)) (act (deb6 (kf Kz) i) (SJ (Wz (Z.of_nat i)) j)) /\ is_RInt (fun t => Wt (Q t)) 0 (tzz (Z.of_nat i)) (3*Am i+IZR (Nm i)*PI).
Proof. pose proof (Qj_ok tm j Kz Wz Tz t0m HV) as OK. induction i as [|i [I1 I2]].
 - change (Z.of_nat 0) with 0%Z. rewrite tz0. change (Am 0) with 0. change (Nm 0) with 0%Z. rewrite cos_0,sin_0,rot_1. split. exact (proj1 (proj2 OK)). replace (3*0+0*PI) with (zero (G := R_NormedModule)) by (unfold zero; simpl; ring). apply is_RInt_point.
 - replace (Z.of_nat (S i)) with (Z.of_nat i+1)%Z by lia. set (l := Z.of_nat i) in *. assert (Es: tzz (l+1)%Z = tzz l+Tz l) by (apply tz_S). destruct (HVJ l) as [Hk [Sw [Sw' [Tm [T0 [f [d [d0' [Sf [F0 [FT [NZ IW]]]]]]]]]]]].
   set (ks := deb6 (kf Kz) i) in *. set (A := Am i) in *. set (B := Az l) in *. set (T := tzz l) in *. pose proof (cs1 A) as cA.
   assert (SA: Am (S i) = A+B) by (unfold Am; rewrite sommeR_S; reflexivity). assert (SN: Nm (S i) = (Nm i+Nz l)%Z) by (unfold Nm; rewrite sommeZ_S; reflexivity).
   set (g := fun t => rot (cos A) (sin A) (act ks (f (t-T)))). assert (Sg: sol 1 g (T-d) (T+Tz l+d)). { apply sol_rot; auto. apply (act_sol' ks (fun t => f (t-T))). pose proof (sol_dec 1 f _ _ T Sf) as q. replace (-d+T) with (T-d) in q by ring. replace (Tz l+d+T) with (T+Tz l+d) in q by ring. exact q. }
   assert (EQ: forall t, T-d<t<T+Tz l+d -> Q t = g t). { apply (unicite Q g (T-d) (T+Tz l+d) T); auto. apply (proj1 OK). lra. unfold g. replace (T-T) with 0 by ring. rewrite F0. exact I1. }
   rewrite Es. split.
   + rewrite EQ by lra. unfold g. replace (T+Tz l-T) with (Tz l) by ring. rewrite FT,act_rot,rot_rot,SA,cos_plus,sin_plus. cbn [deb6]. fold ks. rewrite act_app. cbn [act]. apply (f_equal3 rot); [ring|ring|reflexivity].
   + rewrite SA,SN,plus_IZR. replace (3*(A+B)+(IZR (Nm i)+IZR (Nz l))*PI) with (plus (3*A+IZR (Nm i)*PI) (3*B+IZR (Nz l)*PI)) by (unfold plus; simpl; ring). apply (is_RInt_Chasles _ 0 T (T+Tz l) _ _ I2).
     assert (J1: is_RInt (fun t => Wt (f t)) 0 (Tz l) (3*B+IZR (Nz l)*PI)). { rewrite <- IW. apply (RInt_correct (V := R_CompleteNormedModule)). apply (int_Wt f (-d) (Tz l+d)); auto; lra. }
     apply (is_RInt_ext (fun t => scal 1 (Wt (f (1*t+-T))))). { intros t Ht. rewrite Rmin_left,Rmax_right in Ht by lra. rewrite EQ by lra. unfold g. rewrite Wt_rot,Wt_act by auto. unfold scal; simpl; unfold mult; simpl. replace (1*t+-T) with (t-T) by ring. ring. }
     apply (is_RInt_comp_lin (V := R_NormedModule) (fun t => Wt (f t)) 1 (-T) T (T+Tz l)). replace (1*T+-T) with 0 by ring. replace (1*(T+Tz l)+-T) with (Tz l) by ring. exact J1. Qed.
Notation ks := (map jk L).
Lemma kf_i i : (i<n)%nat -> kf Kz i = nth i ks 0%nat. Proof. intro H. unfold kf,Kz,at_. rewrite rg_nat by auto. rewrite (nth_indep ks 0%nat (jk d0)) by (rewrite map_length; exact H). now rewrite map_nth. Qed.
Lemma deb_i i : (i<=n)%nat -> deb6 (kf Kz) i = firstn i ks.
Proof. induction i as [|i IH]; intro H. reflexivity. cbn [deb6]. rewrite IH by lia. rewrite kf_i by lia. assert (Lk: (i<length ks)%nat) by (rewrite map_length; exact H). clear IH H. revert Lk. generalize ks as l. clear. induction i as [|i IH]; intros l H; destruct l as [|x l]; simpl in H; try lia. reflexivity. cbn [firstn nth app]. f_equal. apply IH. lia. Qed.
Lemma deb_n : deb6 (kf Kz) n = ks. Proof. rewrite deb_i by lia. replace n with (length ks) by (rewrite map_length; reflexivity). apply firstn_all. Qed.
Lemma tous_k : tous2 ks. Proof. rewrite <- deb_n. apply deb6_tous. intro l. exact (proj1 (HV (Z.of_nat l))). Qed.
Lemma tous_f i : tous2 (firstn i ks). Proof. intros k Hk. apply tous_k. revert Hk. generalize ks as l. clear. induction i as [|i IH]; intros l H; destruct l as [|x l]; simpl in *; try contradiction. destruct H; auto. Qed.
Lemma Lam_i i : (i<=n)%nat -> Lam Kz (Z.of_nat i) = fs (1,2,3)%nat (firstn i ks). Proof. intro H. rewrite Lam_n,deb_i by auto. apply im3_fs,tous_f. Qed.
Definition Sg : et3 := fs (1,2,3)%nat ks.
Lemma Lam_N : Lam Kz (Z.of_nat n) = Sg. Proof. rewrite Lam_i by lia. unfold Sg. f_equal. replace n with (length ks) by (rewrite map_length; reflexivity). apply firstn_all. Qed.
Lemma ktt l : lt2 (Kz l). Proof. apply (HV l). Qed.
Lemma map3_idj : map3 (sg3 Sg) (1,2,3)%nat = Sg. Proof. destruct Sg as [[p1 p2] p3]. reflexivity. Qed.
Lemma Lam_tour l : Lam Kz (l+Z.of_nat n)%Z = map3 (sg3 Sg) (Lam Kz l).
Proof. revert l. apply Zind2. rewrite Z.add_0_l,Lam_N,Lam_0. symmetry. apply map3_idj. intro l. replace (l+1+Z.of_nat n)%Z with (l+Z.of_nat n+1)%Z by lia. rewrite !(Lam_Sj tm j Kz Wz Tz HV),Kp,<- map3_pas6. split. now intros ->. apply pas6_inj',ktt. Qed.
Notation v := (lets (1,2,3)%nat ks).
Lemma len_vj : length v = n. Proof. rewrite lets_len,map_length. reflexivity. Qed.
Definition ee (l:Z) : nat := tiers3 (Lam Kz (l+1)%Z).
Lemma ee_v i : (i<n)%nat -> ee (Z.of_nat i) = nth i v 0%nat.
Proof. intro Hi. unfold ee. replace (Z.of_nat i+1)%Z with (Z.of_nat (S i)) by lia. rewrite Lam_i by lia. rewrite lets_nth' by (rewrite map_length; exact Hi). reflexivity. Qed.
Lemma ee_tour l : ee (l+Z.of_nat n)%Z = sg3 Sg (ee l). Proof. unfold ee. replace (l+Z.of_nat n+1)%Z with (l+1+Z.of_nat n)%Z by lia. rewrite Lam_tour. apply tiers3_map3. Qed.
Definition Theta := Am n. Definition Demis := Nm n.
Theorem Q_tourj t : Q (t+Per Tz n) = rot (cos Theta) (sin Theta) (act ks (Q t)).
Proof. pose proof (Qj_ok tm j Kz Wz Tz t0m HV) as OK. destruct (suivi n) as [E _]. rewrite deb_n in E. pose proof (Wp 0%Z) as w0. rewrite Z.add_0_l in w0. rewrite w0,<- (proj1 (proj2 OK)) in E. fold Theta in E. set (Pe := Per Tz n) in *. set (B := Rabs t+1). pose proof (cs1 Theta) as cs.
 pose proof (sol_dec 1 Q (Pe-B) (Pe+B) (-Pe) (proj1 OK _ _)) as S1. replace (Pe-B+-Pe) with (-B) in S1 by ring. replace (Pe+B+-Pe) with B in S1 by ring.
 pose proof (sol_rot 1 _ _ _ (-B) B cs (act_sol' ks _ _ _ (proj1 OK (-B) B))) as S2. pose proof (unicite _ _ (-B) B 0 S1 S2 ltac:(unfold B; pose proof (Rabs_pos t); lra)) as U. cbv beta in U. replace (t+Pe) with (t- -Pe) by ring. apply U.
 replace (0- -Pe) with Pe by ring. exact E. unfold B; pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra. Qed.
(* vitesse a laquelle tournent les trois cotes 12, 13, 23, en tout *)
Definition cote_v (x y vx vy:R) := (x*vy-y*vx)/(x^2+y^2).
Definition vang (q:mouvement) (t:R) := cote_v (x2 q t-x1 q t) (y2 q t-y1 q t) (vx2 q t-vx1 q t) (vy2 q t-vy1 q t)+cote_v (x3 q t-x1 q t) (y3 q t-y1 q t) (vx3 q t-vx1 q t) (vy3 q t-vy1 q t)+cote_v (x3 q t-x2 q t) (y3 q t-y2 q t) (vx3 q t-vx2 q t) (vy3 q t-vy2 q t).
Lemma vang_Wt (R0:R->etat) t : bon (R0 t) -> vang (mv 1 R0) t = Wt (R0 t).
Proof. intros [HG [h1 [h2 [h3 h4]]]]. assert (K: forall p a b, (a = R0 t p CX /\ b = R0 t p CY) \/ (a = -R0 t p CX /\ b = -R0 t p CY) -> a^2+b^2<>0 /\ /(a^2+b^2) = R0 t p CG*R0 t p CG).
 { intros p a b H. destruct (HG p) as [g0 g1]. assert (E: a^2+b^2 = R0 t p CX^2+R0 t p CY^2) by (destruct H as [[-> ->]|[-> ->]]; ring). rewrite E. assert (N: R0 t p CX^2+R0 t p CY^2<>0) by (intro z0'; rewrite z0' in g1; lra). split; auto. apply Rmult_eq_reg_r with (R0 t p CX^2+R0 t p CY^2); auto. rewrite Rinv_l by auto. rewrite <- g1. ring. }
 unfold vang,cote_v. cbn [mv x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3]. unfold Wt,om,Rdiv. set (y := R0 t) in *.
 match goal with |- (?X12*?V12-?Y12*?U12)*/(?X12^2+?Y12^2)+(?X13*?V13-?Y13*?U13)*/(?X13^2+?Y13^2)+(?X23*?V23-?Y23*?U23)*/(?X23^2+?Y23^2) = _ =>
  assert (ex12: X12 = y A2 CX) by (field); assert (ey12: Y12 = y A2 CY) by (field); assert (eu12: U12 = y A2 CU) by (field); assert (ev12: V12 = y A2 CV) by (field);
  assert (ex13: X13 = -y A3 CX) by (field); assert (ey13: Y13 = -y A3 CY) by (field); assert (eu13: U13 = -y A3 CU) by (field); assert (ev13: V13 = -y A3 CV) by (field);
  assert (ex23: X23 = -y A1 CX) by (rewrite h1; field || (assert (y A1 CX = y A2 CX+y A3 CX) as -> by lra; field)); assert (ey23: Y23 = -y A1 CY) by (assert (y A1 CY = y A2 CY+y A3 CY) as -> by lra; field);
  assert (eu23: U23 = -y A1 CU) by (assert (y A1 CU = y A2 CU+y A3 CU) as -> by lra; field); assert (ev23: V23 = -y A1 CV) by (assert (y A1 CV = y A2 CV+y A3 CV) as -> by lra; field) end.
 rewrite ex12,ey12,eu12,ev12,ex13,ey13,eu13,ev13,ex23,ey23,eu23,ev23. rewrite (proj2 (K A2 (y A2 CX) (y A2 CY) ltac:(left; auto))),(proj2 (K A3 (-y A3 CX) (-y A3 CY) ltac:(right; auto))),(proj2 (K A1 (-y A1 CX) (-y A1 CY) ltac:(right; auto))). ring. Qed.
Theorem fini_permj : exists (q:mouvement) (P:R) (tau:Z->R) (e:Z->nat), mouvj j q /\ 0<P /\ releve q P Theta (sg3 Sg) /\ is_RInt (vang q) 0 P (3*Theta+IZR Demis*PI) /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat n)%Z = tau l+P) /\ (forall l, type (e l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ e l = k) /\ (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\
 (forall l, e (l+Z.of_nat n)%Z = sg3 Sg (e l)) /\ (forall i, (i<n)%nat -> e (Z.of_nat i) = nth i v 0%nat).
Proof. set (P := Per Tz n) in *. pose proof (Qj_ok tm j Kz Wz Tz t0m HV) as OK. assert (BQ: forall t, bon (Q t)) by (intro t; exact (bonQj tm j Kz Wz Tz t0m HV t)).
 exists (mv 1 Q),P,(fun l => tzz (l+1)%Z),ee. split. exact (Q_globj tm j Kz Wz Tz t0m HV). split. exact (Per0j tm j Kz Wz Tz t0m HV n n0).
 split. { intros t i Hi. assert (E: sg3 Sg i = im ks i). { unfold Sg. rewrite <- im3_fs by exact tous_k. destruct Hi as [->|[->| ->]]; reflexivity. } rewrite E.
   destruct (act_pos ks (Q t) i tous_k (BQ t) Hi) as [p1 p2]. rewrite !(px_mv _ _ (t+P)),!(px_mv _ _ t),!(py_mv _ _ (t+P)),!(py_mv _ _ t),Q_tourj. rewrite <- p1,<- p2. split; [apply px_rot|apply py_rot]. }
 split. { apply (is_RInt_ext (fun t => Wt (Q t))). intros t _. symmetry. apply vang_Wt,BQ. exact (proj2 (suivi n)). }
 split. intro l. pose proof (tzij tm j Kz Wz Tz HV (l+1)%Z). lra. split. intro l. replace (l+Z.of_nat n+1)%Z with (l+1+Z.of_nat n)%Z by lia. exact (tz_perj Tz n n0 Tp (l+1)%Z).
 split. intro l. exact (Q_typej tm j Kz Wz Tz t0m HV (l+1)%Z).
 split. intros t k Hk. destruct (Q_tousj tm j Kz Wz Tz t0m HV t k Hk) as [l [E1 E2]]. exists (l-1)%Z. unfold ee. replace (l-1+1)%Z with l by lia. split; auto.
 split. intros l t t' h h'. apply (Q_sensj tm j Kz Wz Tz t0m HV (l+1)%Z). replace (l+1-1)%Z with (l-1+1)%Z by lia. exact h. exact h'.
 split. exact ee_tour. exact ee_v. Qed.
End S.
End JJ.
End B.
End J.
