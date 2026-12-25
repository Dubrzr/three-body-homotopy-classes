(* Une suite de vols indexee par Z, avec rotation d'ensemble : solution pour tout temps, alignements, lettres, periodicite. Transcrit de Reseau10. *)
From Coq Require Import Reals Ranalysis5 ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 Boucle10 Reseau10 EtatJ VolsJ GlobJ.
Import ListNotations. Open Scope R_scope.
(* un mouvement de trois masses egales a 1 : loi de Newton a chaque instant, sans collision, impulsion nulle, moment cinetique j/3, energie -1 *)
Definition mouvj (j:R) (q:mouvement) := (forall t, newton 1 1 1 q t) /\ (forall t, impx 1 1 1 q t = 0 /\ impy 1 1 1 q t = 0) /\ (forall t, moment 1 1 1 q t = j/3) /\ forall t, energie 1 1 1 q t = -1.
Theorem globale_mvj Q j : (forall A B, sol 1 Q A B) -> mom (Q 0) = j -> ene (Q 0) = -1 -> mouvj j (mv 1 Q).
Proof. intros H M0 E0. assert (SQ: forall t, bon (Q t) /\ forall p c, is_derive (fun t => Q t p c) t (champ 1 (Q t) p c)) by (intro t; apply (H (t-1) (t+1)); lra).
 set (q := mv 1 Q). assert (N: forall t, newton 1 1 1 q t) by (intro t; destruct (SQ t); apply newton_mv; auto; lra). split; [exact N|]. split. intro t; exact (imp0 1 ltac:(lra) Q t).
 destruct (SQ 0) as [B0 _]. destruct (dis 1 ltac:(lra) Q 0 B0) as [e1 [e2 e3]]. destruct B0 as [_ [h1 [h2 [h3 h4]]]].
 assert (L0: moment 1 1 1 q 0 = j/3). { unfold moment,q; cbn [mv x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3]. rewrite <- M0. unfold mom. rewrite h1,h2,h3,h4. field. }
 assert (E1: energie 1 1 1 q 0 = -1). { unfold energie,potentiel. fold q in e1,e2,e3. rewrite e1,e2,e3. unfold cinetique,q; cbn [mv vx1 vy1 vx2 vy2 vx3 vy3]. unfold ene in E0. rewrite h3,h4 in E0. assert (iv: forall a:R, 1*1/(/a) = a) by (intros; unfold Rdiv; rewrite Rinv_inv; ring). rewrite !iv. etransitivity; [|exact E0]. field. }
 split; intro t; pose proof (Rle_abs (-t)) as r; rewrite Rabs_Ropp in r; pose proof (Rabs_pos t); assert (N1: forall u, -Rabs t-1<u -> newton 1 1 1 q u) by (intros; apply N).
 - rewrite (c_L 1 1 1 (-Rabs t-1) q N1 t 0 ltac:(lra) ltac:(lra)). exact L0. - rewrite (c_E 1 1 1 (-Rabs t-1) q N1 t 0 ltac:(lra) ltac:(lra)). exact E1. Qed.
Section Z.
Variables (tm j:R)(K:Z->nat)(W:Z->v4)(T:Z->R). Hypothesis t0m : 0<tm. Hypothesis HV : forall l, volj tm j (K l) (W l) (W (l+1)%Z) (T l).
Notation wf := (Reseau10.wf W). Notation kf := (Reseau10.kf K). Notation Tf := (Reseau10.Tf T). Notation wba := (Reseau10.wba W). Notation kba := (Reseau10.kba K). Notation Tba := (Reseau10.Tba T). Notation tz := (Reseau10.tz T). Notation kn := (Reseau10.kn K). Notation Lam := (Reseau10.Lam K).
Lemma vfj l : volj tm j (kf l) (wf l) (wf (S l)) (Tf l). Proof. unfold Reseau10.kf,Reseau10.wf,Reseau10.Tf. replace (Z.of_nat (S l)) with (Z.of_nat l+1)%Z by lia. apply HV. Qed.
Lemma vbj l : volj tm (-j) (kba l) (wba l) (wba (S l)) (Tba l). Proof. unfold Reseau10.kba,Reseau10.wba,Reseau10.Tba. replace (-Z.of_nat l)%Z with (-Z.of_nat (S l)+1)%Z by lia. apply volj_rev,HV. Qed.
Definition Qj := QJ wf Tf Tba j. Notation Q := Qj.
Lemma tzij l : tz l+tm<=tz (l+1)%Z. Proof. rewrite (tz_S T). pose proof (HV l) as [_ [_ [_ [H _]]]]. lra. Qed.
Theorem Qj_ok : (forall A B, sol 1 Q A B) /\ Q 0 = SJ (W 0%Z) j /\ (forall l t, tz l<t<tz (l+1)%Z -> aire (Q t)<>0) /\
 (forall l, exists c a, c^2+a^2 = 1 /\ Q (tt6 Tf l) = rot c a (Pm kf l (SJ (wf l) j))) /\ (forall l, exists c a, c^2+a^2 = 1 /\ ren (Q (-tt6 Tba l)) = rot c a (Pm kba l (SJ (wba l) (-j)))).
Proof. destruct (globalej wf wba kf kba Tf Tba tm j t0m vfj vbj eq_refl) as [G1 [G2 [G3 [G4 [G5 G6]]]]]. split; auto. split; auto. split; [|split; auto].
 intros l t Ht. destruct (Z_le_dec 0 l) as [H|H]. - replace l with (Z.of_nat (Z.to_nat l)) in Ht by lia. set (n := Z.to_nat l) in *. replace (Z.of_nat n+1)%Z with (Z.of_nat (S n)) in Ht by lia. rewrite !(tz_pos T) in Ht. now apply (G4 n).
 - replace l with (-Z.of_nat (S (Z.to_nat (-l-1))))%Z in Ht by lia. set (n := Z.to_nat (-l-1)) in *. replace (-Z.of_nat (S n)+1)%Z with (-Z.of_nat n)%Z in Ht by lia. rewrite !(tz_neg T) in Ht. replace t with (- -t) by ring. apply (G6 n). lra. Qed.
Lemma sainj_z l : sainj (W l) j. Proof. apply (HV l). Qed.
Lemma kt2j l : lt2 (K l). Proof. apply (HV l). Qed.
Lemma bonQj t : bon (Q t). Proof. apply (proj1 Qj_ok (t-1) (t+1)). lra. Qed.
Theorem Q_globj : mouvj j (mv 1 Q).
Proof. destruct (sainj_z 0) as [a [b c]]. apply globale_mvj. apply Qj_ok. rewrite (proj1 (proj2 Qj_ok)). now apply mom_SJ. rewrite (proj1 (proj2 Qj_ok)). now apply ene_SJ. Qed.
Lemma Lam_Sj l : Lam (l+1)%Z = pas6 (Lam l) (K l).
Proof. destruct (Z_le_dec 0 l) as [H|H].
 - replace l with (Z.of_nat (Z.to_nat l)) by lia. set (n := Z.to_nat l). replace (Z.of_nat n+1)%Z with (Z.of_nat (S n)) by lia. rewrite !(Lam_n K). cbn [deb6]. apply im3_S. apply kt2j.
 - replace l with (-Z.of_nat (S (Z.to_nat (-l-1))))%Z by lia. set (n := Z.to_nat (-l-1)). replace (-Z.of_nat (S n)+1)%Z with (-Z.of_nat n)%Z by lia. rewrite !(Lam_m K). cbn [deb6]. rewrite im3_S by apply kt2j. unfold kn at 3. rewrite pas6_inv; auto. apply kt2j. Qed.
Lemma lettre_okj l : typ (tiers3 (Lam l)) (Q (tz l)).
Proof. destruct (Z_le_dec 0 l) as [H|H].
 - replace l with (Z.of_nat (Z.to_nat l)) by lia. set (n := Z.to_nat l). rewrite (Lam_n K). unfold im3,tiers3. cbn [snd]. replace (tz (Z.of_nat n)) with (tt6 Tf n) by (symmetry; apply (tz_pos T)).
   destruct (proj1 (proj2 (proj2 (proj2 Qj_ok))) n) as [c [a [cs ->]]]. apply typ_rot; auto. rewrite Pm_act. destruct (sainj_z (Z.of_nat n)) as [w1 [w2 _]]. apply act_typ. apply deb6_tous. intro; apply kt2j. now apply bon_SJ. now apply typ_SJ.
 - replace l with (-Z.of_nat (Z.to_nat (-l)))%Z by lia. set (n := Z.to_nat (-l)). rewrite (Lam_m K). unfold im3,tiers3. cbn [snd]. replace (tz (-Z.of_nat n)%Z) with (-tt6 Tba n) by (symmetry; apply (tz_neg T)).
   destruct (proj2 (proj2 (proj2 (proj2 Qj_ok))) n) as [c [a [cs E]]]. rewrite <- (ren_ren (Q _)). assert (Bn: tous2 (deb6 kn n)) by (apply deb6_tous; intro; apply kt2j).
   assert (D: deb6 kba n = map rk (deb6 kn n)). { clear. induction n as [|n IH]; simpl deb6; auto. rewrite map_app,IH. reflexivity. }
   replace (im (deb6 kn n) 3%nat) with (tr (im (deb6 kba n) 3%nat)) by (rewrite D,tr_im; auto). apply typ_ren. now apply bon_ren,bonQj. rewrite E. apply typ_rot; auto. rewrite Pm_act.
   destruct (sainj_z (-Z.of_nat n)%Z) as [w1 [w2 _]]. destruct (sainj_RR _ _ (sainj_z (-Z.of_nat n)%Z)) as [w3 [w4 _]]. apply act_typ. apply deb6_tous. intro i. unfold kba. apply lt2_rk,kt2j. now apply bon_SJ. now apply typ_SJ. Qed.
Theorem Q_tousj t k : type k (mv 1 Q) t -> exists l, tz l = t /\ tiers3 (Lam l) = k.
Proof. intro Ht. apply type_typ in Ht; [|lra|apply bonQj]. destruct (decoupe tz tm t0m tzij t) as [l [Hl1 Hl2]]. destruct (Req_dec (tz l) t) as [E|N]. exists l. split; auto. apply (typ_unique (Q t)); auto using bonQj. rewrite <- E. apply lettre_okj. exfalso. apply (proj1 (proj2 (proj2 Qj_ok)) l t). lra. apply Ht. Qed.
Lemma Q_typej l : type (tiers3 (Lam l)) (mv 1 Q) (tz l). Proof. apply type_typ. lra. apply bonQj. apply lettre_okj. Qed.
Lemma daire_Qj l : daire (Q (tz l))<>0.
Proof. destruct (Z_le_dec 0 l) as [H|H].
 - replace l with (Z.of_nat (Z.to_nat l)) by lia. set (n := Z.to_nat l). replace (tz (Z.of_nat n)) with (tt6 Tf n) by (symmetry; apply (tz_pos T)).
   destruct (proj1 (proj2 (proj2 (proj2 Qj_ok))) n) as [c [a [cs ->]]]. rewrite daire_rot by auto. rewrite Pm_act. destruct (sainj_z (Z.of_nat n)) as [w1 [w2 w3]]. apply daire_act. apply deb6_tous. intro; apply kt2j. now apply bon_SJ. apply Rlt_not_eq,daire_SJ. apply sainj_z.
 - replace l with (-Z.of_nat (Z.to_nat (-l)))%Z by lia. set (n := Z.to_nat (-l)). replace (tz (-Z.of_nat n)%Z) with (-tt6 Tba n) by (symmetry; apply (tz_neg T)).
   destruct (proj2 (proj2 (proj2 (proj2 Qj_ok))) n) as [c [a [cs E]]]. rewrite <- daire_ren by apply bonQj. rewrite E,daire_rot by auto. rewrite Pm_act. pose proof (sainj_RR _ _ (sainj_z (-Z.of_nat n)%Z)) as SR. fold (wba n) in SR. destruct SR as [w1 [w2 w3]]. apply daire_act. apply deb6_tous. intro i. unfold kba. apply lt2_rk,kt2j. now apply bon_SJ. apply Rlt_not_eq,daire_SJ. split; auto. Qed.
Theorem Q_sensj l t t' : tz (l-1)%Z<t<tz l -> tz l<t'<tz (l+1)%Z -> sens (mv 1 Q) t*sens (mv 1 Q) t'<0.
Proof. intros H H'. rewrite !sens_aire. pose proof (proj1 (proj2 (proj2 Qj_ok))) as NZ. apply (traverse (fun t => aire (Q t)) (tz (l-1)%Z) (tz l) (tz (l+1)%Z) (daire (Q (tz l)))); auto; try lra.
 - intros u _. apply (ex_derive_continuous (fun t => aire (Q t))). eexists. apply (d_aire_t Q (u-1) (u+1)). apply Qj_ok. lra.
 - apply (d_aire_t Q (tz l-1) (tz l+1)). apply Qj_ok. lra. - apply daire_Qj. - apply (lettre_okj l).
 - intros u Hu. apply (NZ (l-1)%Z). replace (l-1+1)%Z with l by lia. exact Hu. - intros u Hu. now apply (NZ l). Qed.
(* periodicite *)
Variable N:nat. Hypothesis N0 : (0<N)%nat.
Hypotheses (HK:forall l, K (l+Z.of_nat N)%Z = K l)(HW:forall l, W (l+Z.of_nat N)%Z = W l)(HT:forall l, T (l+Z.of_nat N)%Z = T l)(HL:Lam (Z.of_nat N) = (1,2,3)%nat).
Notation Per := (Reseau10.Per T N).
Lemma Per0j : 0<Per.
Proof. assert (Q0: forall m:nat, INR m*tm<=tz (Z.of_nat m)). { induction m as [|m IH]. simpl. rewrite (tz0 T). lra. rewrite S_INR. replace (Z.of_nat (S m)) with (Z.of_nat m+1)%Z by lia. pose proof (tzij (Z.of_nat m)). lra. }
 pose proof (Q0 N) as k. assert (0<INR N) by (apply lt_0_INR; lia). unfold Per. nra. Qed.
Lemma tz_perj l : tz (l+Z.of_nat N)%Z = tz l+Per.
Proof. revert l. apply Zind2. rewrite (tz0 T),Z.add_0_l. unfold Per. lra. intro l. pose proof (tz_S T l) as a. pose proof (tz_S T (l+Z.of_nat N)%Z) as b. replace (l+Z.of_nat N+1)%Z with (l+1+Z.of_nat N)%Z in b by lia. rewrite HT in b. lra. Qed.
Lemma pas6_injj k a b : lt2 k -> pas6 a k = pas6 b k -> a = b. Proof. intros H E. rewrite <- (pas6_inv a k H),<- (pas6_inv b k H). now rewrite E. Qed.
Lemma Lam_perj l : Lam (l+Z.of_nat N)%Z = Lam l.
Proof. revert l. apply Zind2. rewrite Z.add_0_l,HL. reflexivity. intro l. replace (l+1+Z.of_nat N)%Z with (l+Z.of_nat N+1)%Z by lia. rewrite !Lam_Sj,HK. split. now intros ->. apply pas6_injj,kt2j. Qed.
Theorem Q_perj : exists c s, c^2+s^2 = 1 /\ forall t, Q (t+Per) = rot c s (Q t).
Proof. destruct (proj1 (proj2 (proj2 (proj2 Qj_ok))) N) as [c [s [cs E]]]. exists c,s. split; auto. replace (tt6 Tf N) with Per in E by apply (tz_pos T). rewrite Pm_act in E.
 assert (Tk: tous2 (deb6 kf N)) by (apply deb6_tous; intro; apply kt2j). rewrite act_id in E; auto. 2:{ rewrite <- im3_fs by auto. rewrite <- (Lam_n K). exact HL. }
 unfold wf in E. pose proof (HW 0%Z) as w0. rewrite Z.add_0_l in w0. rewrite w0,<- (proj1 (proj2 Qj_ok)) in E. intro t. set (B := Rabs t+1).
 pose proof (sol_dec 1 Q (Per-B) (Per+B) (-Per) (proj1 Qj_ok _ _)) as S1. replace (Per-B+-Per) with (-B) in S1 by ring. replace (Per+B+-Per) with B in S1 by ring.
 pose proof (sol_rot 1 c s Q (-B) B cs (proj1 Qj_ok _ _)) as S2. pose proof (unicite _ _ (-B) B 0 S1 S2 ltac:(unfold B; pose proof (Rabs_pos t); lra)) as U. cbv beta in U. replace (t+Per) with (t- -Per) by ring. apply U.
 replace (0- -Per) with Per by ring. exact E. unfold B; pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra. Qed.
End Z.
