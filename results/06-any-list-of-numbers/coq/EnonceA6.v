(* Resultat VI, theoreme A : a partir d'un atlas de maillons, pour tout n >= 4, une choregraphie dont la suite d'alignements est W(n). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin6 Real6 Suite6 Mots6 Blocs6 Blc6 EnonceB6.
Import ListNotations. Open Scope R_scope.
(* les trois corps parcourent la meme courbe, a P d'ecart : q1(t+P) = q3(t), q3(t+P) = q2(t), q2(t+P) = q1(t) *)
Definition choregraphie (q:mouvement) (P:R) := 0<P /\ forall t, (x1 q (t+P) = x3 q t /\ y1 q (t+P) = y3 q t) /\ (x3 q (t+P) = x2 q t /\ y3 q (t+P) = y2 q t) /\ (x2 q (t+P) = x1 q t /\ y2 q (t+P) = y1 q t).
(* act ne depend que de la permutation *)
Lemma tresse y : pm 2 (pm 1 (pm 2 y)) = pm 1 (pm 2 (pm 1 y)). Proof. et; unfold pm,ng; ring. Qed.
Definition canon (s:et3) : list nat := match s with
 | (1,2,3)%nat => [] | (3,2,1)%nat => [1%nat] | (1,3,2)%nat => [2%nat] | (2,3,1)%nat => [2;1]%nat | (3,1,2)%nat => [1;2]%nat | _ => [1;2;1]%nat end.
Definition six (s:et3) := In s [(1,2,3);(3,2,1);(1,3,2);(2,3,1);(3,1,2);(2,1,3)]%nat.
Lemma im3_cons k r : im3 (k::r) = map3 (tau k) (im3 r). Proof. reflexivity. Qed.
Lemma act_canon ks : tous2 ks -> six (im3 ks) /\ forall y, act ks y = act (canon (im3 ks)) y.
Proof. induction ks as [|k r IH]; intro H. split. left; reflexivity. reflexivity. destruct (IH ltac:(intros x Hx; apply H; now right)) as [I1 I2]. rewrite im3_cons. cbn [act]. assert (Hk: lt2 k) by (apply H; now left). clear IH H.
 destruct (im3 r) as [[a b] c]. unfold six in I1. simpl in I1. destruct Hk as [-> | ->]; repeat (destruct I1 as [I1|I1]; [injection I1 as <- <- <-; split; [unfold six; simpl; auto 10|]; intro y; rewrite I2; cbn [map3 tau canon act]; rewrite ?pm_pm; try reflexivity; try (rewrite <- tresse; rewrite ?pm_pm; reflexivity); try (rewrite tresse; rewrite ?pm_pm; reflexivity)|]); destruct I1. Qed.
Lemma act_im a b y : tous2 a -> tous2 b -> im3 a = im3 b -> act a y = act b y. Proof. intros Ha Hb E. now rewrite (proj2 (act_canon a Ha)),(proj2 (act_canon b Hb)),E. Qed.
Lemma im3_fs ks : tous2 ks -> im3 ks = fs (1,2,3)%nat ks.
Proof. induction ks as [|k r IH] using rev_ind; intro H; auto. rewrite im3_S by (apply H; apply in_or_app; right; now left). rewrite fs_app,<- IH by (intros x Hx; apply H; apply in_or_app; now left). reflexivity. Qed.
Lemma act_rev ks y : act (List.rev ks) (act ks y) = y. Proof. induction ks as [|k r IH]; auto. cbn [List.rev act]. rewrite act_app. cbn [act]. now rewrite pm_pm. Qed.
Lemma act_rev' ks y : act ks (act (List.rev ks) y) = y. Proof. rewrite <- (rev_involutive ks) at 1. apply act_rev. Qed.
Lemma ren_act ks y : tous2 ks -> ren (act ks y) = act (map (fun k => 3-k)%nat ks) (ren y).
Proof. induction ks as [|k r IH]; intro H; auto. cbn [act map]. rewrite ren_pm by (apply H; now left). f_equal. apply IH. intros x Hx; apply H; now right. Qed.
Lemma tous2_app a b : tous2 a -> tous2 b -> tous2 (a++b). Proof. intros Ha Hb k Hk. apply in_app_or in Hk. destruct Hk; auto. Qed.
Lemma tous2_rev a : tous2 a -> tous2 (List.rev a). Proof. intros H k Hk. apply H. now apply in_rev. Qed.
Lemma tous2_c a : tous2 a -> tous2 (map (fun k => 3-k)%nat a). Proof. intros H k Hk. apply in_map_iff in Hk. destruct Hk as [x [<- Hx]]. destruct (H x Hx) as [-> | ->]; [right|left]; reflexivity. Qed.
Lemma t2_2 : tous2 [2%nat]. Proof. intros k [<-|[]]. now right. Qed.
Lemma t2_212 : tous2 ([2;1]++[2])%nat. Proof. intros k [<-|[<-|[<-|[]]]]; [now right|now left|now right]. Qed.
Lemma rC_rC c : rC (rC c) = c. Proof. apply functional_extensionality; intro z. unfold rC. now rewrite sw_sw,RR_RR. Qed.
Section ThA.
Variables (cP cQ:nat->v4->v4) (NP NQ:nat->v4->v4->R->i5->R) (TP TQ:nat->R->R) (tm:R).
Hypothesis t0m : 0<tm.
Hypothesis MP : forall i, (i<nP)%nat -> maillon tm (kP i) (cP i) (cP (S i)) (NP i) (TP i).
Hypothesis MQ : forall i, (i<nQ)%nat -> maillon tm (kQ i) (cQ i) (cQ (S i)) (NQ i) (TQ i).
Hypotheses (B0:cQ O = cP O)(SB:rC (cP O) = cP O)(SA:rC (cP nP) = cP nP)(SK:rC (cQ nQ) = cQ nQ).
Variable n:nat. Hypothesis Hn : (4<=n)%nat.
Definition blA (j:Z) := per n.
Definition mA := (122+16*n)%nat.
Lemma blA_ne j : blA j<>[]. Proof. intro E. pose proof (len_per n Hn) as q. unfold blA in E. rewrite E in q. simpl in q. lia. Qed.
Definition tyA := cat lt6 (LP 0) blA.
Lemma HbA l : bon6 (tyA l). Proof. apply (cat_bon blA (LQ 92) blA_ne). intro; apply per_ok. Qed.
Lemma HcA l : comp6 (tyA l) (tyA (l+1)%Z). Proof. apply (cat_comp blA (LQ 92) blA_ne); intro; apply per_ok. Qed.
Lemma ddA j : dd lt6 blA j = (j*Z.of_nat mA)%Z.
Proof. assert (HD: forall j, dd lt6 blA (j+1)%Z = (dd lt6 blA j+Z.of_nat mA)%Z). { intro k. rewrite dd_S. unfold len,blA. now rewrite len_per. }
 destruct (Z_le_dec 0 j) as [H|H]. - replace j with (Z.of_nat (Z.to_nat j)) by lia. generalize (Z.to_nat j) as m. induction m as [|m IH]. reflexivity. replace (Z.of_nat (S m)) with (Z.of_nat m+1)%Z by lia. rewrite HD,IH. lia.
 - replace j with (-Z.of_nat (Z.to_nat (-j)))%Z by lia. generalize (Z.to_nat (-j)) as m. induction m as [|m IH]. reflexivity. pose proof (HD (-Z.of_nat (S m))%Z) as q. replace (-Z.of_nat (S m)+1)%Z with (-Z.of_nat m)%Z in q by lia. lia. Qed.
Lemma tyA_ok j i : (i<mA)%nat -> tyA (j*Z.of_nat mA+Z.of_nat i)%Z = nth i (per n) (LP 0).
Proof. intro H. unfold tyA. rewrite <- ddA. rewrite (cat_ok lt6 (LP 0) blA blA_ne j i). reflexivity. unfold blA. now rewrite len_per. Qed.
Lemma decA l : exists j i, (i<mA)%nat /\ l = (j*Z.of_nat mA+Z.of_nat i)%Z.
Proof. assert (M: (0<Z.of_nat mA)%Z) by (unfold mA; lia). exists (l/Z.of_nat mA)%Z,(Z.to_nat (l mod Z.of_nat mA)). pose proof (Z.div_mod l (Z.of_nat mA) ltac:(lia)). pose proof (Z.mod_pos_bound l (Z.of_nat mA) M). split; lia. Qed.
Lemma ty_m l : tyA (l+Z.of_nat mA)%Z = tyA l.
Proof. destruct (decA l) as [j [i [Hi ->]]]. replace (j*Z.of_nat mA+Z.of_nat i+Z.of_nat mA)%Z with ((j+1)*Z.of_nat mA+Z.of_nat i)%Z by lia. now rewrite !tyA_ok. Qed.
Lemma per_rev : List.rev (per n) = map rv6 (per n).
Proof. unfold per. rewrite !rev_app_distr,rep_rev,!map_app,rep_map. replace (List.rev aller) with (map rv6 retour) by (vm_compute; reflexivity). replace (List.rev tour) with (map rv6 tour) by (vm_compute; reflexivity). replace (List.rev retour) with (map rv6 aller) by (vm_compute; reflexivity). now rewrite <- app_assoc. Qed.
Lemma ty_r l : tyA (-1-l)%Z = rv6 (tyA l).
Proof. destruct (decA l) as [j [i [Hi ->]]]. replace (-1-(j*Z.of_nat mA+Z.of_nat i))%Z with ((-j-1)*Z.of_nat mA+Z.of_nat (mA-1-i))%Z by lia. rewrite !tyA_ok by lia. pose proof (len_per n Hn) as LP0. fold mA in LP0.
 rewrite <- (map_nth rv6). rewrite (nth_indep _ (rv6 (LP 0)) (LP 0)) by (rewrite map_length; lia). rewrite <- per_rev. rewrite rev_nth by lia. f_equal. lia. Qed.
Notation Nt := (Nt NP NQ). Notation Tt := (Tt TP TQ). Notation gau := (gau cP cQ). Notation dro := (dro cP cQ).
Lemma Nt_r a z z' t i : Nt (rv6 a) z z' t i = Nt a (sw z') (sw z) t (io i).
Proof. destruct a; cbn [rv6 Chemin6.Nt]; unfold rN; auto; rewrite !sw_sw; destruct i; reflexivity. Qed.
Lemma dro_r a : dro (rv6 a) = rC (gau a). Proof. destruct a; cbn [rv6 Chemin6.dro Chemin6.gau]; auto; now rewrite rC_rC. Qed.
Lemma Tt_r a : Tt (rv6 a) = Tt a. Proof. destruct a; reflexivity. Qed.
Section Z.
Variables (z:Z->v4) (s:Z->R).
Notation Sol6 := (solch Z (fun l => l+1)%Z (fun l => Nt (tyA l))).
Hypothesis HZ : Sol6 z s.
Lemma uni z' s' : Sol6 z' s' -> (forall l, z l = z' l) /\ forall l, s l = s' l.
Proof. exact (chaine_unique Z (fun l => l+1)%Z (fun l => l-1)%Z npz tm (fun l => kt kP kQ (tyA l)) (fun l => gau (tyA l)) (fun l => Nt (tyA l)) (fun l => Tt (tyA l)) (maillon_l kP kQ cP cQ NP NQ TP TQ tm MP MQ B0 SB SA SK tyA HbA HcA) z s z' s' HZ). Qed.
Lemma z_m : (forall l, z l = z (l+Z.of_nat mA)%Z) /\ forall l, s l = s (l+Z.of_nat mA)%Z.
Proof. apply (uni (fun l => z (l+Z.of_nat mA)%Z) (fun l => s (l+Z.of_nat mA)%Z)). destruct HZ as [a b c]. constructor; auto. intros l i. replace (l+1+Z.of_nat mA)%Z with (l+Z.of_nat mA+1)%Z by lia. rewrite <- (ty_m l). apply c. Qed.
Lemma z_r : (forall l, z l = sw (z (-l)%Z)) /\ forall l, s l = s (-1-l)%Z.
Proof. apply (uni (fun l => sw (z (-l)%Z)) (fun l => s (-1-l)%Z)). destruct HZ as [a b c]. constructor; auto. intro l. now apply sw_bx. intros l i. set (l' := (-1-l)%Z). replace (tyA l) with (rv6 (tyA l')) by (unfold l'; rewrite <- ty_r; f_equal; lia). rewrite Nt_r,!sw_sw.
 replace (-(l+1))%Z with l' by (unfold l'; lia). replace (-l)%Z with (l'+1)%Z by (unfold l'; lia). rewrite c. replace i with (io (io i)) at 2 by (destruct i; reflexivity). symmetry. rewrite <- (own_sw (z l') (z (l'+1)%Z)). now replace (io (io (io i))) with (io i) by (destruct i; reflexivity). Qed.
Notation Wz := (Wz cP cQ tyA z). Notation tz := (tz TP TQ tyA s).
Lemma centre l : tyA (l-1)%Z = rv6 (tyA l) -> z l = sw (z l) -> RR (Wz l) = Wz l.
Proof. intros H1 H2. unfold Chemin6.Wz. assert (E: gau (tyA l) = rC (gau (tyA l))). { rewrite <- dro_r,<- H1. symmetry. pose proof (comp_ch cP cQ B0 SB SA SK _ _ (HbA (l-1)%Z) (HcA (l-1)%Z)) as q. replace (l-1+1)%Z with l in q by lia. exact q. }
 transitivity (RR (rC (gau (tyA l)) (z l))). now rewrite <- E. unfold rC. rewrite RR_RR. now rewrite <- H2. Qed.
Definition cA := Z.of_nat (61+8*n).
Lemma cA2 : (cA+cA = Z.of_nat mA)%Z. Proof. unfold cA,mA. lia. Qed.
Lemma W0s : RR (Wz 0%Z) = Wz 0%Z. Proof. apply centre. exact (ty_r 0). exact (proj1 z_r 0%Z). Qed.
Lemma Wcs : RR (Wz cA) = Wz cA.
Proof. apply centre. - rewrite <- ty_r. rewrite <- (ty_m (-1-cA)%Z). f_equal. pose proof cA2. lia. - rewrite (proj1 z_r cA) at 1. rewrite (proj1 z_m (-cA)%Z). f_equal. f_equal. pose proof cA2. lia. Qed.
Lemma tzS l : tz (l+1)%Z = tz l+Tt (tyA l) (s l). Proof. apply tz_S. Qed.
Lemma tz0 : tz 0%Z = 0. Proof. reflexivity. Qed.
Lemma Zind2 (P:Z->Prop) : P 0%Z -> (forall l, P l <-> P (l+1)%Z) -> forall l, P l.
Proof. intros H0 HS l. destruct (Z_le_dec 0 l) as [H|H]. - replace l with (Z.of_nat (Z.to_nat l)) by lia. generalize (Z.to_nat l) as m. induction m as [|m IH]; auto. replace (Z.of_nat (S m)) with (Z.of_nat m+1)%Z by lia. exact (proj1 (HS _) IH).
 - replace l with (-Z.of_nat (Z.to_nat (-l)))%Z by lia. generalize (Z.to_nat (-l)) as m. induction m as [|m IH]; auto. apply (proj2 (HS _)). now replace (-Z.of_nat (S m)+1)%Z with (-Z.of_nat m)%Z by lia. Qed.
Lemma tz_r l : tz (-l)%Z = -tz l.
Proof. revert l. apply Zind2. rewrite tz0. simpl. rewrite tz0. lra. intro l. pose proof (tzS l) as a. pose proof (tzS (-(l+1))%Z) as b. replace (-(l+1)+1)%Z with (-l)%Z in b by lia. replace (-(l+1))%Z with (-1-l)%Z in b at 2 3 by lia. rewrite ty_r,Tt_r,<- (proj2 z_r) in b. lra. Qed.
Lemma tz_m l : tz (l+Z.of_nat mA)%Z = tz l+tz (Z.of_nat mA).
Proof. revert l. apply Zind2. rewrite tz0,Z.add_0_l. lra. intro l. pose proof (tzS l) as a. pose proof (tzS (l+Z.of_nat mA)%Z) as b. replace (l+Z.of_nat mA+1)%Z with (l+1+Z.of_nat mA)%Z in b by lia. rewrite ty_m,<- (proj2 z_m) in b. lra. Qed.
Lemma tz_c : tz cA+tz cA = tz (Z.of_nat mA). Proof. pose proof (tz_m (-cA)%Z) as q. rewrite tz_r in q. replace (-cA+Z.of_nat mA)%Z with cA in q by (pose proof cA2; lia). lra. Qed.
Notation Q := (Qz cP cQ TP TQ tyA z s).
Notation kf := (kf kP kQ tyA). Notation Tf := (Tf TP TQ tyA s). Notation wf := (wf cP cQ tyA z).
Lemma Qok : (forall A B, sol 1 Q A B) /\ Q 0 = S6 (Wz 0%Z) /\ (forall l, exists c a, c^2+a^2 = 1 /\ Q (tt6 Tf l) = rot c a (Pm kf l (S6 (wf l)))).
Proof. destruct (Qz_ok kP kQ cP cQ NP NQ TP TQ tm t0m MP MQ B0 SB SA SK tyA HbA HcA z s HZ) as [a [b [_ [c _]]]]. auto. Qed.
Lemma Wpos l : 0<Wz l K1 /\ 0<Wz l K2. Proof. destruct (vol_l kP kQ cP cQ NP NQ TP TQ tm MP MQ B0 SB SA SK tyA HbA HcA z s HZ l) as [_ [[a [b _]] _]]. auto. Qed.
Lemma sym0 t : Q (-t) = ren (Q t).
Proof. destruct Qok as [S [E _]]. pose proof (sol_ren Q (-(Rabs t+1)) (Rabs t+1) (S _ _)) as S2. rewrite Ropp_involutive in S2. assert (U: ren (Q (-(-t))) = Q (-t)).
 { apply (unicite (fun t => ren (Q (-t))) Q (-(Rabs t+1)) (Rabs t+1) 0 S2 (S _ _)). pose proof (Rabs_pos t). lra. rewrite Ropp_0,E,ren_S6 by apply Wpos. now rewrite W0s. pose proof (Rle_abs t). pose proof (Rle_abs (-t)). rewrite Rabs_Ropp in *. lra. }
 rewrite <- U. now rewrite Ropp_involutive. Qed.
Definition Gc := deb6 kf (61+8*n).
Lemma kf2 l : lt2 (kf l). Proof. apply kt0_lt2,HbA. Qed.
Lemma Gc2 : tous2 Gc. Proof. apply deb6_tous. intro; apply kf2. Qed.
Lemma symc t : Q (tz cA+t) = act Gc (ren (act (List.rev Gc) (Q (tz cA-t)))).
Proof. destruct Qok as [S [_ F]]. set (T := tz cA). assert (ET: T = tt6 Tf (61+8*n)) by (unfold T,cA; apply tz_pos). destruct (F (61+8*n)%nat) as [c [a [cs E]]]. rewrite <- ET in E. rewrite Pm_act in E. fold Gc in E.
 set (B := Rabs t+1). pose proof (sol_dec 1 Q (T-B) (T+B) (-T) (S _ _)) as S1. replace (T-B+-T) with (-B) in S1 by ring. replace (T+B+-T) with B in S1 by ring.
 assert (S2: sol 1 (fun t => Q (T-t)) (-B) B -> False \/ True) by auto. clear S2.
 pose proof (act_sol (List.rev Gc) _ _ _ S1) as S2. pose proof (sol_ren _ _ _ S2) as S3. rewrite Ropp_involutive in S3. pose proof (act_sol Gc _ _ _ S3) as S4. cbv beta in S4.
 assert (Bt: -B<t<B) by (unfold B; pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra).
 pose proof (unicite _ _ (-B) B 0 S1 S4 ltac:(unfold B; pose proof (Rabs_pos t); lra)) as U. cbv beta in U. rewrite <- (Rplus_comm t). replace (t+T) with (t- -T) by ring. replace (T-t) with (-t- -T) by ring. apply U; auto.
 replace (-0- -T) with T by ring. replace (0- -T) with T by ring. rewrite E,act_rot,act_rev,ren_rot,ren_S6 by apply Wpos. change (wf (61+8*n)) with (Wz cA). now rewrite Wcs,act_rot. Qed.
Definition Pi6 := Gc++map (fun k => 3-k)%nat (List.rev Gc).
Lemma Pi2 : tous2 Pi6. Proof. apply tous2_app. apply Gc2. apply tous2_c,tous2_rev,Gc2. Qed.
Lemma tour_complet t : Q (t+tz (Z.of_nat mA)) = act Pi6 (Q t).
Proof. rewrite <- tz_c. replace (t+(tz cA+tz cA)) with (tz cA+(t+tz cA)) by ring. rewrite symc. replace (tz cA-(t+tz cA)) with (-t) by ring. rewrite sym0. unfold Pi6. rewrite act_app. f_equal. rewrite ren_act by apply tous2_rev,Gc2. now rewrite ren_ren. Qed.
(* la permutation d'un tour complet *)
Lemma deb6_nth ks m d : forall i, (i<m)%nat -> nth i (deb6 ks m) d = ks i.
Proof. induction m as [|m IH]; intros i Hi. lia. cbn [deb6]. assert (Ld: length (deb6 ks m) = m) by (clear; induction m; simpl; auto; rewrite app_length; simpl; lia). destruct (Nat.eq_dec i m) as [->|N]. rewrite app_nth2 by lia. now rewrite Ld,Nat.sub_diag. rewrite app_nth1 by lia. apply IH. lia. Qed.
Lemma deb6_len ks m : length (deb6 ks m) = m. Proof. induction m; simpl; auto. rewrite app_length. simpl. lia. Qed.
Lemma kf_per i : (i<mA)%nat -> kf i = nth i (ksp n) 0%nat.
Proof. intro H. unfold Chemin6.kf,ksp. pose proof (tyA_ok 0 i H) as q. rewrite Z.mul_0_l,Z.add_0_l in q. rewrite q. rewrite (nth_indep _ 0%nat (kt0 (LP 0))) by (rewrite map_length,len_per; auto). now rewrite map_nth. Qed.
Lemma kf_r i : (i<mA)%nat -> kf (mA-1-i)%nat = (3-kf i)%nat.
Proof. intro H. unfold Chemin6.kf. replace (tyA (Z.of_nat (mA-1-i))) with (rv6 (tyA (Z.of_nat i))). 2:{ rewrite <- ty_r,<- ty_m. f_equal. lia. } pose proof (kt0_lt2 _ (HbA (Z.of_nat i))) as q. unfold kt0 in q. destruct (tyA (Z.of_nat i)) as [j|j|j|j]; cbn [rv6 kt] in *; auto; destruct q as [q|q]; lia. Qed.
Lemma Pi_ksp : Pi6 = ksp n.
Proof. unfold Pi6. assert (E: ksp n = deb6 kf mA). { apply (nth_ext _ _ 0%nat 0%nat). rewrite deb6_len. unfold ksp. rewrite map_length. now apply len_per. intros i Hi. unfold ksp in Hi. rewrite map_length,len_per in Hi by auto. rewrite deb6_nth by exact Hi. symmetry. now apply kf_per. }
 rewrite E. assert (Lg: length Gc = (61+8*n)%nat) by apply deb6_len. apply (nth_ext _ _ 0%nat 0%nat). rewrite app_length,map_length,rev_length,Lg,deb6_len. unfold mA. lia.
 intros i Hi. rewrite app_length,map_length,rev_length,Lg in Hi. rewrite deb6_nth by (unfold mA; lia). destruct (Nat.lt_ge_cases i (61+8*n)) as [H|H].
 - rewrite app_nth1 by lia. unfold Gc. now rewrite deb6_nth. - rewrite app_nth2 by lia. rewrite Lg. set (i' := (i-(61+8*n))%nat). rewrite (nth_indep _ 0%nat (3-0)%nat) by (rewrite map_length,rev_length,Lg; unfold i'; lia). rewrite (map_nth (fun k => 3-k)%nat). rewrite rev_nth by (rewrite Lg; unfold i'; lia). rewrite Lg. unfold Gc. rewrite deb6_nth by (unfold i'; lia).
   rewrite <- kf_r by (unfold i',mA; lia). f_equal. unfold i',mA. lia. Qed.
Lemma im_Pi : im3 Pi6 = (3,1,2)%nat.
Proof. rewrite im3_fs by apply Pi2. rewrite Pi_ksp. pose proof (proj2 (lets_per n Hn)) as q. change (1,3,2)%nat with (map3 (tau 2) (1,2,3)%nat) in q. rewrite fs_map in q. destruct (fs (1,2,3)%nat (ksp n)) as [[a b] c] eqn:E.
 assert (S6x: six (a,b,c)) by (rewrite <- E,<- Pi_ksp,<- im3_fs by apply Pi2; apply act_canon,Pi2). unfold six in S6x. simpl in S6x. unfold map3 in q. repeat (destruct S6x as [S6x|S6x]; [injection S6x as <- <- <-; first [reflexivity|discriminate q]|]). destruct S6x. Qed.
(* la solution renommee *)
Notation Qg := (Qg6 cP cQ TP TQ tyA z s [2%nat]).
Lemma Qg_tour t : Qg (t+tz (Z.of_nat mA)) = act [2;1]%nat (Qg t).
Proof. unfold Qg6. rewrite tour_complet. rewrite <- !act_app. rewrite (proj2 (act_canon ([2%nat]++Pi6) (tous2_app _ _ t2_2 Pi2))). rewrite (proj2 (act_canon ([2;1]++[2])%nat t2_212)).
 change ([2%nat]++Pi6) with (2%nat::Pi6). rewrite im3_cons,im_Pi. reflexivity. Qed.
Lemma chor : choregraphie (mv 1 Qg) (tz (Z.of_nat mA)).
Proof. split. { pose proof (tz_inc kP kQ cP cQ NP NQ TP TQ tm MP MQ B0 SB SA SK tyA HbA HcA z s HZ) as I. assert (K: forall m:nat, INR m*tm<=tz (Z.of_nat m)). { induction m as [|m IH]. simpl. rewrite tz0. lra. rewrite S_INR. replace (Z.of_nat (S m)) with (Z.of_nat m+1)%Z by lia. pose proof (I (Z.of_nat m)). lra. }
  pose proof (K mA) as k. assert (0<INR mA) by (apply lt_0_INR; unfold mA; lia). nra. }
 intro t. assert (B: bon (Qg t)). { unfold Qg6. apply act_bon. apply (proj1 Qok (t-1) (t+1)). lra. } destruct B as [_ [h1 [h2 _]]]. unfold mv; cbn [x1 y1 x2 y2 x3 y3]. rewrite Qg_tour. cbn [act]. unfold pm,ng. rewrite h1,h2. repeat split; field. Qed.
End Z.
(* les lettres *)
Section L.
Variable L:Z->et3. Hypotheses (L0:L 0%Z = (1,3,2)%nat)(LS:forall l, L (l+1)%Z = pas6 (L l) (kt0 (tyA l))).
Lemma L_m l : L (l+Z.of_nat mA)%Z = map3 s_ (L l).
Proof. revert l. apply Zind2. - rewrite L0. destruct (avance L (fun l => kt0 (tyA l)) LS (ksp n) 0) as [E _]. intros i Hi. unfold ksp in Hi. rewrite map_length,len_per in Hi by auto. exact (kf_per i Hi). replace (length (ksp n)) with mA in E by (unfold ksp; now rewrite map_length,len_per). rewrite E,L0. rewrite (proj2 (lets_per n Hn)). reflexivity.
 - intro l. replace (l+1+Z.of_nat mA)%Z with (l+Z.of_nat mA+1)%Z by lia. rewrite !LS,ty_m. split. intros ->. apply pas6_map. intro E. rewrite <- pas6_map in E. apply (pas6_inj _ _ _ (kt0_lt2 _ (HbA l)) E). Qed.
Lemma L_lettre l : tiers3 (L l) = sig (W_ n) (l+Z.of_nat (16*n+60))%Z.
Proof. set (sg := fun l => sig (W_ n) (l+Z.of_nat (16*n+60))%Z). change (tiers3 (L l) = sg l).
 assert (P1: forall l, tiers3 (L (l+Z.of_nat mA)%Z) = s_ (tiers3 (L l))) by (intro k; rewrite L_m; destruct (L k) as [[a b] c]; reflexivity).
 assert (P2: forall l, sg (l+Z.of_nat mA)%Z = s_ (sg l)). { intro k. unfold sg. replace (k+Z.of_nat mA+Z.of_nat (16*n+60))%Z with (k+Z.of_nat (16*n+60)+Z.of_nat (122+16*n))%Z by (unfold mA; lia). apply sig_W_s. }
 assert (P3: forall i, (i<mA)%nat -> tiers3 (L (Z.of_nat i+1)%Z) = sg (Z.of_nat i+1)%Z).
 { intros i Hi. destruct (avance L (fun l => kt0 (tyA l)) LS (ksp n) 0) as [_ E]. intros k Hk. unfold ksp in Hk. rewrite map_length,len_per in Hk by auto. exact (kf_per k Hk). specialize (E i). rewrite Z.add_0_l in E. rewrite E by (unfold ksp; now rewrite map_length,len_per). rewrite L0,(proj1 (lets_per n Hn)). unfold sg.
   assert (L61: length (skipn 61 mot_H) = 61%nat) by (vm_compute; reflexivity). pose proof (len_X n) as LX. destruct (Nat.lt_ge_cases i 61) as [H|H].
   - rewrite app_nth1 by lia. replace (Z.of_nat i+1+Z.of_nat (16*n+60))%Z with (0*Z.of_nat (122+16*n)+Z.of_nat (16*n+(61+i)))%Z by lia. rewrite sig_W by lia. rewrite sj_0. unfold X_. rewrite app_nth2 by (rewrite rep_len; change (length mot_w) with 16%nat; lia). rewrite rep_len. change (length mot_w) with 16%nat. replace (16*n+(61+i)-n*16)%nat with (61+i)%nat by lia.
     rewrite <- (firstn_skipn 61 mot_H) at 2. rewrite app_nth2 by (rewrite firstn_length; change (length mot_H) with 122%nat; lia). f_equal. rewrite firstn_length. change (length mot_H) with 122%nat. lia.
   - rewrite app_nth2 by lia. rewrite L61. replace (Z.of_nat i+1+Z.of_nat (16*n+60))%Z with (1*Z.of_nat (122+16*n)+Z.of_nat (i-61))%Z by lia. unfold mA in Hi. rewrite sig_W by lia. change (sj 1 (nth (i-61) (X_ n) 0%nat)) with (s_ (nth (i-61) (X_ n) 0%nat)). rewrite nth_map0. 2:{ rewrite app_length,rep_len,firstn_length. change (length mot_w) with 16%nat. change (length mot_H) with 122%nat. lia. }
     f_equal. unfold X_. rewrite <- (firstn_skipn 61 mot_H) at 2. rewrite app_assoc. rewrite (app_nth1 (rep n mot_w++firstn 61 mot_H)). reflexivity. rewrite app_length,rep_len,firstn_length. change (length mot_w) with 16%nat. change (length mot_H) with 122%nat. lia. }
 assert (P4: forall j:Z, forall i, (i<mA)%nat -> tiers3 (L (j*Z.of_nat mA+(Z.of_nat i+1))%Z) = sg (j*Z.of_nat mA+(Z.of_nat i+1))%Z).
 { intros j i Hi. revert j. apply Zind2. now apply P3. intro j. replace ((j+1)*Z.of_nat mA+(Z.of_nat i+1))%Z with (j*Z.of_nat mA+(Z.of_nat i+1)+Z.of_nat mA)%Z by lia. rewrite P1,P2. split. congruence. intro E. rewrite <- (s3 (tiers3 _)),<- (s3 (sg _)),E. reflexivity. }
 destruct (decA (l-1)%Z) as [j [i [Hi E]]]. replace l with (j*Z.of_nat mA+(Z.of_nat i+1))%Z by lia. now apply P4. Qed.
End L.
Theorem thA : exists (q:mouvement) (P:R), solution_globale 1 1 1 q /\ choregraphie q P /\
 exists tau:Z->R, (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (122+16*n))%Z = tau l+P) /\ (forall l, type (sig (W_ n) l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ sig (W_ n) l = k).
Proof. destruct (chaine_ex kP kQ cP cQ NP NQ TP TQ tm MP MQ B0 SB SA SK tyA HbA HcA) as [z [s HZ]]. pose proof t2_2 as Hg.
 pose proof (Qg_glob kP kQ cP cQ NP NQ TP TQ tm t0m MP MQ B0 SB SA SK tyA HbA HcA z s HZ [2%nat]) as G.
 pose proof (Lam_S kP kQ cP cQ NP NQ TP TQ tm MP MQ B0 SB SA SK tyA HbA HcA z s HZ [2%nat]) as LS. pose proof (Lam_0 kP kQ tyA [2%nat]) as L0. change (im3 [2%nat]) with (1,3,2)%nat in L0.
 pose proof (L_lettre (Lam kP kQ tyA [2%nat]) L0 LS) as LL. pose proof (chor z s HZ) as C.
 set (tz := tz TP TQ tyA s) in *. set (q := mv 1 (Qg6 cP cQ TP TQ tyA z s [2%nat])) in *. exists q,(tz (Z.of_nat mA)). split; auto. split; auto. set (e := Z.of_nat (16*n+60)) in *. exists (fun l => tz (l-e)%Z).
 assert (TI: forall l, tz l+tm<=tz (l+1)%Z) by exact (tz_inc kP kQ cP cQ NP NQ TP TQ tm MP MQ B0 SB SA SK tyA HbA HcA z s HZ).
 assert (BQ: forall t, bon (Qg6 cP cQ TP TQ tyA z s [2%nat] t)) by (intro t; exact (bonQg kP kQ cP cQ NP NQ TP TQ tm t0m MP MQ B0 SB SA SK tyA HbA HcA z s HZ [2%nat] t)).
 assert (LO: forall l, typ (sig (W_ n) (l+e)%Z) (Qg6 cP cQ TP TQ tyA z s [2%nat] (tz l))). { intro l. rewrite <- LL. exact (lettre_ok kP kQ cP cQ NP NQ TP TQ tm t0m MP MQ B0 SB SA SK tyA HbA HcA z s HZ [2%nat] Hg l). }
 split; [|split; [|split]].
 - intro l. pose proof (TI (l-e)%Z) as I. replace (l-e+1)%Z with (l+1-e)%Z in I by lia. lra.
 - intro l. replace (l+Z.of_nat (122+16*n)-e)%Z with (l-e+Z.of_nat mA)%Z by (unfold mA; lia). apply (tz_m z s HZ).
 - intro l. apply type_typ. lra. apply BQ. pose proof (LO (l-e)%Z) as q0. now replace (l-e+e)%Z with l in q0 by lia.
 - intros t k Ht. apply type_typ in Ht; [|lra|apply BQ]. destruct (decoupe tz tm t0m TI t) as [l [Hl1 Hl2]]. destruct (Req_dec (tz l) t) as [E|N].
   + exists (l+e)%Z. replace (l+e-e)%Z with l by lia. split; auto. apply (typ_unique (Qg6 cP cQ TP TQ tyA z s [2%nat] t)); auto. rewrite <- E. apply LO.
   + exfalso. apply (aire_entre kP kQ cP cQ NP NQ TP TQ tm t0m MP MQ B0 SB SA SK tyA HbA HcA z s HZ [2%nat] Hg l t). fold tz. lra. apply Ht. Qed.
End ThA.
