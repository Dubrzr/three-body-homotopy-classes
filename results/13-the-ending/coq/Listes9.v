(* Resultat IX, suite : a partir de l'arret, on dicte une suite quelconque d'entiers, finie ou infinie. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9.
Import ListNotations. Open Scope R_scope.
Lemma trv_rot c s y : trv (rot c s y) = rot c s (trv y). Proof. et; unfold trv,rot; ring. Qed.
Lemma trv_pm k y : trv (pm k y) = pm k (trv y). Proof. destruct k as [|[|[|[|k]]]]; auto; et; unfold trv,pm,ng; ring. Qed.
Lemma trv_act ks y : trv (act ks y) = act ks (trv y). Proof. induction ks; simpl; auto. now rewrite trv_pm,IHks. Qed.
Lemma pm3_ren y : pm 3 (ren y) = rot (-1) 0 (trv y).
Proof. rewrite trv_ren,rot_rot. replace (-1 * -1-0*0) with 1 by ring. replace (0 * -1+ -1*0) with 0 by ring. now rewrite rot_1. Qed.
(* ---- les suites de types ---- *)
Lemma rv_rv a : rv6 (rv6 a) = a. Proof. destruct a; reflexivity. Qed.
Lemma bon_rv a : bon6 a -> bon6 (rv6 a). Proof. destruct a; auto. Qed.
Lemma comp_rv a b : bon6 a -> bon6 b -> comp6 a b -> comp6 (rv6 b) (rv6 a).
Proof. destruct a as [i|i|i|i|]; cbn [bon6 comp6 rv6]; intros Ha Hb H.
 - destruct (Nat.eqb (S i) nP) eqn:E; subst b; cbn [rv6 comp6]. now rewrite E. reflexivity.
 - destruct (Nat.eqb (S i) nF) eqn:E; subst b; cbn [rv6 comp6]. apply Nat.eqb_eq in E. f_equal. lia. reflexivity.
 - destruct i as [|i]. destruct H as [-> | ->]; cbn [rv6 comp6]; auto. subst b. cbn [rv6 comp6]. destruct (Nat.eqb (S i) nP) eqn:E; auto. apply Nat.eqb_eq in E. unfold nP in *. lia.
 - destruct i as [|i]. destruct H as [-> | ->]; cbn [rv6 comp6]; auto. subst b. cbn [rv6 comp6]. destruct (Nat.eqb (S i) nF) eqn:E; auto. apply Nat.eqb_eq in E. unfold nF in *. lia.
 - subst b. cbn [rv6 comp6]. replace (S (nF-1)) with nF by (unfold nF; lia). now rewrite Nat.eqb_refl. Qed.
Lemma rv_eq_LB a : rv6 a = LB <-> a = LB. Proof. destruct a; cbn; split; congruence. Qed.
Section Mot.
Variable e : nat->nat.   (* e k : nombre de tours de plus au k-ieme paquet *)
Fixpoint pos (l:nat) : nat*nat := match l with O => (O,O) | S l => let (k,i) := pos l in if Nat.ltb (S i) (mR (e k)) then (k,S i) else (S k,O) end.
Definition mot (l:nat) : lt6 := let (k,i) := pos l in tyi (e k) i.
Fixpoint debut (k:nat) : nat := match k with O => O | S k => (debut k+mR (e k))%nat end.
Lemma mR1 n : (1<mR n)%nat. Proof. unfold mR,nF. lia. Qed.
Lemma pos_ok l : (snd (pos l)<mR (e (fst (pos l))))%nat /\ l = (debut (fst (pos l))+snd (pos l))%nat.
Proof. induction l as [|l [H E]]. cbn. pose proof (mR1 (e 0%nat)). split; lia. cbn [pos]. destruct (pos l) as [k i]. cbn [fst snd] in *. destruct (Nat.ltb (S i) (mR (e k))) eqn:B; cbn [fst snd].
 - apply Nat.ltb_lt in B. split; lia. - apply Nat.ltb_ge in B. cbn [debut]. pose proof (mR1 (e (S k))). split; lia. Qed.
Lemma debut_lt a b : (a<b)%nat -> (debut a+mR (e a)<=debut b)%nat. Proof. intro H. induction b as [|b IH]. lia. cbn [debut]. destruct (Nat.eq_dec a b) as [->|N]. lia. specialize (IH ltac:(lia)). lia. Qed.
Lemma pos_uni k i : (i<mR (e k))%nat -> pos (debut k+i) = (k,i).
Proof. intro H. destruct (pos_ok (debut k+i)) as [H1 E1]. destruct (pos (debut k+i)) as [k' i']. cbn [fst snd] in *. destruct (Nat.lt_trichotomy k k') as [q|[q|q]]. pose proof (debut_lt _ _ q). lia. subst k'. f_equal. lia. pose proof (debut_lt _ _ q). lia. Qed.
Lemma mot_0 : mot 0 = LB. Proof. reflexivity. Qed.
Lemma mot_bon l : bon6 (mot l). Proof. unfold mot. pose proof (pos_ok l) as [H _]. destruct (pos l) as [k i]. now apply tyi_bon. Qed.
Lemma mot_comp l : comp6 (mot l) (mot (S l)).
Proof. unfold mot. cbn [pos]. pose proof (pos_ok l) as [H _]. destruct (pos l) as [k i]. cbn [fst snd] in H. destruct (Nat.ltb (S i) (mR (e k))) eqn:B. - apply Nat.ltb_lt in B. now apply tyi_S.
 - apply Nat.ltb_ge in B. replace i with (mR (e k)-1)%nat by lia. exact (tyi_fin (e k)). Qed.
Lemma mot_LB l : mot l = LB <-> exists k, l = debut k.
Proof. unfold mot. pose proof (pos_ok l) as [H E]. destruct (pos l) as [k i] eqn:P. cbn [fst snd] in *. split.
 - intro L. destruct (Nat.eq_dec i 0) as [->|N]. exists k. lia. exfalso. apply (tyi_LB (e k) i). lia. exact L.
 - intros [k' K]. rewrite K in P. replace (debut k') with (debut k'+0)%nat in P by lia. rewrite pos_uni in P by (pose proof (mR1 (e k')); lia). injection P as <- <-. reflexivity. Qed.
End Mot.
(* suite infinie, symetrique autour du vol 0 *)
Definition tyI (w:nat->lt6) (l:Z) : lt6 := if Z.leb 0 l then w (Z.to_nat l) else rv6 (w (Z.to_nat (-l))).
(* suite periodique, symetrique autour du vol 0 et du vol M *)
Definition tyP (w:nat->lt6) (M:nat) (l:Z) : lt6 := let r := Z.to_nat (l mod (2*Z.of_nat M)) in if Nat.leb r M then w r else rv6 (w (2*M-r)%nat).
Section Sy.
Variable w : nat->lt6. Hypotheses (w0:w 0%nat = LB)(wb:forall l, bon6 (w l))(wc:forall l, comp6 (w l) (w (S l))).
Lemma tyI_bon l : bon6 (tyI w l). Proof. unfold tyI. destruct (Z.leb 0 l); auto using bon_rv. Qed.
Lemma tyI_comp l : comp6 (tyI w l) (tyI w (l+1)%Z).
Proof. unfold tyI. destruct (Z.leb 0 l) eqn:E. - apply Z.leb_le in E. replace (Z.leb 0 (l+1)) with true by (symmetry; apply Z.leb_le; lia). replace (Z.to_nat (l+1)) with (S (Z.to_nat l)) by lia. apply wc.
 - apply Z.leb_gt in E. destruct (Z.leb 0 (l+1)) eqn:E2. + apply Z.leb_le in E2. assert (l = -1)%Z by lia. subst l. change (Z.to_nat (-1+1)) with 0%nat. change (Z.to_nat (- -1)) with 1%nat. rewrite w0. change LB with (rv6 LB). rewrite <- w0. apply comp_rv; auto.
   + apply Z.leb_gt in E2. replace (Z.to_nat (-l)) with (S (Z.to_nat (-(l+1)))) by lia. apply comp_rv; auto. Qed.
Lemma tyI_sym l : tyI w (-l)%Z = rv6 (tyI w l).
Proof. unfold tyI. destruct (Z.leb 0 l) eqn:E; destruct (Z.leb 0 (-l)) eqn:E2; rewrite ?Z.leb_le,?Z.leb_gt in *; try lia. assert (l = 0)%Z by lia. subst l. cbn. now rewrite w0. now rewrite Z.opp_involutive. now rewrite rv_rv. Qed.
Lemma tyI_n n : tyI w (Z.of_nat n) = w n. Proof. unfold tyI. replace (Z.leb 0 (Z.of_nat n)) with true by (symmetry; apply Z.leb_le; lia). now rewrite Nat2Z.id. Qed.
Variable M : nat. Hypotheses (M1:(1<=M)%nat)(wM:w M = LB).
Notation D := (2*Z.of_nat M)%Z.
Lemma modD l : (0<=l mod D<D)%Z. Proof. apply Z.mod_pos_bound. lia. Qed.
Lemma tyP_bon l : bon6 (tyP w M l). Proof. unfold tyP. cbv zeta. destruct (Nat.leb _ M); auto using bon_rv. Qed.
Lemma tyP_per l j : tyP w M (l+j*D)%Z = tyP w M l. Proof. unfold tyP. rewrite Z.mod_add by lia. reflexivity. Qed.
Lemma tyP_i (r:nat) : (r<=M)%nat -> tyP w M (Z.of_nat r) = w r.
Proof. intro H. unfold tyP. rewrite Z.mod_small by lia. rewrite Nat2Z.id. replace (Nat.leb r M) with true by (symmetry; apply Nat.leb_le; lia). reflexivity. Qed.
Lemma tyP_i2 (r:nat) : (M<=r<=2*M)%nat -> tyP w M (Z.of_nat r) = rv6 (w (2*M-r)%nat).
Proof. intro H. destruct (Nat.eq_dec r (2*M)) as [->|N]. replace (Z.of_nat (2*M)) with (0+1*D)%Z by lia. rewrite tyP_per. change 0%Z with (Z.of_nat 0). rewrite tyP_i by lia. replace (2*M-2*M)%nat with 0%nat by lia. now rewrite w0.
 unfold tyP. rewrite Z.mod_small by lia. rewrite Nat2Z.id. destruct (Nat.leb r M) eqn:E; auto. apply Nat.leb_le in E. replace r with M by lia. replace (2*M-M)%nat with M by lia. now rewrite wM. Qed.
Lemma decD l : exists j r, (r<2*M)%nat /\ l = (Z.of_nat r+j*D)%Z.
Proof. exists (l/D)%Z,(Z.to_nat (l mod D)). pose proof (modD l). pose proof (Z.div_mod l D ltac:(lia)). split; lia. Qed.
Lemma tyP_comp l : comp6 (tyP w M l) (tyP w M (l+1)%Z).
Proof. destruct (decD l) as [j [r [H ->]]]. replace (Z.of_nat r+j*D+1)%Z with (Z.of_nat (S r)+j*D)%Z by lia. rewrite !tyP_per. destruct (Nat.lt_ge_cases r M) as [q|q]. - rewrite !tyP_i by lia. apply wc.
 - rewrite !tyP_i2 by lia. replace (2*M-r)%nat with (S (2*M-S r)) by lia. apply comp_rv; auto. Qed.
Lemma tyP_sym l : tyP w M (-l)%Z = rv6 (tyP w M l).
Proof. destruct (decD l) as [j [r [H ->]]]. replace (-(Z.of_nat r+j*D))%Z with (Z.of_nat (2*M-r)+(-j-1)*D)%Z by lia. rewrite !tyP_per. destruct (Nat.le_ge_cases r M) as [q|q]. rewrite tyP_i2,tyP_i by lia. f_equal. f_equal. lia. rewrite tyP_i,tyP_i2 by lia. now rewrite rv_rv. Qed.
Lemma tyP_symM l : tyP w M (D-l)%Z = rv6 (tyP w M l). Proof. replace (D-l)%Z with (-l+1*D)%Z by lia. rewrite tyP_per. apply tyP_sym. Qed.
End Sy.
(* ---- dynamique : tout centre de symetrie de la suite de vols est un arret ---- *)
Section Dy.
Variables (kP kF:nat->nat) (cP cF:nat->v4->v4) (NP NF:nat->v4->v4->R->i5->R) (NB:v4->v4->R->i5->R) (TP TF:nat->R->R) (TB:R->R) (tm:R).
Hypothesis t0m : 0<tm.
Hypothesis MP : forall i, (i<nP)%nat -> maillon tm (kP i) (cP i) (cP (S i)) (NP i) (TP i).
Hypothesis MF : forall i, (i<nF)%nat -> maillon tm (kF i) (cF i) (cF (S i)) (NF i) (TF i).
Hypothesis ML : maillon tm 3 (cF nF) (rC (cF nF)) NB TB.
Hypothesis RL : retourne tm 3 (cF nF) (rC (cF nF)) NB TB.
Hypotheses (B0:cF O = cP O)(SB:rC (cP O) = cP O)(SA:rC (cP nP) = cP nP).
Hypothesis KP : forall i, (i<nP)%nat -> kP i = 1%nat \/ kP i = 2%nat. Hypothesis KF : forall i, (i<nF)%nat -> kF i = 1%nat \/ kF i = 2%nat.
Variable ty : Z->lt6. Hypotheses (Hb:forall l, bon6 (ty l))(Hc:forall l, comp6 (ty l) (ty (l+1)%Z)).
Notation kt := (kt kP kF). Notation Nt := (Nt NP NF NB). Notation Tt := (Tt TP TF TB). Notation gau := (gau cP cF). Notation dro := (dro cP cF).
Section Z.
Variables (z:Z->v4) (s:Z->R).
Hypothesis HZ : solch Z (fun l => l+1)%Z (fun l => Nt (ty l)) z s.
Lemma uniG z' s' : solch Z (fun l => l+1)%Z (fun l => Nt (ty l)) z' s' -> (forall l, z l = z' l) /\ forall l, s l = s' l.
Proof. exact (chaine_unique Z (fun l => l+1)%Z (fun l => l-1)%Z npz tm (fun l => kt (ty l)) (fun l => gau (ty l)) (fun l => Nt (ty l)) (fun l => Tt (ty l)) (maillon_l kP kF cP cF NP NF NB TP TF TB tm MP MF ML B0 SB SA ty Hb Hc) z s z' s' HZ). Qed.
Lemma volG l : vol tm (kt (ty l)) (gau (ty l) (z l)) (gau (ty (l+1)%Z) (z (l+1)%Z)) (Tt (ty l) (s l)).
Proof. exact (vol_l kP kF cP cF NP NF NB TP TF TB tm MP MF ML B0 SB SA ty Hb Hc z s HZ l). Qed.
Lemma suitG l : gau (ty (l+1)%Z) = dro (ty l). Proof. symmetry. exact (comp_ch cP cF B0 SB SA _ _ (Hb l) (Hc l)). Qed.
Lemma z_c c : (forall l, ty (c-l)%Z = rv6 (ty l)) -> (forall l, z l = sw (z (c+1-l)%Z)) /\ forall l, s l = s (c-l)%Z.
Proof. intro TR. apply (uniG (fun l => sw (z (c+1-l)%Z)) (fun l => s (c-l)%Z)). pose proof HZ as [a b d]. constructor; auto. intro l. now apply sw_bx. intros l i. replace (c+1-(l+1))%Z with (c-l)%Z by lia. replace (c+1-l)%Z with (c-l+1)%Z by lia.
 assert (D: ty l = rv6 (ty (c-l)%Z)) by (rewrite <- TR; f_equal; lia).
 assert (K: ty (c-l)%Z = LB \/ ty (c-l)%Z<>LB) by (destruct (ty (c-l)%Z); auto; right; discriminate). destruct K as [K|K].
 - rewrite D,K. cbn [rv6 Chemin9.Nt]. apply RL; auto using sw_bx. pose proof (volG (c-l)%Z) as V. rewrite suitG,K in V. cbn [Chemin9.kt Chemin9.gau Chemin9.dro Chemin9.Tt] in V. apply vol_rev in V. rewrite rC_app in V. cbn [rk] in V.
   replace (RR (cF nF (z (c-l)%Z))) with (rC (cF nF) (sw (z (c-l)%Z))) in V by (unfold rC; now rewrite sw_sw). exact V.
 - rewrite D,Nt_r by auto. rewrite !sw_sw. rewrite d. rewrite <- (own_sw (z (c-l)%Z) (z (c-l+1)%Z)). destruct i; reflexivity. Qed.
Notation Wz := (Wz cP cF ty z). Notation tz := (tz TP TF TB ty s). Notation Q := (Qz cP cF TP TF TB ty z s).
Notation kf := (kf kP kF ty). Notation Tf := (Tf TP TF TB ty s). Notation wf := (wf cP cF ty z).
Lemma sain_G l : sain (Wz l). Proof. apply (volG l). Qed.
Lemma tzSG l : tz (l+1)%Z = tz l+Tt (ty l) (s l). Proof. apply tz_S. Qed.
Lemma tz0G : tz 0%Z = 0. Proof. reflexivity. Qed.
Lemma tziG l : tz l+tm<=tz (l+1)%Z. Proof. exact (tz_inc kP kF cP cF NP NF NB TP TF TB tm MP MF ML B0 SB SA ty Hb Hc z s HZ l). Qed.
Lemma tz_ltG a b : (a<b)%Z -> tz a<tz b. Proof. intro H. replace b with (a+Z.of_nat (S (Z.to_nat (b-a-1))))%Z by lia. generalize (Z.to_nat (b-a-1)) as k. induction k as [|k IH]. pose proof (tziG a). simpl Z.of_nat. lra. replace (a+Z.of_nat (S (S k)))%Z with (a+Z.of_nat (S k)+1)%Z by lia. pose proof (tziG (a+Z.of_nat (S k))%Z). lra. Qed.
Lemma tz_leG a b : (a<=b)%Z -> tz a<=tz b. Proof. intro H. destruct (Z.eq_dec a b) as [->|N]. lra. pose proof (tz_ltG a b ltac:(lia)). lra. Qed.
Lemma QokG : (forall A B, sol 1 Q A B) /\ Q 0 = S6 (Wz 0%Z) /\ (forall l t, tz l<t<tz (l+1)%Z -> aire (Q t)<>0) /\ (forall l, exists c a, c^2+a^2 = 1 /\ Q (tt6 Tf l) = rot c a (Pm kf l (S6 (wf l)))).
Proof. destruct (Qz_ok kP kF cP cF NP NF NB TP TF TB tm t0m MP MF ML B0 SB SA ty Hb Hc z s HZ) as [a [b [c [d _]]]]. auto. Qed.
Lemma QsG A B : sol 1 Q A B. Proof. apply QokG. Qed.
Lemma QbG t : bon (Q t). Proof. apply (QsG (t-1) (t+1)). lra. Qed.
Definition mil (j:nat) : R := (tz (Z.of_nat j)+tz (Z.of_nat j+1)%Z)/2.
Theorem centre j : ty (Z.of_nat j) = LB -> (forall l, ty (2*Z.of_nat j-l)%Z = rv6 (ty l)) -> nul (Q (mil j)).
Proof. intros TB0 TR. set (J := Z.of_nat j) in *. pose proof (proj1 (z_c _ TR) J) as ZJ. replace (2*J+1-J)%Z with (J+1)%Z in ZJ by lia.
 assert (WJ: Wz (J+1)%Z = RR (Wz J)). { unfold Chemin9.Wz. rewrite suitG,TB0. cbn [Chemin9.dro Chemin9.gau]. unfold rC. f_equal. f_equal. symmetry. exact ZJ. }
 destruct QokG as [Sq [_ [_ F]]]. destruct (F j) as [c [a [cs E]]]. destruct (F (S j)) as [c' [a' [cs' E']]].
 assert (T0: tt6 Tf j = tz J) by (symmetry; apply tz_pos). assert (T1: tt6 Tf (S j) = tz (J+1)%Z) by (replace (J+1)%Z with (Z.of_nat (S j)) by (unfold J; lia); symmetry; apply tz_pos).
 rewrite T0,Pm_act in E. rewrite T1,Pm_act in E'. cbn [deb6] in E'. rewrite act_app in E'. cbn [act] in E'.
 assert (K3: kf j = 3%nat) by (unfold Chemin9.kf; fold J; now rewrite TB0). rewrite K3 in E'. assert (Ew: wf (S j) = RR (wf j)) by (unfold Chemin9.wf; replace (Z.of_nat (S j)) with (J+1)%Z by (unfold J; lia); exact WJ).
 destruct (sain_G J) as [w1 [w2 _]]. change (Wz J) with (wf j) in w1,w2. rewrite Ew,<- ren_S6,pm3_ren,act_rot,<- trv_act in E' by auto.
 assert (E2: act (deb6 kf j) (S6 (wf j)) = rot c (-a) (Q (tz J))). { rewrite E,rot_rot. replace (c*c- -a*a) with (c^2+a^2) by ring. replace (-a*c+c*a) with 0 by ring. rewrite cs. now rewrite rot_1. }
 rewrite E2,trv_rot,!rot_rot in E'. set (C := (c' * -1-a'*0)*c-(a' * -1+c'*0)*(-a)) in *. set (A := (a' * -1+c'*0)*c+(c' * -1-a'*0)*(-a)) in *.
 assert (CA: C^2+A^2 = 1). { unfold C,A. transitivity ((c'^2+a'^2)*(c^2+a^2)). ring. rewrite cs,cs'. ring. }
 set (u0 := tz J) in *. set (u1 := tz (J+1)%Z) in *. assert (u01: u0<u1) by (apply tz_ltG; lia). set (B := u1-u0+1).
 pose proof (sol_dec 1 Q (u1-B) (u1+B) (-u1) (Sq _ _)) as S1. replace (u1-B+-u1) with (-B) in S1 by ring. replace (u1+B+-u1) with B in S1 by ring.
 pose proof (sol_dec 1 Q (u0-B) (u0+B) (-u0) (Sq _ _)) as S0'. replace (u0-B+-u0) with (-B) in S0' by ring. replace (u0+B+-u0) with B in S0' by ring.
 pose proof (sol_trv _ _ _ S0') as S2. rewrite Ropp_involutive in S2. pose proof (sol_rot 1 C A _ _ _ CA S2) as S3.
 pose proof (unicite _ _ (-B) B 0 S1 S3 ltac:(unfold B; lra)) as U. cbv beta in U. specialize (U ltac:(replace (0- -u1) with u1 by ring; replace (-0- -u0) with u0 by ring; exact E') (-((u1-u0)/2)) ltac:(unfold B; lra)).
 replace (-((u1-u0)/2)- -u1) with (mil j) in U by (unfold mil; fold J u0 u1; field). replace (- -((u1-u0)/2)- -u0) with (mil j) in U by (unfold mil; fold J u0 u1; field).
 destruct (milieu_nul _ _ _ (QbG _) U) as [_ [_ N]]. exact N. Qed.
(* lettres *)
Notation Lam := (Lam kP kF ty []).
Lemma let_okG l : typ (tiers3 (Lam l)) (Q (tz l)).
Proof. exact (lettre_ok kP kF cP cF NP NF NB TP TF TB tm t0m MP MF ML B0 SB SA ty Hb Hc z s HZ [] g0 l). Qed.
Lemma let_SG l : Lam (l+1)%Z = pas6 (Lam l) (kt (ty l)).
Proof. exact (Lam_S kP kF cP cF NP NF NB TP TF TB tm MP MF ML B0 SB SA ty Hb Hc z s HZ [] l). Qed.
Lemma distG l : let '(a,b,c) := Lam l in a<>b /\ b<>c /\ a<>c.
Proof. revert l. apply Zind2. - rewrite (Lam_0 kP kF ty []). cbn. repeat split; discriminate.
 - intro l. rewrite let_SG. pose proof (volG l) as [Hk _]. destruct (Lam l) as [[a b] c]. destruct Hk as [->|[->| ->]]; cbn [pas6]; intuition congruence. Qed.
Lemma k12G l : ty l<>LB -> kt (ty l) = 1%nat \/ kt (ty l) = 2%nat.
Proof. intro H. pose proof (Hb l) as B. destruct (ty l) as [i|i|i|i|]; try congruence; cbn [bon6 Chemin9.kt] in *; auto; [destruct (KP i B) as [-> | ->]|destruct (KF i B) as [-> | ->]]; cbn [rk]; auto. Qed.
Lemma lettre_LB l : tiers3 (Lam (l+1)%Z) = tiers3 (Lam l) <-> ty l = LB.
Proof. rewrite let_SG. pose proof (distG l) as D. split.
 - intro E. assert (K: ty l = LB \/ ty l<>LB) by (destruct (ty l); auto; right; discriminate). destruct K as [K|K]; auto. exfalso. destruct (Lam l) as [[a b] c]. destruct D as [d1 [d2 d3]]. destruct (k12G l K) as [k|k]; rewrite k in E; cbn in E; auto.
 - intros ->. destruct (Lam l) as [[a b] c]. reflexivity. Qed.
(* le mouvement, avec le centre 0 a l'instant 0 *)
Definition Qo (t:R) : etat := Q (mil 0+t).
Lemma Qo_sol A B : sol 1 Qo A B.
Proof. pose proof (sol_dec 1 Q (mil 0+A) (mil 0+B) (-mil 0) (QsG _ _)) as q. replace (mil 0+A+-mil 0) with A in q by ring. replace (mil 0+B+-mil 0) with B in q by ring. unfold Qo. replace (fun t => Q (mil 0+t)) with (fun t => Q (t- -mil 0)) by (apply functional_extensionality; intro; f_equal; ring). exact q. Qed.
Lemma Qo_glob : solution_globale 1 1 1 (mv 1 Qo).
Proof. destruct (cons Q (-(Rabs (mil 0)+1)) (Rabs (mil 0)+1) (QsG _ _) (mil 0) 0) as [c1 c2]; [pose proof (Rle_abs (mil 0)); pose proof (Rle_abs (-mil 0)); rewrite Rabs_Ropp in *; pose proof (Rabs_pos (mil 0)); lra|pose proof (Rabs_pos (mil 0)); lra|].
 destruct (sain_G 0%Z) as [w1 [w2 w3]]. destruct QokG as [_ [E0 _]]. apply globale_mv. exact Qo_sol. unfold Qo; rewrite Rplus_0_r. rewrite c1,E0. apply mom_S6. unfold Qo; rewrite Rplus_0_r. rewrite c2,E0. now apply ene_S6. Qed.
Definition tau (i:nat) : R := tz (Z.of_nat (S i))-mil 0.
Definition let_ (i:nat) : nat := tiers3 (Lam (Z.of_nat (S i))).
Lemma mil0 : 0<mil 0<tz 1%Z. Proof. unfold mil. change (Z.of_nat 0) with 0%Z. rewrite tz0G. pose proof (tz_ltG 0 1 ltac:(lia)) as q. rewrite tz0G in q. change (0+1)%Z with 1%Z. lra. Qed.
Lemma tau_0 : 0<tau 0. Proof. unfold tau. change (Z.of_nat 1) with 1%Z. pose proof mil0. lra. Qed.
Lemma tau_S i : tau i+tm<=tau (S i). Proof. unfold tau. replace (Z.of_nat (S (S i))) with (Z.of_nat (S i)+1)%Z by lia. pose proof (tziG (Z.of_nat (S i))). lra. Qed.
Lemma tau_type i : type (let_ i) (mv 1 Qo) (tau i). Proof. apply type_typ. lra. apply QbG. unfold Qo,tau. replace (mil 0+(tz (Z.of_nat (S i))-mil 0)) with (tz (Z.of_nat (S i))) by ring. apply let_okG. Qed.
Lemma tau_tous t : 0<=t -> (aligne (mv 1 Qo) t <-> exists i, tau i = t).
Proof. intro Ht. split.
 - intros [k K]. apply type_typ in K; [|lra|apply QbG]. destruct (decoupe tz tm t0m tziG (mil 0+t)) as [l [L1 L2]]. destruct (Req_dec (tz l) (mil 0+t)) as [e|e]. 2:{ exfalso. destruct QokG as [_ [_ [NZ _]]]. apply (NZ l (mil 0+t)). lra. apply K. }
   assert (l1: (1<=l)%Z). { destruct (Z_le_dec 1 l); auto. exfalso. pose proof (tz_leG l 0%Z ltac:(lia)) as q. rewrite tz0G in q. pose proof mil0. lra. }
   exists (Z.to_nat (l-1)). unfold tau. replace (Z.of_nat (S (Z.to_nat (l-1)))) with l by lia. lra.
 - intros [i E]. exists (let_ i). rewrite <- E. apply tau_type. Qed.
Lemma let_double i : let_ (S i) = let_ i <-> ty (Z.of_nat (S i)) = LB. Proof. unfold let_. replace (Z.of_nat (S (S i))) with (Z.of_nat (S i)+1)%Z by lia. apply lettre_LB. Qed.
Lemma arret_o j : ty (Z.of_nat j) = LB -> (forall l, ty (2*Z.of_nat j-l)%Z = rv6 (ty l)) -> arret (mv 1 Qo) (mil j-mil 0).
Proof. intros a b. apply nul_arret. unfold Qo. replace (mil 0+(mil j-mil 0)) with (mil j) by ring. now apply centre. Qed.
(* ---- un arret quelconque est un centre de symetrie des vols LB ---- *)
Lemma aire_tz l : aire (Q (tz l)) = 0. Proof. apply (let_okG l). Qed.
Lemma nul_tzG l : (0<=l)%Z -> ~nul (Q (tz l)).
Proof. intros H N. destruct QokG as [_ [_ [_ F]]]. destruct (F (Z.to_nat l)) as [c [a [cs E]]]. assert (ET: tt6 Tf (Z.to_nat l) = tz l) by (rewrite <- (tz_pos TP TF TB ty s); f_equal; lia). rewrite ET in E. rewrite E,Pm_act in N. apply nul_rot_inv in N; auto. apply nul_act_inv in N. apply (nul_S6 _ (sain_G (Z.of_nat (Z.to_nat l)))). exact N. Qed.
Section Ar.
Variables (x:R) (l:Z). Hypotheses (Nx:nul (Q x))(l0:(0<=l)%Z)(Lx:tz l<=x<tz (l+1)%Z).
Lemma symx u : Q (x+u) = trv (Q (x-u)). Proof. exact (sym_arret Q x QsG Nx u). Qed.
Lemma airex u : aire (Q (x+u)) = 0 <-> aire (Q (x-u)) = 0. Proof. rewrite symx,aire_trv. tauto. Qed.
Lemma ecart (i:nat) : tz (l+1+Z.of_nat i)%Z-x = x-tz (l-Z.of_nat i)%Z.
Proof. destruct QokG as [_ [_ [NZ _]]]. induction i as [|i IH].
 - replace (l+1+Z.of_nat 0)%Z with (l+1)%Z by lia. replace (l-Z.of_nat 0)%Z with l by lia. destruct (Req_dec (tz l) x) as [e|e]. exfalso. rewrite <- e in Nx. now apply (nul_tzG l).
   destruct (Rtotal_order (tz (l+1)%Z-x) (x-tz l)) as [q|[q|q]]; auto; exfalso.
   + apply (NZ l (x-(tz (l+1)%Z-x))). lra. apply (proj1 (airex (tz (l+1)%Z-x))). replace (x+(tz (l+1)%Z-x)) with (tz (l+1)%Z) by ring. apply aire_tz.
   + apply (NZ l (x+(x-tz l))). lra. apply (proj2 (airex (x-tz l))). replace (x-(x-tz l)) with (tz l) by ring. apply aire_tz.
 - replace (l+1+Z.of_nat (S i))%Z with (l+1+Z.of_nat i+1)%Z by lia. replace (l-Z.of_nat (S i))%Z with (l-Z.of_nat i-1)%Z by lia. set (a := (l+1+Z.of_nat i)%Z) in *. set (b := (l-Z.of_nat i)%Z) in *.
   pose proof (tziG a) as Ia. pose proof (tziG (b-1)%Z) as Ib. replace (b-1+1)%Z with b in Ib by lia.
   destruct (Rtotal_order (tz (a+1)%Z-x) (x-tz (b-1)%Z)) as [q|[q|q]]; auto; exfalso.
   + apply (NZ (b-1)%Z (x-(tz (a+1)%Z-x))). replace (b-1+1)%Z with b by lia. lra. apply (proj1 (airex (tz (a+1)%Z-x))). replace (x+(tz (a+1)%Z-x)) with (tz (a+1)%Z) by ring. apply aire_tz.
   + apply (NZ a (x+(x-tz (b-1)%Z))). lra. apply (proj2 (airex (x-tz (b-1)%Z))). replace (x-(x-tz (b-1)%Z)) with (tz (b-1)%Z) by ring. apply aire_tz. Qed.
Lemma lettre_sym (i:nat) : tiers3 (Lam (l+1+Z.of_nat i)%Z) = tiers3 (Lam (l-Z.of_nat i)%Z).
Proof. pose proof (ecart i) as E. set (a := (l+1+Z.of_nat i)%Z) in *. set (b := (l-Z.of_nat i)%Z) in *. pose proof (let_okG a) as ya. pose proof (let_okG b) as yb.
 assert (Q1: Q (tz a) = trv (Q (tz b))) by (replace (tz a) with (x+(tz a-x)) by ring; rewrite symx; f_equal; f_equal; lra). rewrite Q1 in ya. apply (proj1 (typ_trv _ _)) in ya. exact (typ_unique _ _ _ (QbG (tz b)) ya yb). Qed.
Lemma centre_LB : ty l = LB /\ forall d:nat, ty (l+Z.of_nat d)%Z = LB <-> ty (l-Z.of_nat d)%Z = LB.
Proof. split. { apply lettre_LB. pose proof (lettre_sym 0) as E. replace (l+1+Z.of_nat 0)%Z with (l+1)%Z in E by lia. now replace (l-Z.of_nat 0)%Z with l in E by lia. }
 intros [|d]. replace (l+Z.of_nat 0)%Z with l by lia. replace (l-Z.of_nat 0)%Z with l by lia. tauto.
 pose proof (lettre_sym d) as E1. pose proof (lettre_sym (S d)) as E2. pose proof (lettre_LB (l+Z.of_nat (S d))%Z) as A. pose proof (lettre_LB (l-Z.of_nat (S d))%Z) as B.
 replace (l+Z.of_nat (S d)+1)%Z with (l+1+Z.of_nat (S d))%Z in A by lia. replace (l+Z.of_nat (S d))%Z with (l+1+Z.of_nat d)%Z in A at 1 by lia. replace (l-Z.of_nat (S d)+1)%Z with (l-Z.of_nat d)%Z in B by lia. rewrite E1,E2 in A. rewrite <- A,<- B. split; intro; congruence. Qed.
End Ar.
(* un arret a un instant t > 0 est au milieu d'un vol LB d'indice l >= 1, centre de symetrie des vols LB *)
Lemma arret_apres t : 0<t -> ty 0%Z = LB -> arret (mv 1 Qo) t -> exists l, (1<=l)%Z /\ ty l = LB /\ forall d:nat, ty (l+Z.of_nat d)%Z = LB <-> ty (l-Z.of_nat d)%Z = LB.
Proof. intros Ht T0' A. assert (N: nul (Q (mil 0+t))) by (apply (arret_nul Qo t); [apply QbG|exact A]). pose proof mil0 as m0. destruct (decoupe tz tm t0m tziG (mil 0+t)) as [l Lx].
 assert (l0: (0<=l)%Z). { destruct (Z_le_dec 0 l) as [q|q]; auto. exfalso. pose proof (tz_leG (l+1)%Z 0%Z ltac:(lia)) as q'. rewrite tz0G in q'. lra. }
 assert (l1: l<>0%Z). { intros ->. pose proof (ecart (mil 0+t) 0%Z N l0 Lx 0) as E. replace (0+1+Z.of_nat 0)%Z with (0+1)%Z in E by lia. replace (0-Z.of_nat 0)%Z with 0%Z in E by lia. rewrite tz0G in E. unfold mil in E. change (Z.of_nat 0) with 0%Z in E. rewrite tz0G in E. lra. }
 exists l. split. lia. exact (centre_LB (mil 0+t) l N l0 Lx). Qed.
End Z.
End Dy.
(* ---- combinatoire : deux centres de symetrie rendent la suite periodique ---- *)
Section Pr.
Variable e : nat->nat.
Notation db := (debut e).
Lemma db_mono a b : (a<b)%nat -> (db a<db b)%nat. Proof. intro H. pose proof (debut_lt e a b H). pose proof (mR1 (e a)). lia. Qed.
Lemma db_inv a b : (db a<db b)%nat -> (a<b)%nat. Proof. intro H. destruct (Nat.lt_trichotomy a b) as [q|[->|q]]; auto. lia. pose proof (db_mono b a q). lia. Qed.
Lemma tyI_LB l : tyI (mot e) l = LB <-> exists k, l = Z.of_nat (db k) \/ l = (-Z.of_nat (db k))%Z.
Proof. unfold tyI. destruct (Z.leb 0 l) eqn:E; [apply Z.leb_le in E|apply Z.leb_gt in E].
 - rewrite mot_LB. split. intros [k K]. exists k. left. lia. intros [k [K|K]]; exists k; lia.
 - assert (R: rv6 (mot e (Z.to_nat (-l))) = LB <-> mot e (Z.to_nat (-l)) = LB) by (destruct (mot e (Z.to_nat (-l))); cbn; split; congruence). rewrite R,mot_LB. split. intros [k K]. exists k. right. lia. intros [k [K|K]]; exists k; lia. Qed.
Lemma deux_centres l : (1<=l)%Z -> tyI (mot e) l = LB -> (forall d:nat, tyI (mot e) (l+Z.of_nat d)%Z = LB <-> tyI (mot e) (l-Z.of_nat d)%Z = LB) -> exists p, (1<=p)%nat /\ forall j, e (j+p)%nat = e j.
Proof. intros l1 _ Sy.
 assert (Y: forall m, tyI (mot e) (-m)%Z = LB <-> tyI (mot e) m = LB). { intro m. rewrite !tyI_LB. split; intros [k [K|K]]; exists k; lia. }
 assert (T: forall m, tyI (mot e) (m+2*l)%Z = LB <-> tyI (mot e) m = LB).
 { intro m. destruct (Z_le_dec 0 (m+l)) as [q|q].
   - pose proof (Sy (Z.to_nat (m+l))) as S1. replace (l+Z.of_nat (Z.to_nat (m+l)))%Z with (m+2*l)%Z in S1 by lia. replace (l-Z.of_nat (Z.to_nat (m+l)))%Z with (-m)%Z in S1 by lia. rewrite S1. apply Y.
   - pose proof (Sy (Z.to_nat (-(m+l)))) as S1. replace (l+Z.of_nat (Z.to_nat (-(m+l))))%Z with (-m)%Z in S1 by lia. replace (l-Z.of_nat (Z.to_nat (-(m+l))))%Z with (m+2*l)%Z in S1 by lia. rewrite <- S1. apply Y. }
 set (d := Z.to_nat (2*l)). assert (A: forall x, (exists k, x = db k) <-> exists k, (x+d)%nat = db k).
 { intro x. pose proof (T (Z.of_nat x)) as Tx. rewrite !tyI_LB in Tx. split.
   - intros [k K]. destruct Tx as [_ Tx]. destruct Tx as [j J]. exists k. left. lia. exists j. unfold d. lia.
   - intros [k K]. destruct Tx as [Tx _]. destruct Tx as [j J]. exists k. left. unfold d in K. lia. exists j. lia. }
 destruct (proj1 (A O)) as [p Hp]. now exists O. assert (p1: (1<=p)%nat). { destruct p; [|lia]. cbn [debut] in Hp. unfold d in Hp. lia. } exists p. split; auto.
 assert (G: forall j, (db j+d)%nat = db (j+p)). { induction j as [|j IH]. exact Hp. change (S j+p)%nat with (S (j+p)).
   destruct (proj1 (A (db (S j)))) as [m Hm]. now exists (S j). pose proof (db_mono j (S j) ltac:(lia)) as M1. assert (mj: (j+p<m)%nat) by (apply db_inv; lia).
   pose proof (db_mono (j+p) (S (j+p)) ltac:(lia)) as M2. destruct (proj2 (A (db (S (j+p))-d)%nat)) as [m' Hm']. exists (S (j+p)). lia. assert (mj': (j<m')%nat) by (apply db_inv; lia).
   assert (L1: (db (S j)<=db m')%nat). { destruct (Nat.eq_dec (S j) m') as [<-|N]. lia. pose proof (db_mono (S j) m' ltac:(lia)). lia. }
   assert (L2: (db (S (j+p))<=db m)%nat). { destruct (Nat.eq_dec (S (j+p)) m) as [<-|N]. lia. pose proof (db_mono (S (j+p)) m ltac:(lia)). lia. } lia. }
 intro j. pose proof (G j) as g1. pose proof (G (S j)) as g2. change (S j+p)%nat with (S (j+p)) in g2. cbn [debut] in g2. assert (R: mR (e (j+p)%nat) = mR (e j)) by lia. unfold mR in R. lia. Qed.
End Pr.
