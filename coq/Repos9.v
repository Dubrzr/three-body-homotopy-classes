(* Resultat IX : a partir d'un atlas de maillons, une infinite de mouvements periodiques sans collision partant de l'arret. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9.
Import ListNotations. Open Scope R_scope.
(* ---- vocabulaire de l'enonce ---- *)
(* les trois vitesses sont nulles *)
Definition arret (q:mouvement) (t:R) := (vx1 q t = 0 /\ vy1 q t = 0) /\ (vx2 q t = 0 /\ vy2 q t = 0) /\ (vx3 q t = 0 /\ vy3 q t = 0).
(* les trois corps retrouvent leurs places *)
Definition memes_places (q:mouvement) (t t':R) := (x1 q t = x1 q t' /\ y1 q t = y1 q t') /\ (x2 q t = x2 q t' /\ y2 q t = y2 q t') /\ (x3 q t = x3 q t' /\ y3 q t = y3 q t').
Definition aligne (q:mouvement) (t:R) := exists k, type k q t.
(* ---- etats a l'arret, renversement pur du temps ---- *)
Definition nul (y:etat) := forall p, y p CU = 0 /\ y p CV = 0.
Definition trv (y:etat) : etat := fun p o => match o with CU|CV => -y p o | _ => y p o end.
Lemma trv_ren y : trv y = rot (-1) 0 (pm 3 (ren y)). Proof. et; unfold trv,rot,pm,ng,ren; ring. Qed.
Lemma trv_trv y : trv (trv y) = y. Proof. et; unfold trv; ring. Qed.
Lemma sol_trv f A B : sol 1 f A B -> sol 1 (fun t => trv (f (-t))) (-B) (-A).
Proof. intro H. replace (fun t => trv (f (-t))) with (fun t => rot (-1) 0 (pm 3 (ren (f (-t))))) by (apply functional_extensionality; intro; symmetry; apply trv_ren).
 apply (sol_rot 1 (-1) 0 (fun t => pm 3 (ren (f (-t)))) (-B) (-A)); [ring|]. apply (sol_pm 3 (fun t => ren (f (-t)))). now apply sol_ren. Qed.
Lemma nul_trv y : nul y -> trv y = y. Proof. intro H. et; unfold trv; auto; destruct (H A3), (H A2), (H A1); lra. Qed.
Lemma nul_rot c s y : nul y -> nul (rot c s y). Proof. intros H p. destruct (H p) as [a b]. unfold rot. rewrite a,b. split; ring. Qed.
Lemma nul_pm k y : nul y -> nul (pm k y). Proof. intros H p. pose proof (H A1) as [a1 b1]. pose proof (H A2) as [a2 b2]. pose proof (H A3) as [a3 b3]. destruct k as [|[|[|[|k]]]]; auto; destruct p; unfold pm,ng; rewrite ?a1,?a2,?a3,?b1,?b2,?b3; split; ring. Qed.
Lemma nul_act ks y : nul y -> nul (act ks y). Proof. intro H. induction ks; simpl; auto. now apply nul_pm. Qed.
Lemma nul_act_inv ks y : nul (act ks y) -> nul y. Proof. induction ks as [|k r IH]; simpl; auto. intro H. apply IH. rewrite <- (pm_pm k). now apply nul_pm. Qed.
Lemma nul_rot_inv c s y : c^2+s^2 = 1 -> nul (rot c s y) -> nul y. Proof. intros E H. rewrite <- (rot_inv c s y E). now apply nul_rot. Qed.
Lemma nul_S6 w : sain w -> ~nul (S6 w).
Proof. intros [w1 [w2 g0]] H. destruct (H A3) as [_ b]. cbn [S6] in b. pose proof (Rinv_0_lt_compat _ w1). pose proof (Rinv_0_lt_compat _ w2). assert (0<cc w) by now apply sqrt_lt_R0. assert (0<cc w*(/w K1+(/w K2+/w K2))) by (apply Rmult_lt_0_compat; lra). lra. Qed.
Lemma typ_trv j y : typ j (trv y) <-> typ j y. Proof. unfold typ,aire,ps,trv. tauto. Qed.
Lemma aire_trv y : aire (trv y) = aire y. Proof. reflexivity. Qed.
(* une rotation qui fixe les positions d'un triangle est l'identite *)
Lemma rot_fixe c s x y : 0<x^2+y^2 -> c*x-s*y = x -> s*x+c*y = y -> c = 1 /\ s = 0.
Proof. intros H E1 E2. assert (C: (c-1)*(x^2+y^2) = 0) by (transitivity (x*(c*x-s*y-x)+y*(s*x+c*y-y)); [ring|rewrite E1,E2; ring]). apply Rmult_integral in C. destruct C as [C|C]; [|lra]. assert (c = 1) by lra. subst c. split; auto. assert (D: s*(x^2+y^2) = 0) by (transitivity (x*(s*x+1*y-y)-y*(1*x-s*y-x)); [ring|rewrite E1,E2; ring]). apply Rmult_integral in D. destruct D; lra. Qed.
Lemma milieu_nul c s y : bon y -> y = rot c s (trv y) -> c = 1 /\ s = 0 /\ nul y.
Proof. intros [B _] E. destruct (B A3) as [g0 g1]. assert (P0: 0<y A3 CX^2+y A3 CY^2). { apply Rmult_lt_reg_l with (y A3 CG^2). apply pow_lt. exact g0. rewrite g1. lra. }
 assert (E1: c*y A3 CX-s*y A3 CY = y A3 CX) by (symmetry; exact (f_equal (fun y => y A3 CX) E)). assert (E2: s*y A3 CX+c*y A3 CY = y A3 CY) by (symmetry; exact (f_equal (fun y => y A3 CY) E)).
 destruct (rot_fixe c s _ _ P0 E1 E2) as [-> ->]. split; auto. split; auto. intro p. rewrite rot_1 in E. pose proof (f_equal (fun y => y p CU) E) as u. pose proof (f_equal (fun y => y p CV) E) as v. cbv beta in u,v. unfold trv in u,v. lra. Qed.
(* symetrie dans le temps autour d'un arret *)
Lemma sym_arret Q t0 : (forall A B, sol 1 Q A B) -> nul (Q t0) -> forall t, Q (t0+t) = trv (Q (t0-t)).
Proof. intros S N t. set (B := Rabs t+1). pose proof (Rabs_pos t). pose proof (Rle_abs t). pose proof (Rle_abs (-t)). rewrite Rabs_Ropp in *.
 pose proof (sol_dec 1 Q (t0-B) (t0+B) (-t0) (S _ _)) as S1. replace (t0-B+-t0) with (-B) in S1 by ring. replace (t0+B+-t0) with B in S1 by ring. pose proof (sol_trv _ _ _ S1) as S2. rewrite Ropp_involutive in S2.
 pose proof (unicite _ _ (-B) B 0 S1 S2 ltac:(unfold B; lra)) as U. cbv beta in U. replace (t0+t) with (t- -t0) by ring. replace (t0-t) with (-t- -t0) by ring. apply U; [|unfold B; lra]. replace (-0- -t0) with t0 by ring. replace (0- -t0) with t0 by ring. symmetry. now apply nul_trv. Qed.
(* ---- la suite periodique des types de vols ---- *)
Definition tyi (n i:nat) : lt6 := if Nat.eqb i 0 then LB else if Nat.leb i nF then LFr (nF-i) else if Nat.leb i (nF+16*n) then (let r := ((i-nF-1) mod 16)%nat in if Nat.ltb r 8 then LP r else LPr (15-r)) else LF (i-nF-16*n-1).
Definition mR (n:nat) := (1+2*nF+16*n)%nat.
Definition tyR (n:nat) (l:Z) : lt6 := tyi n (Z.to_nat (l mod Z.of_nat (mR n))).
Ltac cas := repeat match goal with |- context [if ?b then _ else _] => let E := fresh "E" in destruct b eqn:E end; rewrite ?Nat.eqb_eq,?Nat.eqb_neq,?Nat.leb_le,?Nat.leb_gt,?Nat.ltb_lt,?Nat.ltb_ge in *.
Lemma m16 x : exists q, (x = 16*q+x mod 16 /\ x mod 16<16)%nat. Proof. exists (x/16)%nat. split. apply Nat.div_mod. lia. apply Nat.mod_upper_bound. lia. Qed.
Lemma tyi_bon n i : (i<mR n)%nat -> bon6 (tyi n i).
Proof. unfold mR,tyi. intro H. pose proof (m16 (i-nF-1)) as [q [q1 q2]]. set (r := ((i-nF-1) mod 16)%nat) in *. cbv zeta. cas; cbn [bon6]; auto; unfold nP,nF in *; lia. Qed.
Lemma tyi_S n i : (S i<mR n)%nat -> comp6 (tyi n i) (tyi n (S i)).
Proof. unfold mR,tyi. intro H. pose proof (m16 (i-nF-1)) as [q [q1 q2]]. pose proof (m16 (S i-nF-1)) as [q' [q3 q4]]. set (r := ((i-nF-1) mod 16)%nat) in *. set (r' := ((S i-nF-1) mod 16)%nat) in *. cbv zeta.
 change (Nat.eqb (S i) 0) with false. cbv iota. destruct (Nat.eqb i 0) eqn:E0; rewrite ?Nat.eqb_eq,?Nat.eqb_neq in E0.
 - subst i. cbn [comp6]. unfold nF in *. cas; try lia. f_equal; lia.
 - destruct (Nat.leb i nF) eqn:E1; rewrite ?Nat.leb_le,?Nat.leb_gt in E1.
   + destruct (nF-i)%nat as [|j] eqn:Ej; cbn [comp6]. * unfold nF in *. cas; try lia; [left; f_equal; lia|right; f_equal; lia]. * unfold nF in *. cas; try lia. f_equal; lia.
   + destruct (Nat.leb i (nF+16*n)) eqn:E2; rewrite ?Nat.leb_le,?Nat.leb_gt in E2.
     * destruct (Nat.ltb r 8) eqn:E3; rewrite ?Nat.ltb_lt,?Nat.ltb_ge in E3.
       -- cbn [comp6]. unfold nP,nF in *. destruct (Nat.eqb (S r) 8) eqn:E4; rewrite ?Nat.eqb_eq,?Nat.eqb_neq in E4; cas; try lia; f_equal; lia.
       -- destruct (15-r)%nat as [|j] eqn:Ej; cbn [comp6]. ++ unfold nF in *. cas; try lia; [left; f_equal; lia|right; f_equal; lia]. ++ unfold nF in *. cas; try lia; f_equal; lia.
     * cbn [comp6]. unfold nF in *. cas; try lia; f_equal; lia. Qed.
Lemma tyi_fin n : comp6 (tyi n (mR n-1)) (tyi n 0).
Proof. unfold mR,tyi. cbv zeta. change (Nat.eqb 0 0) with true. cbv iota. unfold nF. cas; try lia. cbn [comp6]. unfold nF. replace (S (1+2*132+16*n-1-132-16*n-1)) with 132%nat by lia. reflexivity. Qed.
Lemma tyi_r n i : (0<i<mR n)%nat -> tyi n (mR n-i) = rv6 (tyi n i).
Proof. unfold mR,tyi. intro H. pose proof (m16 (i-nF-1)) as [q [q1 q2]]. pose proof (m16 (1+2*nF+16*n-i-nF-1)) as [q' [q3 q4]]. set (r := ((i-nF-1) mod 16)%nat) in *. set (r' := ((1+2*nF+16*n-i-nF-1) mod 16)%nat) in *. cbv zeta. unfold nF in *. cas; try lia; cbn [rv6]; f_equal; lia. Qed.
Lemma tyi_LB n i : (0<i<mR n)%nat -> tyi n i<>LB. Proof. unfold mR,tyi. intro H. cbv zeta. cas; try discriminate; lia. Qed.
Section Ty.
Variable n:nat. Notation m := (Z.of_nat (mR n)).
Lemma m0 : (0<m)%Z. Proof. unfold mR. lia. Qed.
Lemma ty_i i : (i<mR n)%nat -> tyR n (Z.of_nat i) = tyi n i. Proof. intro H. unfold tyR. rewrite Z.mod_small by lia. now rewrite Nat2Z.id. Qed.
Lemma ty_m l : tyR n (l+m)%Z = tyR n l. Proof. unfold tyR. f_equal. f_equal. replace (l+m)%Z with (l+1*m)%Z by lia. apply Z.mod_add. pose proof m0; lia. Qed.
Lemma ty_dec l : exists j i, (i<mR n)%nat /\ l = (j*m+Z.of_nat i)%Z /\ tyR n l = tyi n i.
Proof. pose proof m0 as M. exists (l/m)%Z,(Z.to_nat (l mod m)). pose proof (Z.mod_pos_bound l m M). pose proof (Z.div_mod l m ltac:(lia)). split; [|split]. lia. lia. reflexivity. Qed.
Lemma ty_ji j i : (i<mR n)%nat -> tyR n (j*m+Z.of_nat i)%Z = tyi n i. Proof. intro H. unfold tyR. rewrite Z.add_comm,Z.mod_add by (pose proof m0; lia). rewrite Z.mod_small by lia. now rewrite Nat2Z.id. Qed.
Lemma HbR l : bon6 (tyR n l). Proof. destruct (ty_dec l) as [j [i [H [_ ->]]]]. now apply tyi_bon. Qed.
Lemma HcR l : comp6 (tyR n l) (tyR n (l+1)%Z).
Proof. destruct (ty_dec l) as [j [i [H [E ->]]]]. subst l. destruct (Nat.eq_dec (S i) (mR n)) as [e|e].
 - replace (j*m+Z.of_nat i+1)%Z with ((j+1)*m+Z.of_nat 0)%Z by lia. rewrite ty_ji by (unfold mR; lia). replace i with (mR n-1)%nat by lia. apply tyi_fin.
 - replace (j*m+Z.of_nat i+1)%Z with (j*m+Z.of_nat (S i))%Z by lia. rewrite ty_ji by lia. apply tyi_S. lia. Qed.
Lemma ty_r l : tyR n (-l)%Z = rv6 (tyR n l).
Proof. destruct (ty_dec l) as [j [i [H [E ->]]]]. subst l. destruct i as [|i]. - replace (-(j*m+Z.of_nat 0))%Z with ((-j)*m+Z.of_nat 0)%Z by lia. rewrite ty_ji by auto. reflexivity.
 - replace (-(j*m+Z.of_nat (S i)))%Z with ((-j-1)*m+Z.of_nat (mR n-S i))%Z by lia. rewrite ty_ji by lia. apply tyi_r. lia. Qed.
Lemma ty_0 : tyR n 0%Z = LB. Proof. change 0%Z with (Z.of_nat 0). rewrite ty_i by (unfold mR; lia). reflexivity. Qed.
End Ty.
(* ---- la reciproque, demandee seulement au vol LB ---- *)
Definition retourne (tm:R) (k:nat) (cL cR:v4->v4) (N:v4->v4->R->i5->R) (TT:R->R) := forall z z' t, bx z -> bx z' -> Rabs t<=1 -> vol tm k (cL z) (cR z') (TT t) -> forall i, N z z' t i = own z z' t i.
Section ThR.
Variables (kP kF:nat->nat) (cP cF:nat->v4->v4) (NP NF:nat->v4->v4->R->i5->R) (NB:v4->v4->R->i5->R) (TP TF:nat->R->R) (TB:R->R) (tm:R).
Hypothesis t0m : 0<tm.
Hypothesis MP : forall i, (i<nP)%nat -> maillon tm (kP i) (cP i) (cP (S i)) (NP i) (TP i).
Hypothesis MF : forall i, (i<nF)%nat -> maillon tm (kF i) (cF i) (cF (S i)) (NF i) (TF i).
Hypothesis ML : maillon tm 3 (cF nF) (rC (cF nF)) NB TB.
Hypothesis RL : retourne tm 3 (cF nF) (rC (cF nF)) NB TB.
Hypotheses (B0:cF O = cP O)(SB:rC (cP O) = cP O)(SA:rC (cP nP) = cP nP).
Hypothesis KP : forall i, (i<nP)%nat -> kP i = 1%nat \/ kP i = 2%nat. Hypothesis KF : forall i, (i<nF)%nat -> kF i = 1%nat \/ kF i = 2%nat.
Variable n:nat.
Notation m := (mR n). Notation tyA := (tyR n).
Notation kt := (kt kP kF). Notation Nt := (Nt NP NF NB). Notation Tt := (Tt TP TF TB). Notation gau := (gau cP cF). Notation dro := (dro cP cF).
Lemma Nt_r a z z' t i : a<>LB -> Nt (rv6 a) z z' t i = Nt a (sw z') (sw z) t (io i).
Proof. intro H. destruct a; try congruence; cbn [rv6 Chemin9.Nt]; unfold rN; auto; rewrite !sw_sw; destruct i; reflexivity. Qed.
Lemma Tt_r a : Tt (rv6 a) = Tt a. Proof. destruct a; reflexivity. Qed.
Lemma rv_LB a : rv6 a = LB -> a = LB. Proof. destruct a; simpl; congruence. Qed.
Lemma rC_app c z : RR (rC c z) = c (sw z). Proof. unfold rC. apply RR_RR. Qed.
Section Z.
Variables (z:Z->v4) (s:Z->R).
Notation Sol6 := (solch Z (fun l => l+1)%Z (fun l => Nt (tyA l))).
Hypothesis HZ : Sol6 z s.
Lemma uni z' s' : Sol6 z' s' -> (forall l, z l = z' l) /\ forall l, s l = s' l.
Proof. exact (chaine_unique Z (fun l => l+1)%Z (fun l => l-1)%Z npz tm (fun l => kt (tyA l)) (fun l => gau (tyA l)) (fun l => Nt (tyA l)) (fun l => Tt (tyA l)) (maillon_l kP kF cP cF NP NF NB TP TF TB tm MP MF ML B0 SB SA tyA (HbR n) (HcR n)) z s z' s' HZ). Qed.
Lemma vol_n l : vol tm (kt (tyA l)) (gau (tyA l) (z l)) (gau (tyA (l+1)%Z) (z (l+1)%Z)) (Tt (tyA l) (s l)).
Proof. exact (vol_l kP kF cP cF NP NF NB TP TF TB tm MP MF ML B0 SB SA tyA (HbR n) (HcR n) z s HZ l). Qed.
Lemma suit l : gau (tyA (l+1)%Z) = dro (tyA l). Proof. symmetry. exact (comp_ch cP cF B0 SB SA _ _ (HbR n l) (HcR n l)). Qed.
Lemma z_m : (forall l, z l = z (l+Z.of_nat m)%Z) /\ forall l, s l = s (l+Z.of_nat m)%Z.
Proof. apply (uni (fun l => z (l+Z.of_nat m)%Z) (fun l => s (l+Z.of_nat m)%Z)). destruct HZ as [a b c]. constructor; auto. intros l i. replace (l+1+Z.of_nat m)%Z with (l+Z.of_nat m+1)%Z by lia. rewrite <- (ty_m n l). apply c. Qed.
Lemma z_r : (forall l, z l = sw (z (1-l)%Z)) /\ forall l, s l = s (-l)%Z.
Proof. apply (uni (fun l => sw (z (1-l)%Z)) (fun l => s (-l)%Z)). pose proof HZ as [a b c]. constructor; auto. intro l. now apply sw_bx. intros l i. replace (1-(l+1))%Z with (-l)%Z by lia. replace (1-l)%Z with (-l+1)%Z by lia.
 assert (D: tyA l = rv6 (tyA (-l)%Z)) by (rewrite <- ty_r; f_equal; lia).
 assert (K: tyA (-l)%Z = LB \/ tyA (-l)%Z<>LB) by (destruct (tyA (-l)%Z); auto; right; discriminate). destruct K as [K|K].
 - rewrite D,K. cbn [rv6 Chemin9.Nt]. apply RL; auto using sw_bx. pose proof (vol_n (-l)%Z) as V. rewrite suit,K in V. cbn [Chemin9.kt Chemin9.gau Chemin9.dro Chemin9.Tt] in V. apply vol_rev in V. rewrite rC_app in V. cbn [rk] in V.
   replace (RR (cF nF (z (-l)%Z))) with (rC (cF nF) (sw (z (-l)%Z))) in V by (unfold rC; now rewrite sw_sw). exact V.
 - rewrite D,Nt_r by auto. rewrite !sw_sw. rewrite c. rewrite <- (own_sw (z (-l)%Z) (z (-l+1)%Z)). destruct i; reflexivity. Qed.
Notation Wz := (Wz cP cF tyA z). Notation tz := (tz TP TF TB tyA s). Notation Q := (Qz cP cF TP TF TB tyA z s).
Notation kf := (kf kP kF tyA). Notation Tf := (Tf TP TF TB tyA s). Notation wf := (wf cP cF tyA z).
Lemma sain_W l : sain (Wz l). Proof. apply (vol_n l). Qed.
Lemma W1 : Wz 1%Z = RR (Wz 0%Z).
Proof. unfold Chemin9.Wz. change 1%Z with (0+1)%Z at 1. rewrite suit,ty_0. cbn [Chemin9.dro Chemin9.gau]. unfold rC. f_equal. f_equal. change (0+1)%Z with 1%Z. pose proof (proj1 z_r 0%Z) as q. change (1-0)%Z with 1%Z in q. now rewrite <- q. Qed.
Lemma tzS l : tz (l+1)%Z = tz l+Tt (tyA l) (s l). Proof. apply tz_S. Qed.
Lemma tz0 : tz 0%Z = 0. Proof. reflexivity. Qed.
Lemma tzi l : tz l+tm<=tz (l+1)%Z. Proof. exact (tz_inc kP kF cP cF NP NF NB TP TF TB tm MP MF ML B0 SB SA tyA (HbR n) (HcR n) z s HZ l). Qed.
Lemma tz_lt a b : (a<b)%Z -> tz a<tz b. Proof. intro H. replace b with (a+Z.of_nat (S (Z.to_nat (b-a-1))))%Z by lia. generalize (Z.to_nat (b-a-1)) as k. induction k as [|k IH]. pose proof (tzi a). simpl Z.of_nat. lra. replace (a+Z.of_nat (S (S k)))%Z with (a+Z.of_nat (S k)+1)%Z by lia. pose proof (tzi (a+Z.of_nat (S k))%Z). lra. Qed.
Lemma Zind2 (P:Z->Prop) : P 0%Z -> (forall l, P l <-> P (l+1)%Z) -> forall l, P l.
Proof. intros H0 HS l. destruct (Z_le_dec 0 l) as [H|H]. - replace l with (Z.of_nat (Z.to_nat l)) by lia. generalize (Z.to_nat l) as k. induction k as [|k IH]; auto. replace (Z.of_nat (S k)) with (Z.of_nat k+1)%Z by lia. exact (proj1 (HS _) IH).
 - replace l with (-Z.of_nat (Z.to_nat (-l)))%Z by lia. generalize (Z.to_nat (-l)) as k. induction k as [|k IH]; auto. apply (proj2 (HS _)). now replace (-Z.of_nat (S k)+1)%Z with (-Z.of_nat k)%Z by lia. Qed.
Lemma tz_m l : tz (l+Z.of_nat m)%Z = tz l+tz (Z.of_nat m).
Proof. revert l. apply Zind2. rewrite tz0,Z.add_0_l. lra. intro l. pose proof (tzS l) as a. pose proof (tzS (l+Z.of_nat m)%Z) as b. replace (l+Z.of_nat m+1)%Z with (l+1+Z.of_nat m)%Z in b by lia. rewrite ty_m,<- (proj2 z_m) in b. lra. Qed.
Lemma Qok : (forall A B, sol 1 Q A B) /\ Q 0 = S6 (Wz 0%Z) /\ (forall l t, tz l<t<tz (l+1)%Z -> aire (Q t)<>0) /\ (forall l, exists c a, c^2+a^2 = 1 /\ Q (tt6 Tf l) = rot c a (Pm kf l (S6 (wf l)))).
Proof. destruct (Qz_ok kP kF cP cF NP NF NB TP TF TB tm t0m MP MF ML B0 SB SA tyA (HbR n) (HcR n) z s HZ) as [a [b [c [d _]]]]. auto. Qed.
Lemma Qs A B : sol 1 Q A B. Proof. apply Qok. Qed.
Lemma Qb t : bon (Q t). Proof. apply (Qs (t-1) (t+1)). lra. Qed.
(* le milieu du vol LB est un arret *)
Definition T1 := tz 1%Z. Definition t0 := T1/2.
Lemma T1p : 0<T1. Proof. unfold T1. pose proof (tzi 0%Z) as q. rewrite tz0 in q. simpl (0+1)%Z in q. lra. Qed.
Lemma arret0 : nul (Q t0).
Proof. destruct Qok as [S [E0 [_ F]]]. destruct (F 1%nat) as [c [a [cs E]]]. assert (ET: tt6 Tf 1%nat = T1) by (unfold T1; change 1%Z with (Z.of_nat 1); symmetry; apply tz_pos). rewrite ET in E. cbn [Pm] in E. unfold Chemin9.kf,Chemin9.wf in E. change (Z.of_nat 0) with 0%Z in E. change (Z.of_nat 1) with 1%Z in E. rewrite ty_0 in E. cbn [Chemin9.kt] in E. rewrite W1 in E.
 destruct (sain_W 0%Z) as [w1 [w2 _]]. rewrite <- ren_S6,<- E0 in E by auto. assert (E2: Q T1 = rot (-c) (-a) (trv (Q 0))) by (rewrite E,trv_ren,rot_rot; f_equal; ring).
 assert (cs2: (-c)^2+(-a)^2 = 1) by (rewrite <- cs; ring). pose proof T1p as tp. set (B := T1+1).
 pose proof (sol_dec 1 Q (T1-B) (T1+B) (-T1) (S _ _)) as S1. replace (T1-B+-T1) with (-B) in S1 by ring. replace (T1+B+-T1) with B in S1 by ring.
 pose proof (sol_trv _ _ _ (S (-B) B)) as S2. rewrite Ropp_involutive in S2. pose proof (sol_rot 1 (-c) (-a) _ _ _ cs2 S2) as S3.
 pose proof (unicite _ _ (-B) B 0 S1 S3 ltac:(unfold B; lra)) as U. cbv beta in U. specialize (U ltac:(replace (0- -T1) with T1 by ring; rewrite Ropp_0; exact E2) (-t0) ltac:(unfold B,t0; lra)).
 replace (-t0- -T1) with t0 in U by (unfold t0; field). rewrite Ropp_involutive in U. destruct (milieu_nul _ _ _ (Qb t0) U) as [_ [_ N]]. exact N. Qed.
Definition Pd := tz (Z.of_nat m).
Lemma Pdp : T1<Pd \/ m = 1%nat. Proof. destruct (Nat.eq_dec m 1) as [e|e]; auto. left. apply tz_lt. unfold mR in *. lia. Qed.
Lemma Pd1 : T1<Pd. Proof. destruct Pdp as [|e]; auto. unfold mR,nF in e. lia. Qed.
Lemma decale : exists c a ks, c^2+a^2 = 1 /\ forall t, Q (Pd+t) = rot c a (act ks (Q t)).
Proof. destruct Qok as [S [E0 [_ F]]]. destruct (F m) as [c [a [cs E]]]. exists c,a,(deb6 kf m). split; auto. intro t. assert (ET: tt6 Tf m = Pd) by (unfold Pd; symmetry; apply tz_pos). rewrite ET,Pm_act in E.
 assert (EW: wf m = Wz 0%Z). { unfold Chemin9.wf,Chemin9.Wz. pose proof (ty_m n 0) as q. rewrite Z.add_0_l in q. rewrite q. pose proof (proj1 z_m 0%Z) as q2. rewrite Z.add_0_l in q2. now rewrite <- q2. } rewrite EW,<- E0 in E.
 set (B := Rabs t+1). pose proof (Rabs_pos t). pose proof (Rle_abs t). pose proof (Rle_abs (-t)). rewrite Rabs_Ropp in *.
 pose proof (sol_dec 1 Q (Pd-B) (Pd+B) (-Pd) (S _ _)) as S1. replace (Pd-B+-Pd) with (-B) in S1 by ring. replace (Pd+B+-Pd) with B in S1 by ring.
 pose proof (sol_rot 1 c a _ _ _ cs (act_sol (deb6 kf m) _ _ _ (S (-B) B))) as S2. pose proof (unicite _ _ (-B) B 0 S1 S2 ltac:(unfold B; lra)) as U. cbv beta in U. replace (Pd+t) with (t- -Pd) by ring. apply U; [|unfold B; lra]. replace (0- -Pd) with Pd by ring. exact E. Qed.
Lemma arret1 : nul (Q (t0+Pd)). Proof. destruct decale as [c [a [ks [cs E]]]]. rewrite Rplus_comm,E. apply nul_rot,nul_act,arret0. Qed.
Lemma periode t : Q (t0+(t+2*Pd)) = Q (t0+t).
Proof. replace (t0+(t+2*Pd)) with (t0+Pd+(t+Pd)) by ring. rewrite (sym_arret Q _ Qs arret1). replace (t0+Pd-(t+Pd)) with (t0-t) by ring. rewrite <- (sym_arret Q _ Qs arret0). reflexivity. Qed.
Lemma k12 l : tyA l<>LB -> kt (tyA l) = 1%nat \/ kt (tyA l) = 2%nat.
Proof. intro H. pose proof (HbR n l) as B. destruct (tyA l) as [i|i|i|i|]; try congruence; cbn [bon6 Chemin9.kt] in *; auto; [destruct (KP i B) as [-> | ->]|destruct (KF i B) as [-> | ->]]; cbn [rk]; auto. Qed.
Lemma ty_nLB l : (0<l<Z.of_nat m)%Z -> tyA l<>LB. Proof. intro H. replace l with (Z.of_nat (Z.to_nat l)) by lia. rewrite ty_i by lia. apply tyi_LB. lia. Qed.
Notation Lam := (Lam kP kF tyA []).
Lemma g0 : tous2 []. Proof. intros k []. Qed.
Lemma let_ok l : typ (tiers3 (Lam l)) (Q (tz l)).
Proof. exact (lettre_ok kP kF cP cF NP NF NB TP TF TB tm t0m MP MF ML B0 SB SA tyA (HbR n) (HcR n) z s HZ [] g0 l). Qed.
Lemma let_S l : Lam (l+1)%Z = pas6 (Lam l) (kt (tyA l)).
Proof. exact (Lam_S kP kF cP cF NP NF NB TP TF TB tm MP MF ML B0 SB SA tyA (HbR n) (HcR n) z s HZ [] l). Qed.
Lemma distincts3 l : let '(a,b,c) := Lam l in a<>b /\ b<>c /\ a<>c.
Proof. revert l. apply Zind2. - rewrite (Lam_0 kP kF tyA []). cbn. repeat split; discriminate.
 - intro l. rewrite let_S. pose proof (vol_n l) as [Hk _]. destruct (Lam l) as [[a b] c]. destruct Hk as [->|[->| ->]]; cbn [pas6]; intuition congruence. Qed.
Lemma lettres_diff l : tyA l<>LB -> tiers3 (Lam (l+1)%Z)<>tiers3 (Lam l).
Proof. intro H. rewrite let_S. pose proof (distincts3 l) as D. destruct (Lam l) as [[a b] c]. destruct D as [d1 [d2 d3]]. destruct (k12 l H) as [-> | ->]; cbn; auto. Qed.
Lemma nul_tz l : (0<=l)%Z -> ~nul (Q (tz l)).
Proof. intros H N. destruct Qok as [_ [_ [_ F]]]. destruct (F (Z.to_nat l)) as [c [a [cs E]]]. assert (ET: tt6 Tf (Z.to_nat l) = tz l) by (rewrite <- (tz_pos TP TF TB tyA s); f_equal; lia). rewrite ET in E. rewrite E,Pm_act in N. apply nul_rot_inv in N; auto. apply nul_act_inv in N. apply (nul_S6 _ (sain_W (Z.of_nat (Z.to_nat l)))). exact N. Qed.
(* aucun autre arret entre les deux *)
Lemma seul t : t0<t<t0+Pd -> ~nul (Q t).
Proof. intros Ht N. destruct (decoupe tz tm t0m tzi t) as [l [L1 L2]]. pose proof T1p. pose proof Pd1.
 assert (l0: (0<=l)%Z). { destruct (Z_le_dec 0 l); auto. exfalso. assert (tz (l+1)%Z<=0). { destruct (Z.eq_dec (l+1) 0) as [e|e]. rewrite e,tz0. lra. pose proof (tz_lt (l+1)%Z 0%Z ltac:(lia)) as q. rewrite tz0 in q. lra. } unfold t0 in Ht. lra. }
 destruct (Req_dec (tz l) t) as [e|e]. rewrite <- e in N. now apply (nul_tz l l0).
 pose proof (sym_arret Q t Qs N) as SY. pose proof Qok as [_ [_ [NZ _]]].
 assert (A1: aire (Q (tz l)) = 0) by apply (let_ok l). assert (A2: aire (Q (tz (l+1)%Z)) = 0) by apply (let_ok (l+1)%Z).
 assert (EQ: tz (l+1)%Z-t = t-tz l). { destruct (Rtotal_order (tz (l+1)%Z-t) (t-tz l)) as [q|[q|q]]; auto; exfalso.
   - apply (NZ l (t-(tz (l+1)%Z-t))). lra. rewrite <- (aire_trv (Q (t-(tz (l+1)%Z-t)))),<- SY. replace (t+(tz (l+1)%Z-t)) with (tz (l+1)%Z) by ring. exact A2.
   - apply (NZ l (t+(t-tz l))). lra. rewrite SY. replace (t-(t-tz l)) with (tz l) by ring. rewrite aire_trv. exact A1. }
 assert (E: Q (tz (l+1)%Z) = trv (Q (tz l))). { replace (tz (l+1)%Z) with (t+(t-tz l)) by lra. rewrite SY. f_equal. f_equal. ring. }
 pose proof (let_ok l) as y1. pose proof (let_ok (l+1)%Z) as y2. rewrite E in y2. apply (proj1 (typ_trv _ _)) in y2. pose proof (typ_unique _ _ _ (Qb (tz l)) y1 y2) as same.
 destruct (Z.eq_dec l 0) as [z0|z0]. { subst l. change (0+1)%Z with 1%Z in *. fold T1 in EQ. rewrite tz0 in EQ. unfold t0 in Ht. lra. }
 destruct (Z.eq_dec l (Z.of_nat m)) as [z1|z1]. { subst l. rewrite Z.add_comm,tz_m in EQ. fold Pd T1 in EQ. unfold t0 in Ht. lra. }
 destruct (Z_lt_dec l (Z.of_nat m)) as [z2|z2]. now apply (lettres_diff l (ty_nLB l ltac:(lia))). pose proof (tz_lt (Z.of_nat m+1)%Z (l+1)%Z ltac:(lia)) as q. pose proof (tz_lt (Z.of_nat m) l ltac:(lia)) as q2. rewrite Z.add_comm,tz_m in q. fold Pd T1 in q. fold Pd in q2. assert (T1/2<=T1) by lra.
 assert (tz (Z.of_nat m+1)%Z<=tz l). { destruct (Z.eq_dec (Z.of_nat m+1) l) as [e2|e2]. rewrite e2. lra. pose proof (tz_lt (Z.of_nat m+1)%Z l ltac:(lia)). lra. } rewrite Z.add_comm,tz_m in H2. fold Pd T1 in H2. unfold t0 in Ht. lra. Qed.
(* le mouvement, avec l'arret a l'instant 0 *)
Definition Qa (t:R) : etat := Q (t0+t).
Lemma Qa_glob : solution_globale 1 1 1 (mv 1 Qa).
Proof. assert (S: forall A B, sol 1 Qa A B). { intros A B. pose proof (sol_dec 1 Q (t0+A) (t0+B) (-t0) (Qs _ _)) as q. replace (t0+A+-t0) with A in q by ring. replace (t0+B+-t0) with B in q by ring. unfold Qa. replace (fun t => Q (t0+t)) with (fun t => Q (t- -t0)) by (apply functional_extensionality; intro; f_equal; ring). exact q. }
 destruct (cons Q (-(Rabs t0+1)) (Rabs t0+1) (Qs _ _) t0 0) as [c1 c2]; [pose proof (Rle_abs t0); pose proof (Rle_abs (-t0)); rewrite Rabs_Ropp in *; pose proof (Rabs_pos t0); lra|pose proof (Rabs_pos t0); lra|].
 destruct (sain_W 0%Z) as [w1 [w2 w3]]. destruct Qok as [_ [E0 _]]. apply globale_mv; auto; unfold Qa; rewrite Rplus_0_r. rewrite c1,E0. apply mom_S6. rewrite c2,E0. now apply ene_S6. Qed.
Lemma nul_arret f t : nul (f t) -> arret (mv 1 f) t.
Proof. intro H. destruct (H A3) as [a b]. destruct (H A2) as [c d]. unfold arret; cbn [mv vx1 vy1 vx2 vy2 vx3 vy3]. rewrite a,b,c,d. repeat split; field. Qed.
Lemma arret_nul f t : bon (f t) -> arret (mv 1 f) t -> nul (f t).
Proof. intros [_ [_ [_ [h3 h4]]]] H. unfold arret in H; cbn [mv vx1 vy1 vx2 vy2 vx3 vy3] in H. assert (E: f t A3 CU = 0 /\ f t A3 CV = 0 /\ f t A2 CU = 0 /\ f t A2 CV = 0) by lra. destruct E as [a [b [c d]]]. intros [| |]; auto. rewrite h3,h4,a,b,c,d. split; ring. Qed.
Theorem fin_n : exists (q:mouvement) (P:R), solution_globale 1 1 1 q /\ 0<P /\ (forall t, memes_places q (t+2*P) t) /\ arret q 0 /\ arret q P /\ (forall t, 0<t<P -> ~arret q t) /\
 exists tau:nat->R, 0<tau 0%nat /\ (forall i, tau i<tau (S i)) /\ tau (m-1)%nat<P /\ forall t, 0<=t<=P -> (aligne q t <-> exists i, (i<m)%nat /\ tau i = t).
Proof. exists (mv 1 Qa),Pd. pose proof T1p as tp. pose proof Pd1 as pp. assert (M1: (1<=m)%nat) by (unfold mR; lia). split. exact Qa_glob. split. lra. split. { intro t. unfold memes_places; cbn [mv x1 y1 x2 y2 x3 y3]. unfold Qa. rewrite periode. repeat split. }
 split. apply nul_arret. unfold Qa. rewrite Rplus_0_r. exact arret0. split. apply nul_arret. exact arret1. split. { intros t Ht A. apply arret_nul in A; [|apply Qb]. apply (seul (t0+t)); auto. lra. }
 exists (fun i => tz (Z.of_nat (S i))-t0). split. { change (Z.of_nat 1) with 1%Z. fold T1. unfold t0. lra. } split. { intro i. pose proof (tz_lt (Z.of_nat (S i)) (Z.of_nat (S (S i))) ltac:(lia)). lra. } split. { replace (S (m-1)) with m by lia. fold Pd. unfold t0. lra. }
 intros t Ht. split.
 - intros [k K]. apply type_typ in K; [|lra|apply Qb]. destruct (decoupe tz tm t0m tzi (t0+t)) as [l [L1 L2]]. destruct (Req_dec (tz l) (t0+t)) as [e|e]. 2:{ exfalso. destruct Qok as [_ [_ [NZ _]]]. apply (NZ l (t0+t)). lra. apply K. }
   assert (l1: (1<=l)%Z). { destruct (Z_le_dec 1 l); auto. exfalso. assert (tz l<=0). { destruct (Z.eq_dec l 0) as [->|N]. rewrite tz0. lra. pose proof (tz_lt l 0%Z ltac:(lia)) as q. rewrite tz0 in q. lra. } unfold t0 in *. lra. }
   assert (l2: (l<=Z.of_nat m)%Z). { destruct (Z_le_dec l (Z.of_nat m)); auto. exfalso. assert (tz (1+Z.of_nat m)%Z<=tz l). { destruct (Z.eq_dec (1+Z.of_nat m) l) as [->|N]. lra. pose proof (tz_lt (1+Z.of_nat m)%Z l ltac:(lia)). lra. } rewrite tz_m in H. fold T1 Pd in H. unfold t0 in *. lra. }
   exists (Z.to_nat (l-1)). split. lia. replace (Z.of_nat (S (Z.to_nat (l-1)))) with l by lia. lra.
 - intros [i [Hi E]]. exists (tiers3 (Lam (Z.of_nat (S i)))). apply type_typ. lra. apply Qb. unfold Qa. replace (t0+t) with (tz (Z.of_nat (S i))) by lra. apply let_ok. Qed.
End Z.
Theorem chute_n : exists (q:mouvement) (P:R), solution_globale 1 1 1 q /\ 0<P /\ (forall t, memes_places q (t+2*P) t) /\ arret q 0 /\ arret q P /\ (forall t, 0<t<P -> ~arret q t) /\
 exists tau:nat->R, 0<tau 0%nat /\ (forall i, tau i<tau (S i)) /\ tau (m-1)%nat<P /\ forall t, 0<=t<=P -> (aligne q t <-> exists i, (i<m)%nat /\ tau i = t).
Proof. destruct (chaine_ex kP kF cP cF NP NF NB TP TF TB tm MP MF ML B0 SB SA tyA (HbR n) (HcR n)) as [z [s HZ]]. exact (fin_n z s HZ). Qed.
End ThR.
