(* In English: a chain of flights that passes through rest, follows the path H, passes through rest again and comes back along H reversed.
   Its solution is at rest in the middle of the two central flights (arret_0, arret_h), at no time in between if the longest gap between two flights
   of type 3 occurs only once (pas_d_autre), and its syzygies are those of the chain (ea_lu, frein_). *)
(* Un mouvement qui part de l'arret, suit un chemin de vols donne a l'avance, s'arrete de nouveau, et refait tout a l'envers. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Repos9 Miroir10 Boucle10 Reseau10.
Import ListNotations. Open Scope R_scope.
Lemma map3_pas6 f p k : pas6 (map3 f p) k = map3 f (pas6 p k). Proof. destruct p as [[p1 p2] p3]. destruct k as [|[|[|[|k]]]]; reflexivity. Qed.
Lemma tiers3_map3 f p : tiers3 (map3 f p) = f (tiers3 p). Proof. destruct p as [[p1 p2] p3]. reflexivity. Qed.
Lemma lets_nth' l : forall i s0, (i<length l)%nat -> nth i (lets s0 l) 0%nat = tiers3 (fs s0 (firstn (S i) l)).
Proof. induction l as [|x l IH]; intros i s0 H; simpl in H. lia. destruct i as [|i]. reflexivity. cbn [lets nth]. rewrite IH by lia. reflexivity. Qed.
Lemma rN_rN N : rN (rN N) = N.
Proof. apply functional_extensionality; intro z. apply functional_extensionality; intro z'. apply functional_extensionality; intro t. apply functional_extensionality; intro i. unfold rN. rewrite !sw_sw. now destruct i. Qed.
Lemma rk_rk k : rk (rk k) = k. Proof. destruct k as [|[|[|k]]]; reflexivity. Qed.
Lemma rvl_rvl a : rvl (rvl a) = a. Proof. destruct a as [k g d N T]. unfold rvl. cbn [lk lg ld lN lT]. now rewrite rk_rk,!rC_rC,rN_rN. Qed.
Lemma RR_rC c z : RR (rC c z) = c (sw z). Proof. unfold rC. apply RR_RR. Qed.
Lemma trv_rot c s y : trv (rot c s y) = rot c s (trv y). Proof. et; unfold trv,rot; ring. Qed.
Lemma trv_pm k y : trv (pm k y) = pm k (trv y). Proof. destruct k as [|[|[|[|k]]]]; auto; et; unfold trv,pm,ng; ring. Qed.
Lemma trv_act ks y : trv (act ks y) = act ks (trv y). Proof. induction ks as [|k r IH]; cbn [act]; auto. now rewrite trv_pm,IH. Qed.
Lemma pm3_ren y : pm 3 (ren y) = rot (-1) 0 (trv y). Proof. rewrite trv_ren,rot_rot. replace (-1*-1-0*0) with 1 by ring. replace (0*-1+-1*0) with 0 by ring. now rewrite rot_1. Qed.
Lemma lets_map3 f l : forall s, lets (map3 f s) l = map f (lets s l) /\ fs (map3 f s) l = map3 f (fs s l).
Proof. induction l as [|k r IH]; intro s; cbn [lets fs map]. auto. rewrite map3_pas6. destruct (IH (pas6 s k)) as [a b]. rewrite a,b,tiers3_map3. auto. Qed.
Lemma aire_act ks : tous2 ks -> exists e, e*e = 1 /\ forall y, bon y -> aire (act ks y) = e*aire y.
Proof. intro H. induction ks as [|k r IH]; cbn [act]. exists 1. split. ring. intros; ring. destruct IH as [e [E F]]. intros x Hx; apply H; now right. exists (-e). split. rewrite <- E. ring. intros y B. rewrite aire_pm,F by (auto; try (apply H; now left); now apply act_bon). ring. Qed.
(* si l'etat a l'instant T' est, a une rotation pres, celui de l'instant T avec les vitesses renversees, les trois corps sont a l'arret au milieu *)
Lemma milieu Q T T' c s : (forall A B, sol 1 Q A B) -> c^2+s^2 = 1 -> Q T' = rot c s (trv (Q T)) -> nul (Q ((T+T')/2)).
Proof. intros S cs E. set (B := Rabs ((T'-T)/2)+1). pose proof (Rabs_pos ((T'-T)/2)). pose proof (Rle_abs ((T'-T)/2)). pose proof (Rle_abs (-((T'-T)/2))). rewrite Rabs_Ropp in *.
 pose proof (sol_dec 1 Q (T'-B) (T'+B) (-T') (S _ _)) as S1. replace (T'-B+-T') with (-B) in S1 by ring. replace (T'+B+-T') with B in S1 by ring.
 pose proof (sol_dec 1 Q (T-B) (T+B) (-T) (S _ _)) as S0. replace (T-B+-T) with (-B) in S0 by ring. replace (T+B+-T) with B in S0 by ring.
 pose proof (sol_trv _ _ _ S0) as S2. rewrite Ropp_involutive in S2. pose proof (sol_rot 1 c s _ _ _ cs S2) as S3.
 pose proof (unicite _ _ (-B) B 0 S1 S3 ltac:(unfold B; lra)) as U. cbv beta in U. specialize (U ltac:(replace (0- -T') with T' by ring; replace (-0- -T) with T by ring; exact E) (-((T'-T)/2)) ltac:(unfold B; lra)).
 replace (-((T'-T)/2)- -T') with ((T+T')/2) in U by field. replace (- -((T'-T)/2)- -T) with ((T+T')/2) in U by field.
 assert (Bo: bon (Q ((T+T')/2))) by (apply (S ((T+T')/2-1) ((T+T')/2+1)); lra). now destruct (milieu_nul _ _ _ Bo U) as [_ [_ N]]. Qed.
Section Fr.
Variables (tm:R)(cE:v4->v4)(NB:v4->v4->R->i5->R)(TB:R->R)(H:list lien).
Hypotheses (t0m:0<tm)(ML:maillon tm 3 cE (rC cE) NB TB)(RL:retourne tm 3 cE (rC cE) NB TB)(CH:chem tm (rC cE) H cE)(H0:H<>[]).
Definition LBf := Li 3 cE (rC cE) NB TB.
Definition dd := Li 0 cE cE (fun _ _ _ _ => 0) (fun _ => 0).
Definition h := S (length H).
Lemma h2 : (2<=h)%nat. Proof. unfold h. destruct H; [congruence|simpl; lia]. Qed.
(* un tour complet : l'arret, H, l'arret, H a l'envers *)
Definition Bl (i:nat) : lien := if Nat.eqb i 0 then LBf else if Nat.eqb i h then LBf else if Nat.ltb i h then nth (i-1) H dd else rvl (nth (2*h-i-1) H dd).
Lemma Bl_0 : Bl 0 = LBf. Proof. reflexivity. Qed.
Lemma Bl_h : Bl h = LBf. Proof. unfold Bl. pose proof h2. rewrite Nat.eqb_refl. destruct (Nat.eqb h 0) eqn:E; reflexivity. Qed.
Lemma Bl_a i : (0<i<h)%nat -> Bl i = nth (i-1) H dd.
Proof. intro K. unfold Bl. rewrite (proj2 (Nat.eqb_neq i 0)),(proj2 (Nat.eqb_neq i h)),(proj2 (Nat.ltb_lt i h)) by lia. reflexivity. Qed.
Lemma Bl_b i : (h<i)%nat -> Bl i = rvl (nth (2*h-i-1) H dd).
Proof. intro K. unfold Bl. rewrite (proj2 (Nat.eqb_neq i 0)),(proj2 (Nat.eqb_neq i h)),(proj2 (Nat.ltb_ge i h)) by lia. reflexivity. Qed.
Lemma nH i : (i<length H)%nat -> bonl tm (nth i H dd) /\ (i = 0%nat -> lg (nth i H dd) = rC cE) /\ ((S i<length H)%nat -> ld (nth i H dd) = lg (nth (S i) H dd)) /\ (S i = length H -> ld (nth i H dd) = cE).
Proof. exact (chem_nth tm dd H _ _ CH i). Qed.
Lemma Bl_bon i : (i<2*h)%nat -> bonl tm (Bl i).
Proof. intro K. destruct (Nat.eq_dec i 0) as [->|n0]. exact ML. destruct (Nat.eq_dec i h) as [->|n1]. rewrite Bl_h. exact ML. destruct (Nat.lt_ge_cases i h) as [L|L].
 rewrite Bl_a by lia. apply nH. unfold h in *. lia. rewrite Bl_b by lia. apply bonl_rvl,nH. unfold h in *. lia. Qed.
Lemma Bl_suiv i : (S i<2*h)%nat -> ld (Bl i) = lg (Bl (S i)).
Proof. intro K. pose proof h2 as h2'. destruct (Nat.eq_dec i 0) as [->|n0]. rewrite Bl_0,Bl_a by lia. cbn [ld LBf]. symmetry. apply nH; unfold h in *; lia.
 destruct (Nat.eq_dec i h) as [->|n1]. rewrite Bl_h,Bl_b by lia. cbn [ld LBf rvl lg]. f_equal. symmetry. apply nH; unfold h in *; lia.
 destruct (Nat.lt_ge_cases i h) as [L|L].
 - rewrite Bl_a by lia. destruct (Nat.eq_dec (S i) h) as [e|n2]. rewrite e,Bl_h. cbn [lg LBf]. apply nH; unfold h in *; lia. rewrite Bl_a by lia. replace (S i-1)%nat with (S (i-1)) by lia. apply nH; unfold h in *; lia.
 - rewrite !Bl_b by lia. cbn [ld lg rvl]. f_equal. destruct (nH (2*h-S i-1) ltac:(unfold h in *; lia)) as [_ [_ [a _]]]. symmetry. rewrite a by (unfold h in *; lia). do 2 f_equal. lia. Qed.
Lemma Bl_fin : ld (Bl (2*h-1)) = lg (Bl 0).
Proof. pose proof h2. rewrite Bl_b,Bl_0 by lia. cbn [ld lg rvl LBf]. replace (2*h-(2*h-1)-1)%nat with 0%nat by lia. destruct (nH 0 ltac:(unfold h in *; lia)) as [_ [a _]]. rewrite a by reflexivity. apply rC_rC. Qed.
Lemma Bl_sym i : (0<i<2*h)%nat -> i<>h -> Bl (2*h-i) = rvl (Bl i).
Proof. intros K n1. destruct (Nat.lt_ge_cases i h) as [L|L]. rewrite Bl_b,Bl_a by lia. do 2 f_equal. lia. rewrite Bl_a,Bl_b by lia. rewrite rvl_rvl. f_equal. Qed.
(* rang dans le tour *)
Notation hz := (Z.of_nat h).
Definition rr (x:Z) : nat := Z.to_nat (x mod (2*hz)).
Lemma hz2 : (2<=hz)%Z. Proof. pose proof h2. lia. Qed.
Lemma rr_b x : (0<=x mod (2*hz)<2*hz)%Z. Proof. apply Z.mod_pos_bound. pose proof hz2. lia. Qed.
Lemma rr_lt x : (rr x<2*h)%nat. Proof. unfold rr. pose proof (rr_b x). lia. Qed.
Lemma rr_n i : (i<2*h)%nat -> rr (Z.of_nat i) = i. Proof. intro K. unfold rr. rewrite Z.mod_small by lia. apply Nat2Z.id. Qed.
Lemma rr_S x : ((S (rr x)<2*h)%nat /\ rr (x+1) = S (rr x)) \/ (S (rr x) = (2*h)%nat /\ rr (x+1) = 0%nat).
Proof. unfold rr. pose proof hz2 as M. pose proof (rr_b x) as B. pose proof (Z.div_mod x (2*hz) ltac:(lia)) as D. destruct (Z.eq_dec (x mod (2*hz)) (2*hz-1)) as [E|E].
 - right. split. lia. replace ((x+1) mod (2*hz))%Z with 0%Z. reflexivity. apply (Z.mod_unique _ _ (x/(2*hz)+1)). left; lia. lia.
 - left. replace ((x+1) mod (2*hz))%Z with (x mod (2*hz)+1)%Z. split; lia. apply (Z.mod_unique _ _ (x/(2*hz))). left; lia. lia. Qed.
Lemma rr_opp j x : rr (2*(j*hz)-x) = if Nat.eqb (rr x) 0 then 0%nat else (2*h-rr x)%nat.
Proof. unfold rr. pose proof hz2 as M. pose proof (rr_b x) as B. pose proof (Z.div_mod x (2*hz) ltac:(lia)) as D. destruct (Nat.eqb (Z.to_nat (x mod (2*hz))) 0) eqn:E.
 - apply Nat.eqb_eq in E. replace ((2*(j*hz)-x) mod (2*hz))%Z with 0%Z. reflexivity. apply (Z.mod_unique _ _ (j-x/(2*hz))). left; lia. nia.
 - apply Nat.eqb_neq in E. replace ((2*(j*hz)-x) mod (2*hz))%Z with (2*hz-x mod (2*hz))%Z. lia. apply (Z.mod_unique _ _ (j-x/(2*hz)-1)). left; lia. nia. Qed.
Definition at_ (l:Z) : lien := Bl (rr l).
Lemma at_bon l : bonl tm (at_ l). Proof. apply Bl_bon,rr_lt. Qed.
Lemma at_suiv l : ld (at_ l) = lg (at_ (l+1)%Z).
Proof. unfold at_. destruct (rr_S l) as [[a b]|[a b]]; rewrite b. now apply Bl_suiv. replace (rr l) with (2*h-1)%nat by lia. apply Bl_fin. Qed.
Definition central (l:Z) := rr l = 0%nat \/ rr l = h.
Lemma at_cen l : central l -> at_ l = LBf. Proof. unfold at_. intros [->| ->]. reflexivity. apply Bl_h. Qed.
Lemma cen_dec l : {central l}+{~central l}. Proof. unfold central. destruct (Nat.eq_dec (rr l) 0); [left; auto|]. destruct (Nat.eq_dec (rr l) h); [left; auto|right; tauto]. Qed.
Lemma cen_sym j l : central l -> central (2*(j*hz)-l). Proof. unfold central. rewrite rr_opp. pose proof h2. intros [->| ->]. now left. right. destruct (Nat.eqb h 0) eqn:E. apply Nat.eqb_eq in E. lia. lia. Qed.
Lemma cen_j j : central (j*hz).
Proof. unfold central,rr. pose proof hz2. destruct (Z.Even_or_Odd j) as [[k ->]|[k ->]]. left. replace (2*k*hz)%Z with (k*(2*hz))%Z by ring. now rewrite Z.mod_mul by lia. right. replace ((2*k+1)*hz)%Z with (hz+k*(2*hz))%Z by ring. rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. apply Nat2Z.id. Qed.
Lemma at_sym j l : ~central l -> at_ (2*(j*hz)-l)%Z = rvl (at_ l).
Proof. unfold central,at_. intro N. rewrite rr_opp. pose proof (rr_lt l). destruct (Nat.eqb (rr l) 0) eqn:E. apply Nat.eqb_eq in E. tauto. apply Nat.eqb_neq in E. apply Bl_sym. lia. tauto. Qed.
Lemma HM l : maillon tm (lk (at_ l)) (lg (at_ l)) (lg (at_ (l+1)%Z)) (lN (at_ l)) (lT (at_ l)). Proof. rewrite <- at_suiv. apply at_bon. Qed.
Notation nx := (fun l => l+1)%Z. Notation pv := (fun l => l-1)%Z.
Lemma npz l : (l-1+1 = l)%Z. Proof. lia. Qed. Lemma pnz l : (l+1-1 = l)%Z. Proof. lia. Qed.
Notation Sol := (solch Z nx (fun l => lN (at_ l))).
Lemma existe : exists z s, Sol z s.
Proof. exact (chaine Z nx pv pnz tm (fun l => lk (at_ l)) (fun l => lg (at_ l)) (fun l => lN (at_ l)) (fun l => lT (at_ l)) HM). Qed.
Section S.
Variables (z:Z->v4)(s:Z->R). Hypothesis HS : Sol z s.
Definition Kz (l:Z) := lk (at_ l). Definition Wz (l:Z) := lg (at_ l) (z l). Definition Tz (l:Z) := lT (at_ l) (s l).
Lemma HV l : vol tm (Kz l) (Wz l) (Wz (l+1)%Z) (Tz l).
Proof. exact (solch_vol Z nx tm (fun l => lk (at_ l)) (fun l => lg (at_ l)) (fun l => lN (at_ l)) (fun l => lT (at_ l)) HM z s l HS). Qed.
Lemma z_sym j : (forall l, z l = sw (z (2*(j*hz)+1-l)%Z)) /\ forall l, s l = s (2*(j*hz)-l)%Z.
Proof. apply (chaine_unique Z nx pv npz tm (fun l => lk (at_ l)) (fun l => lg (at_ l)) (fun l => lN (at_ l)) (fun l => lT (at_ l)) HM z s (fun l => sw (z (2*(j*hz)+1-l)%Z)) (fun l => s (2*(j*hz)-l)%Z) HS).
 pose proof HS as [a b c]. constructor; auto. intro l. now apply sw_bx. intros l i. set (m := (2*(j*hz)-l)%Z). replace (2*(j*hz)+1-(l+1))%Z with m by (unfold m; lia). replace (2*(j*hz)+1-l)%Z with (m+1)%Z by (unfold m; lia).
 assert (El: l = (2*(j*hz)-m)%Z) by (unfold m; lia). destruct (cen_dec m) as [K|K].
 - pose proof (cen_sym j m K) as K'. rewrite <- El in K'. rewrite (at_cen l K'). cbn [lN LBf]. apply RL; auto using sw_bx. pose proof (HV m) as V. unfold Kz,Wz,Tz in V. rewrite <- at_suiv,(at_cen m K) in V. cbn [lk lg ld lT LBf] in V.
   apply vol_rev in V. rewrite RR_rC in V. cbn [rk] in V. replace (RR (cE (z m))) with (rC cE (sw (z m))) in V by (unfold rC; now rewrite sw_sw). exact V.
 - rewrite El at 1. rewrite (at_sym j m K). cbn [lN rvl]. unfold rN. rewrite !sw_sw. rewrite c. rewrite <- (own_sw (z m) (z (m+1)%Z)). now destruct i. Qed.
Lemma W_cen j : Wz (j*hz+1)%Z = RR (Wz (j*hz)%Z).
Proof. unfold Wz. rewrite <- at_suiv,(at_cen _ (cen_j j)). cbn [ld lg LBf]. unfold rC. do 2 f_equal. rewrite (proj1 (z_sym j) (j*hz)%Z). f_equal. f_equal. lia. Qed.
Notation Q := (Reseau10.Q Wz Tz). Notation tz := (Reseau10.tz Tz). Notation Lam := (Reseau10.Lam Kz).
Lemma Qs A B : sol 1 Q A B. Proof. exact (proj1 (Q_ok tm Kz Wz Tz t0m HV) A B). Qed.
Lemma Qb t : bon (Q t). Proof. apply (Qs (t-1) (t+1)). lra. Qed.
Lemma tzi l : tz l+tm<=tz (l+1)%Z. Proof. exact (Reseau10.tzi tm Kz Wz Tz HV l). Qed.
Lemma tz_lt a b : (a<b)%Z -> tz a<tz b.
Proof. intro K. replace b with (a+Z.of_nat (S (Z.to_nat (b-a-1))))%Z by lia. generalize (Z.to_nat (b-a-1)) as k. induction k as [|k IH]. pose proof (tzi a). simpl Z.of_nat. lra. replace (a+Z.of_nat (S (S k)))%Z with (a+Z.of_nat (S k)+1)%Z by lia. pose proof (tzi (a+Z.of_nat (S k))%Z). lra. Qed.
Lemma tz_le a b : (a<=b)%Z -> tz a<=tz b. Proof. intro K. destruct (Z.eq_dec a b) as [->|n]. lra. apply Rlt_le,tz_lt. lia. Qed.
Lemma NZ l t : tz l<t<tz (l+1)%Z -> aire (Q t)<>0. Proof. exact (proj1 (proj2 (proj2 (Q_ok tm Kz Wz Tz t0m HV))) l t). Qed.
Lemma let_ok l : typ (tiers3 (Lam l)) (Q (tz l)). Proof. exact (lettre_ok tm Kz Wz Tz t0m HV l). Qed.
(* le milieu d'un vol central est un arret *)
Definition mi (l:Z) := (tz l+tz (l+1)%Z)/2.
Lemma arret_cen (c:nat) : Kz (Z.of_nat c) = 3%nat -> Wz (Z.of_nat c+1)%Z = RR (Wz (Z.of_nat c)) -> nul (Q (mi (Z.of_nat c))).
Proof. intros K W. pose proof (proj1 (proj2 (proj2 (proj2 (Q_ok tm Kz Wz Tz t0m HV))))) as F. destruct (F c) as [c1 [a1 [cs1 E1]]]. destruct (F (S c)) as [c2 [a2 [cs2 E2]]].
 replace (tt6 (Tf Tz) c) with (tz (Z.of_nat c)) in E1 by apply tz_pos. replace (tt6 (Tf Tz) (S c)) with (tz (Z.of_nat c+1)%Z) in E2 by (replace (Z.of_nat c+1)%Z with (Z.of_nat (S c)) by lia; apply tz_pos).
 rewrite Pm_act in E1,E2. cbn [deb6] in E2. rewrite act_app in E2. cbn [act] in E2. unfold wf,kf in *. rewrite K in E2. replace (Z.of_nat (S c)) with (Z.of_nat c+1)%Z in E2 by lia. rewrite W in E2.
 set (D := deb6 (fun l => Kz (Z.of_nat l)) c) in *. set (w := Wz (Z.of_nat c)) in *. assert (Sw: sain w) by apply (HV (Z.of_nat c)). destruct Sw as [w1 [w2 w3]].
 rewrite <- ren_S6 in E2 by auto. rewrite pm3_ren,act_rot,rot_rot,<- trv_act in E2.
 assert (E3: act D (S6 w) = rot c1 (-a1) (Q (tz (Z.of_nat c)))) by (rewrite E1; symmetry; now apply rot_inv). rewrite E3,trv_rot,rot_rot in E2.
 eapply (milieu Q _ _ _ _ Qs); [|exact E2]. transitivity ((c2^2+a2^2)*(c1^2+a1^2)). ring. rewrite cs1,cs2. ring. Qed.
Lemma arret_0 : nul (Q (mi 0)).
Proof. pose proof (cen_j 0) as K. rewrite Z.mul_0_l in K. assert (e: Kz 0%Z = 3%nat) by (unfold Kz; now rewrite (at_cen _ K)). pose proof (W_cen 0) as q. rewrite Z.mul_0_l in q. exact (arret_cen 0 e q). Qed.
Lemma arret_h : nul (Q (mi hz)).
Proof. pose proof (cen_j 1) as K. rewrite Z.mul_1_l in K. assert (e: Kz hz = 3%nat) by (unfold Kz; now rewrite (at_cen _ K)). pose proof (W_cen 1) as q. rewrite Z.mul_1_l in q. exact (arret_cen h e q). Qed.
Definition PP := mi hz-mi 0.
Lemma PP0 : 0<PP. Proof. unfold PP,mi. pose proof hz2. pose proof (tz_lt 0 hz ltac:(lia)). pose proof (tz_lt (0+1) (hz+1) ltac:(lia)). lra. Qed.
Lemma periode t : Q (mi 0+(t+2*PP)) = Q (mi 0+t).
Proof. replace (mi 0+(t+2*PP)) with (mi hz+(PP+t)) by (unfold PP; ring). rewrite (sym_arret Q _ Qs arret_h). replace (mi hz-(PP+t)) with (mi 0-t) by (unfold PP; ring). rewrite <- (sym_arret Q _ Qs arret_0). reflexivity. Qed.
(* ---- les lettres ---- *)
Notation ee l := (tiers3 (Lam l)).
Lemma let_S l : Lam (l+1)%Z = pas6 (Lam l) (Kz l). Proof. exact (Lam_S tm Kz Wz Tz HV l). Qed.
Lemma distincts3 l : let '(a,b,c) := Lam l in a<>b /\ b<>c /\ a<>c.
Proof. revert l. apply Reseau10.Zind2. - rewrite (Lam_0 Kz). cbn. repeat split; discriminate.
 - intro l. rewrite let_S. pose proof (HV l) as [Hk _]. destruct (Lam l) as [[a b] c]. destruct Hk as [->|[->| ->]]; cbn [pas6]; intuition congruence. Qed.
Lemma K3 l : Kz l = 3%nat <-> ee (l+1)%Z = ee l.
Proof. rewrite let_S. pose proof (distincts3 l) as D. pose proof (HV l) as [Hk _]. destruct (Lam l) as [[a b] c]. destruct D as [d1 [d2 d3]]. destruct Hk as [->|[->| ->]]; cbn; split; intro E; try discriminate; try reflexivity; exfalso; auto. Qed.
Lemma aire0 l : aire (Q (tz l)) = 0. Proof. apply (let_ok l). Qed.
(* un arret entre deux alignements est un centre de symetrie de toute la suite des alignements *)
Lemma sym_lettres t l : tz l<t<tz (l+1)%Z -> nul (Q t) -> forall j:nat, tz (l+1+Z.of_nat j)%Z-t = t-tz (l-Z.of_nat j)%Z /\ ee (l+1+Z.of_nat j)%Z = ee (l-Z.of_nat j)%Z.
Proof. intros Ht N. pose proof (sym_arret Q t Qs N) as SY. assert (A: forall u, aire (Q (t+u)) = aire (Q (t-u))) by (intro u; rewrite SY; apply aire_trv).
 assert (R: forall j:nat, tz (l+1+Z.of_nat j)%Z-t = t-tz (l-Z.of_nat j)%Z).
 { induction j as [|j IH].
   - replace (l+1+Z.of_nat 0)%Z with (l+1)%Z by lia. replace (l-Z.of_nat 0)%Z with l by lia. destruct (Rtotal_order (tz (l+1)%Z-t) (t-tz l)) as [q|[q|q]]; auto; exfalso.
     + apply (NZ l (t-(tz (l+1)%Z-t))). lra. rewrite <- A. replace (t+(tz (l+1)%Z-t)) with (tz (l+1)%Z) by ring. apply aire0.
     + apply (NZ l (t+(t-tz l))). lra. rewrite A. replace (t-(t-tz l)) with (tz l) by ring. apply aire0.
   - set (i := (l+1+Z.of_nat j)%Z) in *. set (i' := (l-Z.of_nat j)%Z) in *. replace (l+1+Z.of_nat (S j))%Z with (i+1)%Z by (unfold i; lia). replace (l-Z.of_nat (S j))%Z with (i'-1)%Z by (unfold i'; lia).
     pose proof (tz_lt i (i+1) ltac:(lia)) as h1. pose proof (tz_lt (i'-1) i' ltac:(lia)) as h2'. destruct (Rtotal_order (tz (i+1)%Z-t) (t-tz (i'-1)%Z)) as [q|[q|q]]; auto; exfalso.
     + apply (NZ (i'-1)%Z (t-(tz (i+1)%Z-t))). replace (i'-1+1)%Z with i' by lia. lra. rewrite <- A. replace (t+(tz (i+1)%Z-t)) with (tz (i+1)%Z) by ring. apply aire0.
     + apply (NZ i (t+(t-tz (i'-1)%Z))). lra. rewrite A. replace (t-(t-tz (i'-1)%Z)) with (tz (i'-1)%Z) by ring. apply aire0. }
 intro j. split. apply R. pose proof (let_ok (l+1+Z.of_nat j)%Z) as y2. pose proof (let_ok (l-Z.of_nat j)%Z) as y1. specialize (R j).
 replace (tz (l+1+Z.of_nat j)%Z) with (t+(t-tz (l-Z.of_nat j)%Z)) in y2 by lra. rewrite SY in y2. apply (proj1 (typ_trv _ _)) in y2. replace (t-(t-tz (l-Z.of_nat j)%Z)) with (tz (l-Z.of_nat j)%Z) in y2 by ring. exact (typ_unique _ _ _ (Qb _) y2 y1). Qed.
Lemma sym_K t l : tz l<t<tz (l+1)%Z -> nul (Q t) -> forall i, Kz i = 3%nat -> Kz (2*l-i)%Z = 3%nat.
Proof. intros Ht N i Ki. pose proof (sym_lettres t l Ht N) as L. assert (G: forall m, ee (l+1+m)%Z = ee (l-m)%Z).
 { intro m. destruct (Z_le_dec 0 m) as [q|q]. replace m with (Z.of_nat (Z.to_nat m)) by lia. apply L. pose proof (proj2 (L (Z.to_nat (-m-1)))) as E. replace (l+1+Z.of_nat (Z.to_nat (-m-1)))%Z with (l-m)%Z in E by lia. replace (l-Z.of_nat (Z.to_nat (-m-1)))%Z with (l+1+m)%Z in E by lia. now symmetry. }
 apply K3. apply K3 in Ki. pose proof (G (l-i)%Z) as g1. pose proof (G (l-i-1)%Z) as g2. replace (l+1+(l-i))%Z with (2*l-i+1)%Z in g1 by lia. replace (l-(l-i))%Z with i in g1 by lia. replace (l+1+(l-i-1))%Z with (2*l-i)%Z in g2 by lia. replace (l-(l-i-1))%Z with (i+1)%Z in g2 by lia. congruence. Qed.
Lemma K_cen j i : Kz i = 3%nat -> Kz (2*(j*hz)-i)%Z = 3%nat.
Proof. intro E. unfold Kz in *. destruct (cen_dec i) as [K|K]. rewrite (at_cen _ (cen_sym j i K)). reflexivity. rewrite (at_sym j i K). cbn [lk rvl]. now rewrite E. Qed.
Lemma K_H i : (0<i<h)%nat -> Kz (Z.of_nat i) = nth (i-1) (map lk H) 0%nat.
Proof. intro L. unfold Kz,at_. rewrite rr_n by lia. rewrite Bl_a by lia. change 0%nat with (lk dd). now rewrite map_nth. Qed.
Lemma nul_tz (l:nat) : ~nul (Q (tz (Z.of_nat l))).
Proof. intro N. destruct (proj1 (proj2 (proj2 (proj2 (Q_ok tm Kz Wz Tz t0m HV)))) l) as [c [a [cs E]]]. replace (tt6 (Tf Tz) l) with (tz (Z.of_nat l)) in E by apply tz_pos. rewrite E,Pm_act in N. apply nul_rot_inv in N; auto. apply nul_act_inv in N. apply (nul_S6 _ (proj1 (proj2 (HV (Z.of_nat l))))). exact N. Qed.
(* ---- aucun autre arret, si le chemin contient un trou assez long entre deux vols de type 3 ---- *)
Section Seul.
Variables X Y Z0 : list nat. Hypotheses (HX:map lk H = X++3%nat::Y++3%nat::Z0)(X3:~In 3%nat X)(Y3:~In 3%nat Y)(XY:(length X<length Y)%nat)(YZ:(2*length Z0+2<=length Y)%nat).
Lemma hXY : h = (length X+length Y+length Z0+3)%nat.
Proof. unfold h. rewrite <- (map_length lk H),HX. rewrite app_length. cbn [length]. rewrite app_length. cbn [length]. lia. Qed.
Lemma trou i : (0<i<h)%nat -> Kz (Z.of_nat i) = 3%nat -> i = S (length X) \/ (length X+length Y+2<=i)%nat.
Proof. intros L E. rewrite K_H,HX in E by exact L. destruct (Nat.lt_ge_cases (i-1) (length X)) as [a|a]. { rewrite app_nth1 in E by exact a. exfalso. apply X3. rewrite <- E. now apply nth_In. }
 rewrite app_nth2 in E by exact a. destruct (Nat.eq_dec (i-1) (length X)) as [b|b]. left. lia. right. destruct (Nat.le_gt_cases (length X+length Y+2) i) as [c|c]; auto. exfalso.
 replace (i-1-length X)%nat with (S (i-2-length X)) in E by lia. cbn [nth] in E. rewrite app_nth1 in E by lia. apply Y3. rewrite <- E. apply nth_In. lia. Qed.
Theorem pas_d_autre t : mi 0<t<mi hz -> ~nul (Q t).
Proof. intros Ht N. pose proof hXY as hE. pose proof hz2. destruct (decoupe (fun l => tz l) tm t0m tzi t) as [l [L1 L2]].
 assert (M0: tz 0<mi 0<tz (0+1)) by (unfold mi; pose proof (tz_lt 0 (0+1) ltac:(lia)); lra). assert (Mh: tz hz<mi hz<tz (hz+1)) by (unfold mi; pose proof (tz_lt hz (hz+1) ltac:(lia)); lra).
 assert (l0: (0<=l)%Z). { destruct (Z_le_dec 0 l); auto. exfalso. pose proof (tz_le (l+1) 0 ltac:(lia)). lra. }
 assert (lh: (l<=hz)%Z). { destruct (Z_le_dec l hz); auto. exfalso. pose proof (tz_le (hz+1) l ltac:(lia)). lra. }
 assert (L1': tz l<t). { destruct L1 as [q|q]; auto. exfalso. apply (nul_tz (Z.to_nat l)). replace (Z.of_nat (Z.to_nat l)) with l by lia. now rewrite q. }
 pose proof (sym_lettres t l (conj L1' L2) N 0%nat) as [e1 e2]. replace (l+1+Z.of_nat 0)%Z with (l+1)%Z in * by lia. replace (l-Z.of_nat 0)%Z with l in * by lia.
 assert (Et: t = mi l) by (unfold mi; lra). assert (n0: l<>0%Z) by (intros ->; lra). assert (n1: l<>hz) by (intros ->; lra). assert (Kl: Kz l = 3%nat) by now apply K3.
 pose proof (sym_K t l (conj L1' L2) N) as SK. set (i := Z.to_nat l) in *. assert (li: l = Z.of_nat i) by (unfold i; lia). clearbody i. subst l.
 destruct (trou i ltac:(lia) Kl) as [c|c].
 - assert (K0: Kz 0%Z = 3%nat) by (unfold Kz; pose proof (cen_j 0) as K; rewrite Z.mul_0_l in K; now rewrite (at_cen _ K)). apply SK in K0. replace (2*Z.of_nat i-0)%Z with (Z.of_nat (2*i)) in K0 by lia. destruct (trou (2*i) ltac:(lia) K0) as [d|d]; lia.
 - set (de := (hz-Z.of_nat i)%Z). assert (d0: (1<=de)%Z) by (unfold de; lia). assert (D: forall x, Kz x = 3%nat -> Kz (x-2*de)%Z = 3%nat). { intros x Kx. apply (K_cen 1) in Kx. apply SK in Kx. replace (x-2*de)%Z with (2*Z.of_nat i-(2*(1*hz)-x))%Z by (unfold de; lia). exact Kx. }
   assert (I: forall k:nat, Kz (Z.of_nat i-2*de*Z.of_nat k)%Z = 3%nat). { induction k as [|k IH]. replace (Z.of_nat i-2*de*Z.of_nat 0)%Z with (Z.of_nat i) by lia. exact Kl. apply D in IH. replace (Z.of_nat i-2*de*Z.of_nat (S k))%Z with (Z.of_nat i-2*de*Z.of_nat k-2*de)%Z by lia. exact IH. }
   set (s2 := Z.of_nat (length X+length Y+2)) in *. pose proof (Z.div_mod (Z.of_nat i-s2) (2*de) ltac:(lia)) as DM. pose proof (Z.mod_pos_bound (Z.of_nat i-s2) (2*de) ltac:(lia)) as MB. pose proof (Z.div_pos (Z.of_nat i-s2) (2*de) ltac:(unfold s2; lia) ltac:(lia)) as DP.
   set (qq := ((Z.of_nat i-s2)/(2*de))%Z) in *. specialize (I (Z.to_nat (qq+1))). replace (Z.of_nat (Z.to_nat (qq+1))) with (qq+1)%Z in I by lia. set (j := (Z.of_nat i-2*de*(qq+1))%Z) in *.
   assert (J: (s2-2*de<=j<s2)%Z) by (unfold j; lia). assert (ds: (2*de<=Z.of_nat (length Y))%Z) by (unfold de,s2 in *; lia). replace j with (Z.of_nat (Z.to_nat j)) in I by (unfold s2 in *; lia). destruct (trou (Z.to_nat j) ltac:(unfold s2 in *; lia) I) as [d|d]; unfold s2 in *; lia. Qed.
End Seul.
(* ---- le mouvement, avec l'arret a l'instant 0 et les noms voulus ---- *)
Variable ks:list nat. Hypothesis Tk : tous2 ks.
Definition Qa (t:R) : etat := act ks (Q (mi 0+t)).
Lemma Qa_sol A B : sol 1 Qa A B.
Proof. pose proof (sol_dec 1 Q (mi 0+A) (mi 0+B) (-mi 0) (Qs _ _)) as q. replace (mi 0+A+-mi 0) with A in q by ring. replace (mi 0+B+-mi 0) with B in q by ring. unfold Qa. replace (fun t => act ks (Q (mi 0+t))) with (fun t => act ks (Q (t- -mi 0))) by (apply functional_extensionality; intro; do 2 f_equal; ring). exact (act_sol ks _ _ _ q). Qed.
Lemma Qa_bon t : bon (Qa t). Proof. apply act_bon,Qb. Qed.
Lemma Qa_glob : solution_globale 1 1 1 (mv 1 Qa).
Proof. destruct (cons Q (-(Rabs (mi 0)+1)) (Rabs (mi 0)+1) (Qs _ _) (mi 0) 0) as [c1 c2]; [pose proof (Rle_abs (mi 0)); pose proof (Rle_abs (-mi 0)); rewrite Rabs_Ropp in *; pose proof (Rabs_pos (mi 0)); lra|pose proof (Rabs_pos (mi 0)); lra|].
 destruct (HV 0%Z) as [_ [[w1 [w2 w3]] _]]. pose proof (proj1 (proj2 (Q_ok tm Kz Wz Tz t0m HV))) as E0. apply globale_mv. exact Qa_sol. unfold Qa. rewrite Rplus_0_r,act_mom,c1,E0 by apply Qb. apply mom_S6. unfold Qa. rewrite Rplus_0_r,act_ene,c2,E0 by apply Qb. now apply ene_S6. Qed.
Lemma nul_arret f t : nul (f t) -> arret (mv 1 f) t.
Proof. intro K. destruct (K A3) as [a b]. destruct (K A2) as [c d]. unfold arret; cbn [mv vx1 vy1 vx2 vy2 vx3 vy3]. rewrite a,b,c,d. repeat split; field. Qed.
Lemma arret_nul f t : bon (f t) -> arret (mv 1 f) t -> nul (f t).
Proof. intros [_ [_ [_ [h3 h4]]]] K. unfold arret in K; cbn [mv vx1 vy1 vx2 vy2 vx3 vy3] in K. assert (E: f t A3 CU = 0 /\ f t A3 CV = 0 /\ f t A2 CU = 0 /\ f t A2 CV = 0) by lra. destruct E as [a [b [c d]]]. intros [| |]; auto. rewrite h3,h4,a,b,c,d. split; ring. Qed.
Definition ta (l:Z) := tz (l+1)%Z-mi 0. Definition ea (l:Z) := im ks (ee (l+1)%Z).
Lemma Lam_i i : (i<=h)%nat -> Lam (Z.of_nat i) = fs (1,2,3)%nat (firstn i (3%nat::map lk H)).
Proof. intro L. rewrite Lam_n. assert (E: deb6 (kf Kz) i = firstn i (3%nat::map lk H)).
 { revert L. induction i as [|i IH]; intro L. reflexivity. cbn [deb6]. rewrite IH by lia. assert (E: kf Kz i = nth i (3%nat::map lk H) 0%nat). { unfold kf. destruct i as [|i]. unfold Kz. pose proof (cen_j 0) as K. rewrite Z.mul_0_l in K. change (Z.of_nat 0) with 0%Z. now rewrite (at_cen _ K). rewrite K_H by lia. cbn [nth]. f_equal. lia. }
   rewrite E. assert (Lk: (i<length (3%nat::map lk H))%nat) by (cbn [length]; rewrite map_length; unfold h in L; lia). clear -Lk. revert Lk. generalize (3%nat::map lk H) as l. induction i as [|i IH]; intros l K; destruct l as [|x l]; simpl in K; try lia. reflexivity. cbn [firstn nth app]. f_equal. apply IH. lia. }
 rewrite <- E. apply im3_fs,deb6_tous. intro l. apply (HV (Z.of_nat l)). Qed.
Lemma ea_lu i : (i<h)%nat -> ea (Z.of_nat i) = nth i (lets (im3 ks) (3%nat::map lk H)) 0%nat.
Proof. intro L. unfold ea. replace (Z.of_nat i+1)%Z with (Z.of_nat (S i)) by lia. rewrite Lam_i by lia. change (im3 ks) with (map3 (im ks) (1,2,3)%nat). rewrite (proj1 (lets_map3 (im ks) (3%nat::map lk H) (1,2,3)%nat)).
 assert (Ln: (i<length (lets (1,2,3)%nat (3%nat::map lk H)))%nat) by (rewrite lets_len; cbn [length]; rewrite map_length; unfold h in L; lia). rewrite (nth_indep _ 0%nat (im ks 0%nat)) by (rewrite map_length; exact Ln). rewrite map_nth. f_equal. symmetry. apply lets_nth'. rewrite lets_len in Ln. exact Ln. Qed.
Theorem frein_ : solution_globale 1 1 1 (mv 1 Qa) /\ 0<PP /\ arret (mv 1 Qa) 0 /\ arret (mv 1 Qa) PP /\ (forall t, memes_places (mv 1 Qa) (t+2*PP) t) /\
 (forall l, ta l<ta (l+1)%Z) /\ (forall l, type (ea l) (mv 1 Qa) (ta l)) /\ (forall t k, type k (mv 1 Qa) t -> exists l, ta l = t /\ ea l = k) /\
 (forall l t t', ta (l-1)%Z<t<ta l -> ta l<t'<ta (l+1)%Z -> sens (mv 1 Qa) t*sens (mv 1 Qa) t'<0) /\
 ta (-1)<0<ta 0 /\ ta (hz-1)%Z<PP<ta hz /\ sens (mv 1 Qa) 0<>0.
Proof. pose proof PP0 as p0. pose proof (tz_lt 0 (0+1) ltac:(lia)) as z01. pose proof (tz_lt hz (hz+1) ltac:(lia)) as zh.
 split. exact Qa_glob. split. exact p0. split. apply nul_arret. unfold Qa. rewrite Rplus_0_r. apply nul_act,arret_0. split. apply nul_arret. unfold Qa. replace (mi 0+PP) with (mi hz) by (unfold PP; ring). apply nul_act,arret_h.
 split. { intro t. unfold memes_places; cbn [mv x1 y1 x2 y2 x3 y3]. unfold Qa. rewrite periode. repeat split. }
 split. { intro l. unfold ta. pose proof (tz_lt (l+1) (l+1+1) ltac:(lia)). lra. }
 split. { intro l. apply type_typ. lra. apply Qa_bon. unfold ea,ta,Qa. replace (mi 0+(tz (l+1)%Z-mi 0)) with (tz (l+1)%Z) by ring. apply act_typ. exact Tk. apply Qb. apply let_ok. }
 split. { intros t k Hk. apply type_typ in Hk; [|lra|apply Qa_bon]. destruct (decoupe (fun l => tz l) tm t0m tzi (mi 0+t)) as [l [L1 L2]]. cbv beta in L1,L2. destruct (Req_dec (tz l) (mi 0+t)) as [E|N].
   - exists (l-1)%Z. unfold ta,ea. replace (l-1+1)%Z with l by lia. split. lra. apply (typ_unique (Qa t)); auto using Qa_bon. unfold Qa. rewrite <- E. apply act_typ. exact Tk. apply Qb. apply let_ok.
   - exfalso. apply (NZ l (mi 0+t)). lra. apply (act_aire ks). exact Tk. apply Qb. apply Hk. }
 destruct (aire_act ks Tk) as [e [e1 eA]].
 split. { intros l t t' K K'. rewrite !sens_aire. unfold Qa. rewrite !eA by apply Qb. unfold ta in *. pose proof (Q_sens tm Kz Wz Tz t0m HV (l+1)%Z (mi 0+t) (mi 0+t')) as S. rewrite !sens_aire in S. replace (l+1-1)%Z with (l-1+1)%Z in S by lia. specialize (S ltac:(lra) ltac:(lra)). replace (e*aire (Q (mi 0+t))*(e*aire (Q (mi 0+t')))) with (e*e*(aire (Q (mi 0+t))*aire (Q (mi 0+t')))) by ring. rewrite e1. lra. }
 split. { unfold ta,mi. change (-1+1)%Z with 0%Z. change (0+1)%Z with 1%Z in *. lra. } split. { unfold ta,PP,mi. replace (hz-1+1)%Z with hz by lia. change (0+1)%Z with 1%Z in *. lra. }
 rewrite sens_aire. unfold Qa. rewrite Rplus_0_r,eA by apply Qb. intro E. apply Rmult_integral in E. destruct E as [E|E]. rewrite E in e1. lra. apply (NZ 0%Z (mi 0)); auto. unfold mi. lra. Qed.
End S.
End Fr.
