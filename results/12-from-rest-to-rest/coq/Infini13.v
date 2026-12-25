(* In English: a motion that starts at rest and then follows an infinite sequence of flights F given in advance. The solution is at rest in the
   middle of the central flight (arret_0); a second rest would make the sequence of its syzygies periodic (second_arret). *)
(* Un mouvement qui part de l'arret et suit une suite infinie de vols donnee a l'avance. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Repos9 Miroir10 Boucle10 Reseau10.
Require Import Frein13. Import ListNotations. Open Scope R_scope.
Section Inf.
Variables (tm:R)(cE:v4->v4)(NB:v4->v4->R->i5->R)(TB:R->R)(F:nat->lien).
Hypotheses (t0m:0<tm)(ML:maillon tm 3 cE (rC cE) NB TB)(RL:retourne tm 3 cE (rC cE) NB TB)(FB:forall i, bonl tm (F i))(F0:lg (F 0%nat) = rC cE)(FS:forall i, ld (F i) = lg (F (S i))).
Definition LBf := Li 3 cE (rC cE) NB TB.
(* l'arret au rang 0, la suite F, et avant l'arret la suite F a l'envers *)
Definition at_ (l:Z) : lien := match l with Z0 => LBf | Zpos p => F (Nat.pred (Pos.to_nat p)) | Zneg p => rvl (F (Nat.pred (Pos.to_nat p))) end.
Lemma at_p i : at_ (Z.of_nat (S i)) = F i. Proof. cbn [Z.of_nat at_]. now rewrite SuccNat2Pos.id_succ. Qed.
Lemma at_n i : at_ (-Z.of_nat (S i)) = rvl (F i). Proof. cbn [Z.of_nat Z.opp at_]. now rewrite SuccNat2Pos.id_succ. Qed.
Lemma cas3 l : l = 0%Z \/ (exists i, l = Z.of_nat (S i)) \/ exists i, l = (-Z.of_nat (S i))%Z.
Proof. destruct (Z.eq_dec l 0) as [E|N]; auto. right. destruct (Z_lt_dec 0 l). left. exists (Z.to_nat (l-1)). lia. right. exists (Z.to_nat (-l-1)). lia. Qed.
Lemma at_bon l : bonl tm (at_ l). Proof. destruct (cas3 l) as [->|[[i ->]|[i ->]]]. exact ML. rewrite at_p. apply FB. rewrite at_n. apply bonl_rvl,FB. Qed.
Lemma at_suiv l : ld (at_ l) = lg (at_ (l+1)%Z).
Proof. destruct (cas3 l) as [->|[[i ->]|[i ->]]]. - change (0+1)%Z with (Z.of_nat 1). rewrite at_p. cbn [at_ ld LBf]. now symmetry.
 - replace (Z.of_nat (S i)+1)%Z with (Z.of_nat (S (S i))) by lia. rewrite !at_p. apply FS.
 - destruct i as [|i]. replace (-Z.of_nat 1+1)%Z with 0%Z by lia. rewrite at_n. cbn [at_ ld lg rvl LBf]. rewrite F0. apply rC_rC. replace (-Z.of_nat (S (S i))+1)%Z with (-Z.of_nat (S i))%Z by lia. rewrite !at_n. cbn [ld lg rvl]. now rewrite FS. Qed.
Lemma at_sym l : l<>0%Z -> at_ (-l)%Z = rvl (at_ l).
Proof. intro N. destruct (cas3 l) as [->|[[i ->]|[i ->]]]. congruence. rewrite at_n,at_p. reflexivity. rewrite Z.opp_involutive,at_p,at_n. now rewrite rvl_rvl. Qed.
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
Lemma z_sym : (forall l, z l = sw (z (1-l)%Z)) /\ forall l, s l = s (-l)%Z.
Proof. apply (chaine_unique Z nx pv npz tm (fun l => lk (at_ l)) (fun l => lg (at_ l)) (fun l => lN (at_ l)) (fun l => lT (at_ l)) HM z s (fun l => sw (z (1-l)%Z)) (fun l => s (-l)%Z) HS).
 pose proof HS as [a b c]. constructor; auto. intro l. now apply sw_bx. intros l i. set (m := (-l)%Z). replace (1-(l+1))%Z with m by (unfold m; lia). replace (1-l)%Z with (m+1)%Z by (unfold m; lia).
 assert (El: l = (-m)%Z) by (unfold m; lia). destruct (Z.eq_dec m 0) as [K|K].
 - assert (l0: l = 0%Z) by lia. rewrite l0 at 1. cbn [at_ lN LBf]. apply RL; auto using sw_bx. pose proof (HV m) as V. unfold Kz,Wz,Tz in V. rewrite <- at_suiv,K in V. cbn [at_ lk lg ld lT LBf] in V. rewrite <- K in V.
   apply vol_rev in V. rewrite RR_rC in V. cbn [rk] in V. replace (RR (cE (z m))) with (rC cE (sw (z m))) in V by (unfold rC; now rewrite sw_sw). exact V.
 - rewrite El at 1. rewrite (at_sym m K). cbn [lN rvl]. unfold rN. rewrite !sw_sw. rewrite c. rewrite <- (own_sw (z m) (z (m+1)%Z)). now destruct i. Qed.
Lemma W_cen : Wz 1%Z = RR (Wz 0%Z).
Proof. unfold Wz. change 1%Z with (0+1)%Z at 1. rewrite <- at_suiv. cbn [at_ ld lg LBf]. unfold rC. do 2 f_equal. exact (eq_sym (proj1 z_sym 0%Z)). Qed.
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
Proof. intros K W. pose proof (proj1 (proj2 (proj2 (proj2 (Q_ok tm Kz Wz Tz t0m HV))))) as FF. destruct (FF c) as [c1 [a1 [cs1 E1]]]. destruct (FF (S c)) as [c2 [a2 [cs2 E2]]].
 replace (tt6 (Tf Tz) c) with (tz (Z.of_nat c)) in E1 by apply tz_pos. replace (tt6 (Tf Tz) (S c)) with (tz (Z.of_nat c+1)%Z) in E2 by (replace (Z.of_nat c+1)%Z with (Z.of_nat (S c)) by lia; apply tz_pos).
 rewrite Pm_act in E1,E2. cbn [deb6] in E2. rewrite act_app in E2. cbn [act] in E2. unfold wf,kf in *. rewrite K in E2. replace (Z.of_nat (S c)) with (Z.of_nat c+1)%Z in E2 by lia. rewrite W in E2.
 set (D := deb6 (fun l => Kz (Z.of_nat l)) c) in *. set (w := Wz (Z.of_nat c)) in *. assert (Sw: sain w) by apply (HV (Z.of_nat c)). destruct Sw as [w1 [w2 w3]].
 rewrite <- ren_S6 in E2 by auto. rewrite pm3_ren,act_rot,rot_rot,<- trv_act in E2.
 assert (E3: act D (S6 w) = rot c1 (-a1) (Q (tz (Z.of_nat c)))) by (rewrite E1; symmetry; now apply rot_inv). rewrite E3,trv_rot,rot_rot in E2.
 eapply (milieu Q _ _ _ _ Qs); [|exact E2]. transitivity ((c2^2+a2^2)*(c1^2+a1^2)). ring. rewrite cs1,cs2. ring. Qed.
Lemma arret_0 : nul (Q (mi 0)). Proof. exact (arret_cen 0 eq_refl W_cen). Qed.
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
Lemma nul_tz (l:nat) : ~nul (Q (tz (Z.of_nat l))).
Proof. intro N. destruct (proj1 (proj2 (proj2 (proj2 (Q_ok tm Kz Wz Tz t0m HV)))) l) as [c [a [cs E]]]. replace (tt6 (Tf Tz) l) with (tz (Z.of_nat l)) in E by apply tz_pos. rewrite E,Pm_act in N. apply nul_rot_inv in N; auto. apply nul_act_inv in N. apply (nul_S6 _ (proj1 (proj2 (HV (Z.of_nat l))))). exact N. Qed.
(* un second arret rendrait la suite des alignements periodique, chaque periode etant faite d'un mot suivi du meme mot a l'envers *)
Theorem second_arret t : t<>mi 0 -> nul (Q t) -> exists l:nat, (1<=l)%nat /\ (forall i, ee (i+2*Z.of_nat l)%Z = ee i) /\ forall j:nat, ee (Z.of_nat l+1+Z.of_nat j)%Z = ee (Z.of_nat l-Z.of_nat j)%Z.
Proof. intros Nt N0. assert (M0: tz 0<mi 0<tz (0+1)) by (unfold mi; pose proof (tz_lt 0 (0+1) ltac:(lia)); lra).
 assert (P: exists t', mi 0<t' /\ nul (Q t')). { destruct (Rtotal_order t (mi 0)) as [q|[q|q]]; [|contradiction|exists t; auto]. exists (mi 0+(mi 0-t)). split. lra. rewrite (sym_arret Q _ Qs arret_0). replace (mi 0-(mi 0-t)) with t by ring. now rewrite nul_trv. }
 clear t Nt N0. destruct P as [t [Ht N]]. destruct (decoupe (fun l => tz l) tm t0m tzi t) as [l [L1 L2]]. cbv beta in L1,L2.
 assert (l0: (0<=l)%Z). { destruct (Z_le_dec 0 l); auto. exfalso. pose proof (tz_le (l+1) 0 ltac:(lia)). lra. }
 assert (L1': tz l<t). { destruct L1 as [q|q]; auto. exfalso. apply (nul_tz (Z.to_nat l)). replace (Z.of_nat (Z.to_nat l)) with l by lia. now rewrite q. }
 assert (G: forall t l, tz l<t<tz (l+1)%Z -> nul (Q t) -> forall m, ee (l+1+m)%Z = ee (l-m)%Z).
 { intros tq lq Hq Nq m. pose proof (sym_lettres tq lq Hq Nq) as L. destruct (Z_le_dec 0 m) as [q|q]. replace m with (Z.of_nat (Z.to_nat m)) by lia. apply L. pose proof (proj2 (L (Z.to_nat (-m-1)))) as E. replace (lq+1+Z.of_nat (Z.to_nat (-m-1)))%Z with (lq-m)%Z in E by lia. replace (lq-Z.of_nat (Z.to_nat (-m-1)))%Z with (lq+1+m)%Z in E by lia. now symmetry. }
 pose proof (G t l (conj L1' L2) N) as g1. pose proof (G (mi 0) 0%Z M0 arret_0) as g0.
 assert (n0: l<>0%Z). { intros ->. pose proof (proj1 (sym_lettres t 0 (conj L1' L2) N 0%nat)) as e1. replace (0+1+Z.of_nat 0)%Z with (0+1)%Z in e1 by lia. replace (0-Z.of_nat 0)%Z with 0%Z in e1 by lia. unfold mi in Ht. lra. }
 exists (Z.to_nat l). replace (Z.of_nat (Z.to_nat l)) with l by lia. split. lia. split. intro i. replace (i+2*l)%Z with (l+1+(i+l-1))%Z by lia. rewrite g1. replace (l-(i+l-1))%Z with (0+1+(-i))%Z by lia. rewrite g0. f_equal. f_equal. lia. intro j. apply g1. Qed.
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
Lemma kf_F i : deb6 (kf Kz) (S i) = 3%nat::map (fun j => lk (F j)) (seq 0 i).
Proof. induction i as [|i IH]. reflexivity. rewrite seq_S,map_app. change (deb6 (kf Kz) (S (S i))) with (deb6 (kf Kz) (S i)++[kf Kz (S i)]). rewrite IH. cbn [app map]. do 2 f_equal. unfold kf,Kz. now rewrite at_p. Qed.
Lemma ea_lu i n : (i<=n)%nat -> ea (Z.of_nat i) = nth i (lets (im3 ks) (3%nat::map (fun j => lk (F j)) (seq 0 n))) 0%nat.
Proof. intro L. unfold ea. replace (Z.of_nat i+1)%Z with (Z.of_nat (S i)) by lia. set (kl := (3%nat::map (fun j => lk (F j)) (seq 0 n))). assert (Lk: length kl = S n) by (unfold kl; cbn [length]; now rewrite map_length,seq_length).
 assert (E: Lam (Z.of_nat (S i)) = fs (1,2,3)%nat (firstn (S i) kl)). { rewrite Lam_n,kf_F. unfold kl. cbn [firstn]. rewrite firstn_map. replace (firstn i (seq 0 n)) with (seq 0 i). apply im3_fs. intros k [<-|K]. right; now right. apply in_map_iff in K. destruct K as [j [<- _]]. pose proof (HV (Z.of_nat (S j))) as [q _]. unfold Kz in q. now rewrite at_p in q.
   replace n with (i+(n-i))%nat by lia. rewrite seq_app,firstn_app,seq_length,Nat.sub_diag. cbn [firstn]. rewrite app_nil_r. symmetry. apply firstn_all2. rewrite seq_length. lia. }
 rewrite E. change (im3 ks) with (map3 (im ks) (1,2,3)%nat). rewrite (proj1 (lets_map3 (im ks) kl (1,2,3)%nat)). assert (Ln: (i<length (lets (1,2,3)%nat kl))%nat) by (rewrite lets_len,Lk; lia). rewrite (nth_indep _ 0%nat (im ks 0%nat)) by (rewrite map_length; exact Ln). rewrite map_nth. f_equal. symmetry. apply lets_nth'. rewrite Lk. lia. Qed.
Theorem infini_ : solution_globale 1 1 1 (mv 1 Qa) /\ arret (mv 1 Qa) 0 /\
 (forall l, ta l<ta (l+1)%Z) /\ (forall l, type (ea l) (mv 1 Qa) (ta l)) /\ (forall t k, type k (mv 1 Qa) t -> exists l, ta l = t /\ ea l = k) /\
 (forall l t t', ta (l-1)%Z<t<ta l -> ta l<t'<ta (l+1)%Z -> sens (mv 1 Qa) t*sens (mv 1 Qa) t'<0) /\
 ta (-1)<0<ta 0 /\ sens (mv 1 Qa) 0<>0 /\
 (forall t, t<>0 -> arret (mv 1 Qa) t -> exists l:nat, (1<=l)%nat /\ (forall i, ea (i+2*Z.of_nat l)%Z = ea i) /\ forall j:nat, ea (Z.of_nat l+Z.of_nat j)%Z = ea (Z.of_nat l-1-Z.of_nat j)%Z).
Proof. pose proof (tz_lt 0 (0+1) ltac:(lia)) as z01.
 split. exact Qa_glob. split. apply nul_arret. unfold Qa. rewrite Rplus_0_r. apply nul_act,arret_0.
 split. { intro l. unfold ta. pose proof (tz_lt (l+1) (l+1+1) ltac:(lia)). lra. }
 split. { intro l. apply type_typ. lra. apply Qa_bon. unfold ea,ta,Qa. replace (mi 0+(tz (l+1)%Z-mi 0)) with (tz (l+1)%Z) by ring. apply act_typ. exact Tk. apply Qb. apply let_ok. }
 split. { intros t k Hk. apply type_typ in Hk; [|lra|apply Qa_bon]. destruct (decoupe (fun l => tz l) tm t0m tzi (mi 0+t)) as [l [L1 L2]]. cbv beta in L1,L2. destruct (Req_dec (tz l) (mi 0+t)) as [E|N].
   - exists (l-1)%Z. unfold ta,ea. replace (l-1+1)%Z with l by lia. split. lra. apply (typ_unique (Qa t)); auto using Qa_bon. unfold Qa. rewrite <- E. apply act_typ. exact Tk. apply Qb. apply let_ok.
   - exfalso. apply (NZ l (mi 0+t)). lra. apply (act_aire ks). exact Tk. apply Qb. apply Hk. }
 destruct (aire_act ks Tk) as [e [e1 eA]].
 split. { intros l t t' K K'. rewrite !sens_aire. unfold Qa. rewrite !eA by apply Qb. unfold ta in *. pose proof (Q_sens tm Kz Wz Tz t0m HV (l+1)%Z (mi 0+t) (mi 0+t')) as S. rewrite !sens_aire in S. replace (l+1-1)%Z with (l-1+1)%Z in S by lia. specialize (S ltac:(lra) ltac:(lra)). replace (e*aire (Q (mi 0+t))*(e*aire (Q (mi 0+t')))) with (e*e*(aire (Q (mi 0+t))*aire (Q (mi 0+t')))) by ring. rewrite e1. lra. }
 split. { unfold ta,mi. change (-1+1)%Z with 0%Z. change (0+1)%Z with 1%Z in *. lra. }
 split. { rewrite sens_aire. unfold Qa. rewrite Rplus_0_r,eA by apply Qb. intro E. apply Rmult_integral in E. destruct E as [E|E]. rewrite E in e1. lra. apply (NZ 0%Z (mi 0)); auto. unfold mi. lra. }
 intros t Nt A. apply (arret_nul Qa) in A; [|apply Qa_bon]. apply nul_act_inv in A. destruct (second_arret (mi 0+t) ltac:(lra) A) as [l [l1 [p1 p2]]]. exists l. split. exact l1. unfold ea. split. intro i. f_equal. replace (i+2*Z.of_nat l+1)%Z with (i+1+2*Z.of_nat l)%Z by lia. apply p1. intro j. f_equal. replace (Z.of_nat l+Z.of_nat j+1)%Z with (Z.of_nat l+1+Z.of_nat j)%Z by lia. rewrite p2. f_equal. f_equal. lia. Qed.
End S.
End Inf.
