(* Resultat IX : la solution d'une suite bi-infinie de maillons, ses alignements et leurs lettres (comme Suite6, avec les vols F et LB). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9.
Import ListNotations. Open Scope R_scope.
Section Ch.
Variables (kP kF:nat->nat) (cP cF:nat->v4->v4) (NP NF:nat->v4->v4->R->i5->R) (NB:v4->v4->R->i5->R) (TP TF:nat->R->R) (TB:R->R) (tm:R).
Hypothesis t0m : 0<tm.
Hypothesis MP : forall i, (i<nP)%nat -> maillon tm (kP i) (cP i) (cP (S i)) (NP i) (TP i).
Hypothesis MF : forall i, (i<nF)%nat -> maillon tm (kF i) (cF i) (cF (S i)) (NF i) (TF i).
Hypothesis ML : maillon tm 3 (cF nF) (rC (cF nF)) NB TB.
Hypotheses (B0:cF O = cP O)(SB:rC (cP O) = cP O)(SA:rC (cP nP) = cP nP).
Notation kt := (kt kP kF). Notation Nt := (Nt NP NF NB). Notation Tt := (Tt TP TF TB). Notation gau := (gau cP cF).
Variable ty : Z->lt6. Hypotheses (Hb:forall l, bon6 (ty l))(Hc:forall l, comp6 (ty l) (ty (l+1)%Z)).
Variables (z:Z->v4) (s:Z->R). Hypothesis HZ : solch Z (fun l => l+1)%Z (fun l => Nt (ty l)) z s.
Variable g : list nat. Hypothesis Hg : tous2 g.
Notation wf := (wf cP cF ty z). Notation kf := (kf kP kF ty). Notation Tf := (Tf TP TF TB ty s). Notation wba := (wba cP cF ty z). Notation kba := (kba kP kF ty). Notation Tba := (Tba TP TF TB ty s).
Notation tz := (tz TP TF TB ty s). Notation Wz := (Wz cP cF ty z).
Definition Qg6 (t:R) : etat := act g (Qz cP cF TP TF TB ty z s t).
Lemma vol_z l : vol tm (kt (ty l)) (Wz l) (Wz (l+1)%Z) (Tt (ty l) (s l)). Proof. exact (vol_l kP kF cP cF NP NF NB TP TF TB tm MP MF ML B0 SB SA ty Hb Hc z s HZ l). Qed.
Lemma sain_z l : sain (Wz l). Proof. apply (vol_z l). Qed.
Lemma kt2 l : lt2 (kt (ty l)). Proof. apply (vol_z l). Qed.
Lemma Q0ok : (forall A B, sol 1 (Qz cP cF TP TF TB ty z s) A B) /\ Qz cP cF TP TF TB ty z s 0 = S6 (Wz 0) /\ (forall l t, tz l<t<tz (l+1)%Z -> aire (Qz cP cF TP TF TB ty z s t)<>0) /\
 (forall l, exists c a, c^2+a^2 = 1 /\ Qz cP cF TP TF TB ty z s (tt6 Tf l) = rot c a (Pm kf l (S6 (wf l)))) /\ (forall l, exists c a, c^2+a^2 = 1 /\ ren (Qz cP cF TP TF TB ty z s (-tt6 Tba l)) = rot c a (Pm kba l (S6 (wba l)))).
Proof. exact (Qz_ok kP kF cP cF NP NF NB TP TF TB tm t0m MP MF ML B0 SB SA ty Hb Hc z s HZ). Qed.
Lemma Qg_sol A B : sol 1 Qg6 A B. Proof. unfold Qg6. apply act_sol. apply Q0ok. Qed.
Lemma bonQ t : bon (Qz cP cF TP TF TB ty z s t). Proof. apply (proj1 Q0ok (t-1) (t+1)). lra. Qed.
Lemma bonQg t : bon (Qg6 t). Proof. apply act_bon,bonQ. Qed.
Theorem Qg_glob : solution_globale 1 1 1 (mv 1 Qg6).
Proof. destruct (sain_z 0) as [a [b c]]. apply globale_mv. apply Qg_sol. unfold Qg6. rewrite act_mom by apply bonQ. rewrite (proj1 (proj2 Q0ok)). apply mom_S6. unfold Qg6. rewrite act_ene by apply bonQ. rewrite (proj1 (proj2 Q0ok)). now apply ene_S6. Qed.
Lemma tzi l : tz l+tm<=tz (l+1)%Z. Proof. exact (tz_inc kP kF cP cF NP NF NB TP TF TB tm MP MF ML B0 SB SA ty Hb Hc z s HZ l). Qed.
Lemma aire_entre l t : tz l<t<tz (l+1)%Z -> aire (Qg6 t)<>0.
Proof. intros H A. unfold Qg6 in A. apply act_aire in A; auto using bonQ. now apply (proj1 (proj2 (proj2 Q0ok)) l t H). Qed.
(* les lettres *)
Definition kn (i:nat) := kt (ty (-Z.of_nat (S i))%Z).
Definition Lam (l:Z) : et3 := im3 (g++if Z.leb 0 l then deb6 kf (Z.to_nat l) else deb6 kn (Z.to_nat (-l))).
Lemma Lam_0 : Lam 0 = im3 g. Proof. unfold Lam. simpl. now rewrite app_nil_r. Qed.
Lemma Lam_n n : Lam (Z.of_nat n) = im3 (g++deb6 kf n). Proof. unfold Lam. replace (Z.leb 0 (Z.of_nat n)) with true by (symmetry; apply Z.leb_le; lia). now rewrite Nat2Z.id. Qed.
Lemma Lam_m n : Lam (-Z.of_nat n)%Z = im3 (g++deb6 kn n). Proof. unfold Lam. destruct (Z.leb 0 (-Z.of_nat n)) eqn:E. apply Z.leb_le in E. assert (n = 0)%nat by lia. subst n. reflexivity. now rewrite Z.opp_involutive,Nat2Z.id. Qed.
Lemma pas6_inv a k : lt2 k -> pas6 (pas6 a k) k = a. Proof. destruct a as [[a b] c]. intros [->|[->| ->]]; reflexivity. Qed.
Lemma Lam_S l : Lam (l+1)%Z = pas6 (Lam l) (kt (ty l)).
Proof. destruct (Z_le_dec 0 l) as [H|H].
 - replace l with (Z.of_nat (Z.to_nat l)) by lia. set (n := Z.to_nat l). replace (Z.of_nat n+1)%Z with (Z.of_nat (S n)) by lia. rewrite !Lam_n. cbn [deb6]. rewrite app_assoc. apply im3_S. apply kt2.
 - replace l with (-Z.of_nat (S (Z.to_nat (-l-1))))%Z by lia. set (n := Z.to_nat (-l-1)). replace (-Z.of_nat (S n)+1)%Z with (-Z.of_nat n)%Z by lia. rewrite !Lam_m. cbn [deb6]. rewrite (app_assoc g). rewrite im3_S by apply kt2. unfold kn at 3. rewrite pas6_inv; auto. apply kt2. Qed.
Lemma lettre_ok l : typ (tiers3 (Lam l)) (Qg6 (tz l)).
Proof. unfold Qg6. destruct (Z_le_dec 0 l) as [H|H].
 - replace l with (Z.of_nat (Z.to_nat l)) by lia. set (n := Z.to_nat l). rewrite Lam_n. unfold im3,tiers3. cbn [snd]. rewrite im_app. replace (tz (Z.of_nat n)) with (tt6 Tf n) by (symmetry; apply tz_pos). apply act_typ; auto using bonQ.
   destruct (proj1 (proj2 (proj2 (proj2 Q0ok))) n) as [c [a [cs ->]]]. apply typ_rot; auto. rewrite Pm_act. destruct (sain_z (Z.of_nat n)) as [w1 [w2 _]]. apply act_typ. apply deb6_tous. intro; apply kt2. now apply bon_S6. now apply typ_S6.
 - replace l with (-Z.of_nat (Z.to_nat (-l)))%Z by lia. set (n := Z.to_nat (-l)). rewrite Lam_m. unfold im3,tiers3. cbn [snd]. rewrite im_app. replace (tz (-Z.of_nat n)%Z) with (-tt6 Tba n) by (symmetry; apply tz_neg). apply act_typ; auto using bonQ.
   destruct (proj2 (proj2 (proj2 (proj2 Q0ok))) n) as [c [a [cs E]]]. rewrite <- (ren_ren (Qz _ _ _ _ _ _ _ _ _)). assert (Bn: tous2 (deb6 kn n)) by (apply deb6_tous; intro; apply kt2).
   assert (D: deb6 kba n = map rk (deb6 kn n)). { clear. induction n as [|n IH]; simpl deb6; auto. rewrite map_app,IH. reflexivity. }
   replace (im (deb6 kn n) 3%nat) with (tr (im (deb6 kba n) 3%nat)) by (rewrite D,tr_im; auto). apply typ_ren. now apply bon_ren,bonQ. rewrite E. apply typ_rot; auto. rewrite Pm_act.
   destruct (sain_z (-Z.of_nat n)%Z) as [w1 [w2 _]]. destruct (sain_RR _ (sain_z (-Z.of_nat n)%Z)) as [w3 [w4 _]]. apply act_typ. apply deb6_tous. intro i. unfold Chemin9.kba. apply lt2_rk,kt2. now apply bon_S6. now apply typ_S6. Qed.
Theorem Qg_real : realise (mv 1 Qg6) (fun l => tiers3 (Lam l)).
Proof. exists tz. split. intro n. pose proof (tzi n). lra. split. intro n. apply type_typ. lra. apply bonQg. apply lettre_ok.
 intros t k Ht. apply type_typ in Ht; [|lra|apply bonQg]. destruct (decoupe tz tm t0m tzi t) as [l [Hl1 Hl2]]. destruct (Req_dec (tz l) t) as [E|N]. exists l. split; auto. apply (typ_unique (Qg6 t)); auto using bonQg. rewrite <- E. apply lettre_ok. exfalso. apply (aire_entre l t). lra. apply Ht. Qed.
End Ch.
