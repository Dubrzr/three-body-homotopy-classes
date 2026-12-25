(* Resultat VI, theoreme B : a partir d'un atlas de maillons, toute suite (n_j) d'entiers >= 4 est realisee par un mouvement. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin6 Real6 Suite6 Mots6 Blocs6 Blc6.
Import ListNotations. Open Scope R_scope.
Lemma kt0_lt2 a : bon6 a -> lt2 (kt0 a).
Proof. assert (HP: forall i, (i<nP)%nat -> lt2 (kP i)). { intros i Hi. unfold nP in Hi. do 8 (destruct i as [|i]; [unfold lt2; vm_compute; auto|]). lia. }
 assert (HQ: forall i, (i<nQ)%nat -> lt2 (kQ i)). { intros i Hi. assert (A: forallb (fun i => orb (Nat.eqb (kQ i) 1) (Nat.eqb (kQ i) 2)) (seq 0 93) = true) by (vm_compute; reflexivity). rewrite forallb_forall in A. specialize (A i). rewrite in_seq in A. unfold nQ in Hi. specialize (A ltac:(lia)). apply orb_true_iff in A. destruct A as [A|A]; apply Nat.eqb_eq in A; [left|right]; auto. }
 destruct a as [i|i|i|i]; cbn [bon6]; intro H; unfold kt0; cbn [kt]; auto; [destruct (HP i H) as [-> | ->]|destruct (HQ i H) as [-> | ->]]; [right|left|right|left]; reflexivity. Qed.
(* une suite d'etats de noms avance lettre par lettre *)
Section Av.
Variables (L:Z->et3) (k:Z->nat). Hypothesis HL : forall l, L (l+1)%Z = pas6 (L l) (k l).
Lemma avance ks : forall a, (forall i, (i<length ks)%nat -> k (a+Z.of_nat i)%Z = nth i ks 0%nat) -> L (a+Z.of_nat (length ks))%Z = fs (L a) ks /\ forall i, (i<length ks)%nat -> tiers3 (L (a+Z.of_nat i+1)%Z) = nth i (lets (L a) ks) 0%nat.
Proof. induction ks as [|x r IH]; intros a H. split. simpl. now rewrite Z.add_0_r. intros i Hi; simpl in Hi; lia. assert (E: L (a+1)%Z = pas6 (L a) x). { rewrite HL. f_equal. specialize (H 0%nat ltac:(simpl; lia)). rewrite Z.add_0_r in H. exact H. }
 destruct (IH (a+1)%Z) as [I1 I2]. { intros i Hi. specialize (H (S i) ltac:(simpl; lia)). replace (a+1+Z.of_nat i)%Z with (a+Z.of_nat (S i))%Z by lia. exact H. }
 split. - cbn [length fs]. rewrite <- E,<- I1. f_equal. lia. - intros [|i] Hi. cbn [lets nth]. rewrite <- E. f_equal. f_equal. lia. cbn [lets nth]. rewrite <- E,<- I2 by (simpl in Hi; lia). f_equal. f_equal. lia. Qed.
End Av.
Lemma pas6_inj k a b : lt2 k -> pas6 a k = pas6 b k -> a = b. Proof. intros H E. rewrite <- (pas6_inv a k H),<- (pas6_inv b k H). now rewrite E. Qed.
Lemma fs_inj ks : (forall k, In k ks -> lt2 k) -> forall a b, fs a ks = fs b ks -> a = b.
Proof. induction ks as [|k r IH]; intros H a b E; simpl in E; auto. apply (pas6_inj k). apply H; now left. apply (IH (fun x Hx => H x (or_intror Hx)) _ _ E). Qed.
Lemma map3_map3 f g s : map3 f (map3 g s) = map3 (fun k => f (g k)) s. Proof. destruct s as [[a b] c]. reflexivity. Qed.
Section ThB.
Variables (cP cQ:nat->v4->v4) (NP NQ:nat->v4->v4->R->i5->R) (TP TQ:nat->R->R) (tm:R).
Hypothesis t0m : 0<tm.
Hypothesis MP : forall i, (i<nP)%nat -> maillon tm (kP i) (cP i) (cP (S i)) (NP i) (TP i).
Hypothesis MQ : forall i, (i<nQ)%nat -> maillon tm (kQ i) (cQ i) (cQ (S i)) (NQ i) (TQ i).
Hypotheses (B0:cQ O = cP O)(SB:rC (cP O) = cP O)(SA:rC (cP nP) = cP nP)(SK:rC (cQ nQ) = cQ nQ).
Variable n:Z->nat. Hypothesis Hn : forall j, (4<=n j)%nat.
Definition blB (j:Z) := Bl (n j).
Lemma blB_ne j : blB j<>[]. Proof. intro E. pose proof (len_Bl (n j) (Hn j)) as q. unfold blB in E. rewrite E in q. simpl in q. lia. Qed.
Definition tyB := cat lt6 (LP 0) blB.
Lemma HbB l : bon6 (tyB l). Proof. apply (cat_bon blB (LQr 32) blB_ne). intro; apply Bl_ok. Qed.
Lemma HcB l : comp6 (tyB l) (tyB (l+1)%Z). Proof. apply (cat_comp blB (LQr 32) blB_ne); intro; apply Bl_ok. Qed.
Notation d := (dd lt6 blB).
Lemma lenB j : length (blB j) = length (X_ (n j)). Proof. unfold blB. now rewrite len_Bl,len_X by apply Hn. Qed.
Section L.
Variable L:Z->et3. Hypotheses (L0:L 0%Z = (1,2,3)%nat)(LS:forall l, L (l+1)%Z = pas6 (L l) (kt0 (tyB l))).
Lemma ks_ok j i : (i<length (kss (n j)))%nat -> kt0 (tyB (d j+Z.of_nat i)%Z) = nth i (kss (n j)) 0%nat.
Proof. intro H. unfold kss in *. rewrite map_length in H. unfold tyB. rewrite (cat_ok lt6 (LP 0) blB blB_ne j i H). unfold blB. rewrite (nth_indep _ 0%nat (kt0 (LP 0))) by now rewrite map_length. now rewrite map_nth. Qed.
Lemma lt2_ks j k : In k (kss (n j)) -> lt2 k.
Proof. intro H. destruct (In_nth _ _ 0%nat H) as [i [Hi E]]. rewrite <- ks_ok in E by auto. rewrite <- E. apply kt0_lt2,HbB. Qed.
Lemma bloc_suiv j s : fs s (kss (n j)) = L (d (j+1)%Z) <-> s = L (d j).
Proof. destruct (avance L (fun l => kt0 (tyB l)) LS (kss (n j)) (d j) (fun i Hi => ks_ok j i Hi)) as [E _]. replace (d (j+1)%Z) with (d j+Z.of_nat (length (kss (n j))))%Z by (rewrite dd_S; unfold len,kss,blB; now rewrite map_length). rewrite E. split. apply fs_inj. exact (lt2_ks j). now intros ->. Qed.
Lemma debut_p m : L (d (Z.of_nat m)) = map3 (sj (Z.of_nat m)) (1,2,3)%nat.
Proof. induction m as [|m IH]. exact L0. replace (Z.of_nat (S m)) with (Z.of_nat m+1)%Z by lia. rewrite <- (proj2 (bloc_suiv (Z.of_nat m) _) (eq_sym IH)),fs_map,(proj2 (lets_Bl (n (Z.of_nat m)) (Hn _))). unfold map3. now rewrite !sj_S'. Qed.
Lemma debut_n m : L (d (-Z.of_nat m)%Z) = map3 (sj (-Z.of_nat m)%Z) (1,2,3)%nat.
Proof. induction m as [|m IH]. exact L0. symmetry. apply (proj1 (bloc_suiv (-Z.of_nat (S m))%Z _)). replace (-Z.of_nat (S m)+1)%Z with (-Z.of_nat m)%Z by lia. rewrite IH,fs_map,(proj2 (lets_Bl (n (-Z.of_nat (S m))%Z) (Hn _))). replace (-Z.of_nat m)%Z with (-Z.of_nat (S m)+1)%Z by lia. unfold map3. now rewrite !sj_S'. Qed.
Lemma debut j : L (d j) = map3 (sj j) (1,2,3)%nat.
Proof. destruct (Z_le_dec 0 j). replace j with (Z.of_nat (Z.to_nat j)) by lia. apply debut_p. replace j with (-Z.of_nat (Z.to_nat (-j)))%Z by lia. apply debut_n. Qed.
Lemma lettres_B j i : (i<length (X_ (n j)))%nat -> tiers3 (L (d j+Z.of_nat i+1)%Z) = nth i (map (sj j) (X_ (n j))) 0%nat.
Proof. intro H. destruct (avance L (fun l => kt0 (tyB l)) LS (kss (n j)) (d j) (fun i Hi => ks_ok j i Hi)) as [_ E]. rewrite E. 2:{ unfold kss. rewrite map_length. fold (blB j). now rewrite lenB. } rewrite debut,lets_map,(proj1 (lets_Bl (n j) (Hn j))). reflexivity. Qed.
End L.
Theorem thB : exists (q:mouvement) (sigma:Z->nat) (d:Z->Z), solution_globale 1 1 1 q /\ realise q sigma /\ d 0%Z = 0%Z /\ (forall j, d (j+1)%Z = (d j+Z.of_nat (length (X_ (n j))))%Z) /\
 forall j i, (i<length (X_ (n j)))%nat -> sigma (d j+Z.of_nat i)%Z = nth i (map (sj j) (X_ (n j))) 0%nat.
Proof. destruct (chaine_ex kP kQ cP cQ NP NQ TP TQ tm MP MQ B0 SB SA SK tyB HbB HcB) as [z [s HZ]]. assert (Hg: tous2 []) by (intros k []).
 pose proof (Qg_glob kP kQ cP cQ NP NQ TP TQ tm t0m MP MQ B0 SB SA SK tyB HbB HcB z s HZ []) as G. pose proof (Qg_real kP kQ cP cQ NP NQ TP TQ tm t0m MP MQ B0 SB SA SK tyB HbB HcB z s HZ [] Hg) as RE.
 pose proof (Lam_S kP kQ cP cQ NP NQ TP TQ tm MP MQ B0 SB SA SK tyB HbB HcB z s HZ []) as LS. pose proof (Lam_0 kP kQ tyB []) as L0.
 set (L := Lam kP kQ tyB []) in *. set (q := mv 1 (Qg6 cP cQ TP TQ tyB z s [])) in *. exists q,(fun l => tiers3 (L (l+1)%Z)),d. split; auto. split.
 { destruct RE as [ta [T1 [T2 T3]]]. exists (fun l => ta (l+1)%Z). split. intro l; apply T1. split. intro l; apply T2. intros t k Ht. destruct (T3 t k Ht) as [l [E1 E2]]. exists (l-1)%Z. replace (l-1+1)%Z with l by lia. auto. }
 split. reflexivity. split. intro j. rewrite dd_S. unfold len. now rewrite lenB. exact (lettres_B L L0 LS). Qed.
End ThB.
