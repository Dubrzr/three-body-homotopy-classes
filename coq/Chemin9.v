(* Resultat IX : toute suite bi-infinie compatible de maillons est realisee par une solution definie pour tout temps. Comme Chemin6, avec une chaine F qui finit juste avant un arret, et un vol LB qui passe par l'arret. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Bouts Sym Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6.
Import ListNotations. Open Scope R_scope.
(* types de maillons : les 8 vols P (B vers A), les vols F (de B au dernier alignement avant l'arret), leurs renverses, et le vol LB, de cet alignement au suivant, par l'arret *)
Inductive lt6 := LP (i:nat) | LF (i:nat) | LPr (i:nat) | LFr (i:nat) | LB.
Definition nP := 8%nat. Definition nF := 132%nat.
Definition bon6 (a:lt6) := match a with LP i|LPr i => (i<nP)%nat | LF i|LFr i => (i<nF)%nat | LB => True end.
Definition comp6 (a b:lt6) : Prop := match a with
 | LP i => if Nat.eqb (S i) nP then b = LPr i else b = LP (S i)
 | LF i => if Nat.eqb (S i) nF then b = LB else b = LF (S i)
 | LB => b = LFr (nF-1)
 | LPr O | LFr O => b = LP 0 \/ b = LF 0
 | LPr (S i) => b = LPr i | LFr (S i) => b = LFr i end.
Definition rv6 (a:lt6) := match a with LP i => LPr i | LF i => LFr i | LPr i => LP i | LFr i => LF i | LB => LB end.
Section Ch.
Variables (kP kF:nat->nat) (cP cF:nat->v4->v4) (NP NF:nat->v4->v4->R->i5->R) (NB:v4->v4->R->i5->R) (TP TF:nat->R->R) (TB:R->R) (tm:R).
Hypothesis t0m : 0<tm.
Hypothesis MP : forall i, (i<nP)%nat -> maillon tm (kP i) (cP i) (cP (S i)) (NP i) (TP i).
Hypothesis MF : forall i, (i<nF)%nat -> maillon tm (kF i) (cF i) (cF (S i)) (NF i) (TF i).
Hypothesis ML : maillon tm 3 (cF nF) (rC (cF nF)) NB TB.
Hypotheses (B0:cF O = cP O)(SB:rC (cP O) = cP O)(SA:rC (cP nP) = cP nP).
Definition kt (a:lt6) : nat := match a with LP i => kP i | LF i => kF i | LPr i => rk (kP i) | LFr i => rk (kF i) | LB => 3%nat end.
Definition gau (a:lt6) : v4->v4 := match a with LP i => cP i | LF i => cF i | LPr i => rC (cP (S i)) | LFr i => rC (cF (S i)) | LB => cF nF end.
Definition dro (a:lt6) : v4->v4 := match a with LP i => cP (S i) | LF i => cF (S i) | LPr i => rC (cP i) | LFr i => rC (cF i) | LB => rC (cF nF) end.
Definition Nt (a:lt6) := match a with LP i => NP i | LF i => NF i | LPr i => rN (NP i) | LFr i => rN (NF i) | LB => NB end.
Definition Tt (a:lt6) := match a with LP i|LPr i => TP i | LF i|LFr i => TF i | LB => TB end.
Lemma maillon_t a : bon6 a -> maillon tm (kt a) (gau a) (dro a) (Nt a) (Tt a).
Proof. destruct a; simpl; intro H; auto; now apply maillon_rev; auto. Qed.
Lemma comp_ch a b : bon6 a -> comp6 a b -> dro a = gau b.
Proof. destruct a as [i|i|i|i|]; cbn [bon6 comp6 dro].
 - intros H K. destruct (Nat.eqb (S i) nP) eqn:E; subst b; cbn [gau]; auto. apply Nat.eqb_eq in E. now rewrite E,SA.
 - intros H K. destruct (Nat.eqb (S i) nF) eqn:E; subst b; cbn [gau]; auto. apply Nat.eqb_eq in E. now rewrite E.
 - intros H K. destruct i as [|i]. destruct K as [-> | ->]; cbn [gau]; congruence. subst b. reflexivity.
 - intros H K. destruct i as [|i]. destruct K as [-> | ->]; cbn [gau]; congruence. subst b. reflexivity.
 - intros _ ->. cbn [gau]. reflexivity. Qed.
Section S.
Variable ty : Z->lt6. Hypotheses (Hb:forall l, bon6 (ty l))(Hc:forall l, comp6 (ty l) (ty (l+1)%Z)).
Notation nx := (fun l => l+1)%Z. Notation pv := (fun l => l-1)%Z.
Lemma npz l : (l-1+1 = l)%Z. Proof. lia. Qed. Lemma pnz l : (l+1-1 = l)%Z. Proof. lia. Qed.
Lemma maillon_l l : maillon tm (kt (ty l)) (gau (ty l)) (gau (ty (l+1)%Z)) (Nt (ty l)) (Tt (ty l)).
Proof. rewrite <- (comp_ch _ _ (Hb l) (Hc l)). apply maillon_t,Hb. Qed.
Notation Sol6 := (solch Z nx (fun l => Nt (ty l))).
Theorem chaine_ex : exists z s, Sol6 z s. Proof. exact (chaine Z nx pv pnz tm (fun l => kt (ty l)) (fun l => gau (ty l)) (fun l => Nt (ty l)) (fun l => Tt (ty l)) maillon_l). Qed.
Section Z.
Variables (z:Z->v4) (s:Z->R). Hypothesis HZ : Sol6 z s.
Definition Wz (l:Z) : v4 := gau (ty l) (z l).
Lemma vol_l l : vol tm (kt (ty l)) (Wz l) (Wz (l+1)%Z) (Tt (ty l) (s l)).
Proof. exact (solch_vol Z nx tm (fun l => kt (ty l)) (fun l => gau (ty l)) (fun l => Nt (ty l)) (fun l => Tt (ty l)) maillon_l z s l HZ). Qed.
(* les deux demi-suites *)
Definition wf (l:nat) := Wz (Z.of_nat l). Definition kf (l:nat) := kt (ty (Z.of_nat l)). Definition Tf (l:nat) := Tt (ty (Z.of_nat l)) (s (Z.of_nat l)).
Definition wba (l:nat) := RR (Wz (-Z.of_nat l)%Z). Definition kba (l:nat) := rk (kt (ty (-Z.of_nat (S l))%Z)). Definition Tba (l:nat) := Tt (ty (-Z.of_nat (S l))%Z) (s (-Z.of_nat (S l))%Z).
Lemma vf l : vol tm (kf l) (wf l) (wf (S l)) (Tf l). Proof. unfold kf,wf,Tf. replace (Z.of_nat (S l)) with (Z.of_nat l+1)%Z by lia. apply vol_l. Qed.
Lemma vb l : vol tm (kba l) (wba l) (wba (S l)) (Tba l). Proof. unfold kba,wba,Tba. replace (-Z.of_nat l)%Z with (-Z.of_nat (S l)+1)%Z by lia. apply vol_rev,vol_l. Qed.
Definition Qz := Q6 wf Tf Tba.
Definition tz (l:Z) : R := if Z.leb 0 l then tt6 Tf (Z.to_nat l) else -tt6 Tba (Z.to_nat (-l)).
Lemma tz_pos l : tz (Z.of_nat l) = tt6 Tf l. Proof. unfold tz. replace (Z.leb 0 (Z.of_nat l)) with true by (symmetry; apply Z.leb_le; lia). now rewrite Nat2Z.id. Qed.
Lemma tz_neg l : tz (-Z.of_nat l)%Z = -tt6 Tba l. Proof. unfold tz. destruct (Z.leb 0 (-Z.of_nat l)) eqn:E. apply Z.leb_le in E. assert (l = 0)%nat by lia. subst l. simpl. lra. rewrite Z.opp_involutive,Nat2Z.id. reflexivity. Qed.
Lemma tz_S l : tz (l+1)%Z = tz l+Tt (ty l) (s l).
Proof. destruct (Z_le_dec 0 l) as [H|H]. - replace l with (Z.of_nat (Z.to_nat l)) by lia. set (n := Z.to_nat l). replace (Z.of_nat n+1)%Z with (Z.of_nat (S n)) by lia. rewrite !tz_pos. reflexivity.
 - replace l with (-Z.of_nat (S (Z.to_nat (-l-1))))%Z by lia. set (n := Z.to_nat (-l-1)). replace (-Z.of_nat (S n)+1)%Z with (-Z.of_nat n)%Z by lia. rewrite !tz_neg. change (tt6 Tba (S n)) with (tt6 Tba n+Tba n). change (Tba n) with (Tt (ty (-Z.of_nat (S n))%Z) (s (-Z.of_nat (S n))%Z)). lra. Qed.
Lemma tz_inc l : tz l+tm<=tz (l+1)%Z. Proof. rewrite tz_S. pose proof (vol_l l) as [_ [_ [_ [H _]]]]. lra. Qed.
Theorem Qz_ok : (forall A B, sol 1 Qz A B) /\ Qz 0 = S6 (Wz 0) /\ (forall l t, tz l<t<tz (l+1)%Z -> aire (Qz t)<>0) /\
 (forall l, exists c a, c^2+a^2 = 1 /\ Qz (tt6 Tf l) = rot c a (Pm kf l (S6 (wf l)))) /\ (forall l, exists c a, c^2+a^2 = 1 /\ ren (Qz (-tt6 Tba l)) = rot c a (Pm kba l (S6 (wba l)))).
Proof. destruct (globale wf wba kf kba Tf Tba tm t0m vf vb eq_refl) as [G1 [G2 [G3 [G4 [G5 G6]]]]]. split; auto. split; auto. split; [|split; auto].
 intros l t Ht. destruct (Z_le_dec 0 l) as [H|H]. - replace l with (Z.of_nat (Z.to_nat l)) in Ht by lia. set (n := Z.to_nat l) in *. replace (Z.of_nat n+1)%Z with (Z.of_nat (S n)) in Ht by lia. rewrite !tz_pos in Ht. now apply (G4 n).
 - replace l with (-Z.of_nat (S (Z.to_nat (-l-1))))%Z in Ht by lia. set (n := Z.to_nat (-l-1)) in *. replace (-Z.of_nat (S n)+1)%Z with (-Z.of_nat n)%Z in Ht by lia. rewrite !tz_neg in Ht. replace t with (- -t) by ring. apply (G6 n). lra. Qed.
End Z.
End S.
End Ch.
