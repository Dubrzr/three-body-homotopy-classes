(* Resultat IX, suite : le meme atlas que dans Atlas9b.v, en gardant en plus que la duree du vol qui passe par l'arret est une fonction affine de son parametre. *)
From Coq Require Import Reals ZArith Lra Lia List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Sym Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9 Vers9 Don9 Atlas9 Appli9 Vers9b Atlas9b VFB.
Import ListNotations. Open Scope R_scope.
Section V.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Variables iM iD : nat.
Variables (N0:nat) (n10 m90 d60:BigZ.t). Hypotheses (Hn0:zz n10 = (3*Z.of_nat (S N0))%Z)(H90:zz m90 = (9^Z.of_nat (S N0))%Z)(H60:zz d60 = (6*Z.of_nat (S N0))%Z).
Variables (N:nat) (n1 m9 d6:BigZ.t). Hypotheses (Hn:zz n1 = (3*Z.of_nat (S N))%Z)(H9:zz m9 = (9^Z.of_nat (S N))%Z)(H6:zz d6 = (6*Z.of_nat (S N))%Z).
Theorem vers_maillon_c tm A A' V kc L kb : lien_ok P Sc czS iM iD N0 n10 m90 d60 N n1 m9 d6 A A' V kc L kb = true -> lt2 (v_k V) -> tm<=hr (fst (v_h0 V)) (snd (v_h0 V)) ->
 exists x:(v4->v4->R->i5->R)*(R->R), maillon tm (v_k V) (carte P A) (carte P A') (fst x) (snd x) /\ retourne tm (v_k V) (carte P A) (carte P A') (fst x) (snd x) /\ exists a b, forall t, snd x t = a+b*t.
Proof. intros H Hk Ht. destruct (lien_aff P Sc HS HP czS czS_ok iM iD N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 A A' V kc L kb H) as [h0 [Nw [TT [C [F [G [a [b AF]]]]]]]].
 exists (Nw,TT). split; [|split].
 - split; [exact C|]. intros z z' t Hz Hz' Hs E. apply passe_vol; auto. eapply passe_moins; [exact Ht|]. now apply F.
 - intros z z' t Hz Hz' Hs [_ [_ [S2 [_ [T2 [f [d [c [s [d0 [S [E0 [cs [ET _]]]]]]]]]]]]]]. cbn [fst snd] in *. apply (G z z' t f d); auto. intro i. rewrite ET. apply arr_vol; auto; apply S2.
 - now exists a,b. Qed.
End V.
Definition versBc := vers_maillon_c PB_ ScB_ D1B D2B iM_ iD_ ND_ nD10_ mD90_ dD60_ ED1 ED2 ED3 NG_ nG1_ mG9_ dG6_ EG1 EG2 EG3 tm9.
Definition mailc (k:nat) (A B:pos) := exists x:(v4->v4->R->i5->R)*(R->R), maillon tm9 k (carte P_ A) (carte P_ B) (fst x) (snd x) /\ retourne tm9 k (carte P_ A) (carte P_ B) (fst x) (snd x) /\ exists a b, forall t, snd x t = a+b*t.
Lemma cFB : mailc 3 pF132 pFb. Proof. unfold mailc. rewrite <- (monte_ok pF132),<- (monte_ok pFb). fini versBc okFB vFB. Qed.
Theorem atlas9c : exists (NP NF:nat->v4->v4->R->i5->R) (NB:v4->v4->R->i5->R) (TP TF:nat->R->R) (TB:R->R) (TM a b:R),
 (forall i, (i<nP)%nat -> maillon tm9 (kP9 i) (cP9 i) (cP9 (S i)) (NP i) (TP i)) /\ (forall i, (i<nF)%nat -> maillon tm9 (kF9 i) (cF9 i) (cF9 (S i)) (NF i) (TF i)) /\
 maillon tm9 3 (cF9 nF) (rC (cF9 nF)) NB TB /\ retourne tm9 3 (cF9 nF) (rC (cF9 nF)) NB TB /\
 (forall i t, (i<nP)%nat -> Rabs t<=1 -> TP i t<=TM) /\ (forall i t, (i<nF)%nat -> Rabs t<=1 -> TF i t<=TM) /\ (forall t, Rabs t<=1 -> TB t<=TM) /\ forall t, TB t = a+b*t.
Proof. pose (x0 := ((fun _ _ _ _ => 0),(fun _ => 0)) : (v4->v4->R->i5->R)*(R->R)).
 destruct (choix_fini _ x0 (fun i x => maillon tm9 (kP9 i) (cP9 i) (cP9 (S i)) (fst x) (snd x) /\ exists B, forall t, Rabs t<=1 -> snd x t<=B) nP) as [f F]. { intros i Hi. destruct (bP i Hi) as [x [Hx [_ Hb]]]. exists x. split; [exact Hx|exact Hb]. }
 destruct (choix_fini _ x0 (fun i x => maillon tm9 (kF9 i) (cF9 i) (cF9 (S i)) (fst x) (snd x) /\ exists B, forall t, Rabs t<=1 -> snd x t<=B) nF) as [g G]. { intros i Hi. destruct (bFi i Hi) as [x [Hx [_ Hb]]]. exists x. split; [exact Hx|exact Hb]. }
 destruct cFB as [y [Y1 [Y2 [a [b Y3]]]]]. rewrite SF in Y1,Y2.
 destruct (max_fini (fun i => snd (f i)) nP) as [B1 H1]. { intros i Hi. exact (proj2 (F i Hi)). } destruct (max_fini (fun i => snd (g i)) nF) as [B2 H2]. { intros i Hi. exact (proj2 (G i Hi)). }
 exists (fun i => fst (f i)),(fun i => fst (g i)),(fst y),(fun i => snd (f i)),(fun i => snd (g i)),(snd y),(Rmax B1 (Rmax B2 (a+Rabs b))),a,b.
 split; [intros i Hi; exact (proj1 (F i Hi))|split; [intros i Hi; exact (proj1 (G i Hi))|split; [exact Y1|split; [exact Y2|split; [|split; [|split; [|exact Y3]]]]]]].
 - intros i t Hi Ht. eapply Rle_trans; [now apply H1|apply Rmax_l]. - intros i t Hi Ht. eapply Rle_trans; [now apply H2|]. eapply Rle_trans; [apply Rmax_l|apply Rmax_r].
 - intros t Ht. eapply Rle_trans; [|eapply Rle_trans; [apply Rmax_r|apply Rmax_r]]. rewrite Y3. assert (b*t<=Rabs b). { eapply Rle_trans. apply Rle_abs. rewrite Rabs_mult. pose proof (Rabs_pos b). pose proof (Rabs_pos t). nra. } lra. Qed.
