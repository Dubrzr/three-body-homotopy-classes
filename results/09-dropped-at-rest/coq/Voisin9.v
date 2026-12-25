(* Resultat IX, suite : deux outils. (1) Deux suites de vols qui coincident longtemps ont des etats tres proches. (2) Une solution de l'equation du mouvement depend continument de son depart. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality Classical. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9 Listes9.
Import ListNotations. Open Scope R_scope.
Section Pr.
Variables (kP kF:nat->nat) (cP cF:nat->v4->v4) (NP NF:nat->v4->v4->R->i5->R) (NB:v4->v4->R->i5->R) (TP TF:nat->R->R) (TB:R->R) (tm:R).
Hypothesis MP : forall i, (i<nP)%nat -> maillon tm (kP i) (cP i) (cP (S i)) (NP i) (TP i).
Hypothesis MF : forall i, (i<nF)%nat -> maillon tm (kF i) (cF i) (cF (S i)) (NF i) (TF i).
Hypothesis ML : maillon tm 3 (cF nF) (rC (cF nF)) NB TB.
Notation Nt := (Nt NP NF NB).
Variables ty ty' : Z->lt6. Hypothesis Hb : forall l, bon6 (ty l).
Variables (z z':Z->v4) (s s':Z->R).
Hypothesis HZ : solch Z (fun l => l+1)%Z (fun l => Nt (ty l)) z s. Hypothesis HZ' : solch Z (fun l => l+1)%Z (fun l => Nt (ty' l)) z' s'.
Lemma pas_proche l de : ty l = ty' l -> 0<=de -> (forall i, Rabs (z l i-z' l i)<=de) -> (forall i, Rabs (z (l+1)%Z i-z' (l+1)%Z i)<=de) -> Rabs (s l-s' l)<=de ->
 forall i, Rabs (own (z l) (z (l+1)%Z) (s l) i-own (z' l) (z' (l+1)%Z) (s' l) i)<=63/64*de.
Proof. intros E d0 D1 D2 D3 i. destruct HZ as [a b d]. destruct HZ' as [a' b' d']. rewrite <- d,<- d',<- E. destruct (maillon_t kP kF cP cF NP NF NB TP TF TB tm MP MF ML (ty l) (Hb l)) as [[L _] _]. apply L; auto. Qed.
Lemma proche n : (forall l, (Z.abs l<=Z.of_nat n)%Z -> ty l = ty' l) -> forall j, (j<=n)%nat -> forall l, (Z.abs l<=Z.of_nat (n-j))%Z -> (forall i, Rabs (z l i-z' l i)<=2*(63/64)^j) /\ Rabs (s l-s' l)<=2*(63/64)^j.
Proof. intros E. induction j as [|j IH]; intros Hj l Hl.
 - destruct HZ as [a b d]. destruct HZ' as [a' b' d']. simpl pow. split. intro i. pose proof (a l i) as q. pose proof (a' l i) as q'. apply Rabs_le_between in q,q'. apply Rabs_le. lra. pose proof (b l) as q. pose proof (b' l) as q'. apply Rabs_le_between in q,q'. apply Rabs_le. lra.
 - assert (p0: 0<=2*(63/64)^j) by (pose proof (pow_lt (63/64) j ltac:(lra)); lra). destruct (IH ltac:(lia) l ltac:(lia)) as [a1 b1]. destruct (IH ltac:(lia) (l+1)%Z ltac:(lia)) as [a2 _]. destruct (IH ltac:(lia) (l-1)%Z ltac:(lia)) as [a3 b3].
   pose proof (pas_proche l _ (E l ltac:(lia)) p0 a1 a2 b1) as q. pose proof (pas_proche (l-1)%Z _ (E (l-1)%Z ltac:(lia)) p0 a3 ltac:(replace (l-1+1)%Z with l by lia; exact a1) b3) as q'. replace (l-1+1)%Z with l in q' by lia.
   replace (2*(63/64)^S j) with (63/64*(2*(63/64)^j)) by (simpl; ring). split; [|exact (q F5)]. intros [| | |]. exact (q F1). exact (q F2). exact (q' F3). exact (q' F4). Qed.
End Pr.
(* ---- dependance continue du depart ---- *)
Definition EE (f g:R->etat) (t:R) := s15 (fun p c => (f t p c-g t p c)^2).
Lemma gron f g A B a b M : sol 1 f A B -> sol 1 g A B -> A<a -> b<B -> a<=b -> 1<=M -> (forall t p c, a<=t<=b -> Rabs (f t p c)<=M) -> (forall t p c, a<=t<=b -> Rabs (g t p c)<=M) -> EE f g b<=EE f g a*exp (3000*M^4*(b-a)).
Proof. intros Hf Hg Aa Bb ab M1 B1 B2.
 set (di := fun t => (fun p c => f t p c-g t p c):etat). set (dd := fun t => (fun p c => 2*di t p c*(champ 1 (f t) p c-champ 1 (g t) p c)):etat). set (En := EE f g). set (K := 3000*M^4). assert (K0: 0<=K) by (unfold K; apply Rmult_le_pos; [lra|apply pow_le; lra]).
 assert (DE: forall t, a<=t<=b -> is_derive En t (s15 (dd t))). { intros t Ht. apply (ds15 (fun t p c => di t p c^2)). intros p c. assert (Q: is_derive (fun t => di t p c) t (champ 1 (f t) p c-champ 1 (g t) p c)). { apply (is_derive_minus (fun t => f t p c) (fun t => g t p c)). apply Hf; lra. apply Hg; lra. }
   evar_last. apply (is_derive_pow (fun t => di t p c) 2 t _ Q). unfold dd. simpl. ring. }
 assert (BD: forall t, a<=t<=b -> Rabs (s15 (dd t))<=K*En t).
 { intros t Ht. set (N := s15 (fun p c => Rabs (di t p c))). assert (N0: 0<=N) by (unfold N,s15; repeat apply Rplus_le_le_0_compat; apply Rabs_pos). assert (NN: forall p c, Rabs (di t p c)<=N) by (intros p c; apply (s15_un (fun p c => Rabs (di t p c))); intros; apply Rabs_pos).
   assert (L: forall p c, Rabs (champ 1 (f t) p c-champ 1 (g t) p c)<=100*M^4*N). { apply champ_lip; auto. }
   assert (T: forall a:etat, Rabs (s15 a)<=s15 (fun p c => Rabs (a p c))). { intro u. apply Rabs_le. split. replace (-s15 (fun p c => Rabs (u p c))) with (s15 (fun p c => -Rabs (u p c))) by (unfold s15; ring). apply s15_le. intros p c. pose proof (Rle_abs (-u p c)). rewrite Rabs_Ropp in H. lra. apply s15_le. intros; apply Rle_abs. }
   eapply Rle_trans; [apply T|]. eapply Rle_trans; [apply (s15_le _ (fun p c => Rabs (di t p c)*(200*M^4*N)))|].
   { intros p c. unfold dd. rewrite !Rabs_mult,(Rabs_right 2) by lra. replace (Rabs (di t p c)*(200*M^4*N)) with (2*Rabs (di t p c)*(100*M^4*N)) by ring. apply Rmult_le_compat_l; auto. apply Rmult_le_pos. lra. apply Rabs_pos. }
   replace (s15 (fun p c => Rabs (di t p c)*(200*M^4*N))) with (200*M^4*N^2) by (unfold N,s15; ring). pose proof (cs15 (fun p c => Rabs (di t p c))) as C. fold N in C. assert (EQ: s15 (fun p c => (fun p c => Rabs (di t p c)) p c^2) = En t) by (unfold En,EE,s15; cbv beta; rewrite !pow2_abs; reflexivity). change (N^2<=15*s15 (fun p c => Rabs (di t p c)^2)) in C. change (s15 (fun p c => Rabs (di t p c)^2) = En t) in EQ. rewrite EQ in C.
   unfold K. replace (3000*M^4*En t) with (200*M^4*(15*En t)) by ring. apply Rmult_le_compat_l; auto. apply Rmult_le_pos; [lra|apply pow_le; lra]. }
 assert (EX: forall k t, is_derive (fun t => exp (k*(t-a))) t (k*exp (k*(t-a)))) by (intros; auto_derive; auto; unfold Rminus; ring).
 assert (PM: forall k t, a<=t<=b -> is_derive (fun t => En t*exp (k*(t-a))) t ((s15 (dd t)+k*En t)*exp (k*(t-a)))). { intros k t Ht. evar_last. apply (is_derive_mult En (fun t => exp (k*(t-a))) t _ _ (DE t Ht) (EX k t)). intros; apply Rmult_comm. unfold plus,mult; simpl. ring. }
 pose proof (mono_neg (fun t => En t*exp (-K*(t-a))) (fun t => (s15 (dd t)+-K*En t)*exp (-K*(t-a))) a b ab (fun t Ht => PM (-K) t Ht)) as Q. cbv beta in Q. assert (P: En b*exp (-K*(b-a))<=En a*exp (-K*(a-a))). { apply Q. intros t Ht. pose proof (BD t Ht) as b0. apply Rabs_le_between in b0. pose proof (exp_pos (-K*(t-a))). nra. }
 replace (-K*(a-a)) with 0 in P by ring. rewrite exp_0,Rmult_1_r in P. assert (W: exp (-K*(b-a))*exp (K*(b-a)) = 1) by (rewrite <- exp_plus; replace (-K*(b-a)+K*(b-a)) with 0 by ring; apply exp_0). pose proof (exp_pos (K*(b-a))) as w. apply (Rmult_le_compat_r (exp (K*(b-a)))) in P; [|lra]. rewrite Rmult_assoc,W,Rmult_1_r in P. exact P. Qed.
(* recurrence continue *)
Lemma rec_cont (h:R->R) T c : 0<=T -> (forall t, 0<=t<=T -> continuous h t) -> c<1 -> h 0<=c -> (forall t, 0<=t<=T -> (forall s, 0<=s<=t -> h s<=1) -> h t<=c) -> forall t, 0<=t<=T -> h t<=c.
Proof. intros T0 C c1 h0 H. set (E := fun t => 0<=t<=T /\ forall s, 0<=s<=t -> h s<=1).
 assert (E0: E 0) by (split; [lra|]; intros s Hs; replace s with 0 by lra; lra). destruct (completeness E) as [m [U L]]. exists T. intros x [Hx _]. lra. now exists 0.
 assert (m0: 0<=m) by now apply U. assert (mT: m<=T) by (apply L; intros x [Hx _]; lra).
 assert (B: forall s, 0<=s<m -> h s<=1). { intros s Hs. apply NNPP. intro N. assert (m<=s); [|lra]. apply L. intros x [Hx Ex]. apply Rnot_lt_le. intro q. apply N. apply Ex. lra. }
 assert (near: forall eps, 0<eps -> exists d, 0<d /\ forall x, Rabs (x-m)<d -> Rabs (h x-h m)<eps). { intros eps He. pose proof (C m ltac:(lra)) as Cm. unfold continuous in Cm. pose proof (proj1 (@filterlim_locally R R_UniformSpace (locally m) _ h (h m)) Cm (mkposreal eps He)) as Cm'. destruct Cm' as [d Hd]. exists d. split. apply cond_pos. intros x Hx. apply (Hd x). exact Hx. }
 assert (hm: h m<=c). { apply Rnot_lt_le. intro q. destruct (Req_dec m 0) as [e|e]. rewrite e in q. lra. destruct (near (h m-c) ltac:(lra)) as [d [d0 Hd]]. set (x := Rmax 0 (m-d/2)). assert (Hx: 0<=x<m /\ Rabs (x-m)<d). { unfold x,Rmax. destruct (Rle_dec 0 (m-d/2)); split; try lra; apply Rabs_lt_between; lra. } destruct Hx as [x1 x2]. pose proof (H x ltac:(lra) ltac:(intros; apply B; lra)) as hx. specialize (Hd x x2). apply Rabs_lt_between in Hd. lra. }
 assert (Em: forall s, 0<=s<=m -> h s<=1). { intros s Hs. destruct (Req_dec s m) as [->|n]. lra. apply B. lra. }
 assert (M: m = T). { apply NNPP. intro n. destruct (near (1-h m) ltac:(lra)) as [d [d0 Hd]]. set (x := Rmin (m+d/2) T). assert (Hx: m<x /\ x<=T /\ x<=m+d/2) by (unfold x,Rmin; destruct (Rle_dec (m+d/2) T); lra). assert (E x). { split. lra. intros s Hs. destruct (Rle_dec s m) as [q|q]. apply Em. lra. specialize (Hd s ltac:(apply Rabs_lt_between; lra)). apply Rabs_lt_between in Hd. lra. } specialize (U x H0). lra. }
 intros t Ht. apply H; auto. intros s Hs. apply Em. lra. Qed.
Lemma dep_cont f T : 0<=T -> (forall A B, sol 1 f A B) -> forall eps, 0<eps -> exists eta, 0<eta /\ forall g, (forall A B, sol 1 g A B) -> (forall p c, Rabs (f 0 p c-g 0 p c)<=eta) -> forall t, 0<=t<=T -> forall p c, Rabs (f t p c-g t p c)<=eps.
Proof. intros T0 Sf eps He. destruct (cont_sol f (-1) (T+1) 0 T (Sf _ _) ltac:(lra) ltac:(lra) T0) as [M0 [m0 B0]]. set (M := 1+M0+1). set (K := 3000*M^4). set (e1 := Rmin eps (1/2)). assert (e0: 0<e1 /\ e1<=eps /\ e1<=1/2) by (unfold e1; split; [apply Rmin_glb_lt; lra|split; [apply Rmin_l|apply Rmin_r]]).
 assert (K0: 0<=K) by (unfold K; apply Rmult_le_pos; [lra|apply pow_le; unfold M; lra]). set (w := exp (K*T)). assert (w0: 0<w) by apply exp_pos. assert (w1: 1<=w). { unfold w. rewrite <- exp_0. destruct (Req_dec (K*T) 0) as [->|n]. lra. apply Rlt_le,exp_increasing. pose proof (Rmult_le_pos _ _ K0 T0). lra. }
 exists (e1/(4*w)). split. apply Rdiv_lt_0_compat; lra. intros g Sg D.
 assert (I: 0<=e1/(4*w)) by (apply Rlt_le,Rdiv_lt_0_compat; lra).
 assert (E0: EE f g 0<=e1^2/w). { unfold EE. eapply Rle_trans. apply (s15_le _ (fun p c => (e1/(4*w))^2)). intros p c. rewrite <- (pow2_abs (f 0 p c-g 0 p c)). apply pow_incr. split. apply Rabs_pos. apply D. unfold s15. replace (_+_+_) with (15*(e1/(4*w))^2) by ring. replace (15*(e1/(4*w))^2) with (15/16*(e1^2/w)*/w) by (field; lra). assert (0<=e1^2/w) by (apply Rmult_le_pos; [apply pow2_ge_0|apply Rlt_le,Rinv_0_lt_compat; lra]). assert (/w<=1) by (rewrite <- Rinv_1; apply Rinv_le_contravar; lra). assert (0</w) by (apply Rinv_0_lt_compat; lra). nra. }
 assert (Ew: e1^2/w<=e1^2). { unfold Rdiv. rewrite <- (Rmult_1_r (e1^2)) at 2. apply Rmult_le_compat_l. apply pow2_ge_0. rewrite <- Rinv_1. apply Rinv_le_contravar; lra. }
 assert (Un: forall t p c, (f t p c-g t p c)^2<=EE f g t) by (intros t p c; apply (s15_un (fun p c => (f t p c-g t p c)^2)); intros; apply pow2_ge_0).
 assert (Ct: forall t, 0<=t<=T -> continuous (EE f g) t). { intros t Ht. apply (ex_derive_continuous (EE f g)). eexists. apply (ds15 (fun t p c => (f t p c-g t p c)^2)). intros p c. apply (is_derive_pow (fun t => f t p c-g t p c) 2). apply (is_derive_minus (fun t => f t p c) (fun t => g t p c)). apply (Sf (t-1) (t+1)); lra. apply (Sg (t-1) (t+1)); lra. }
 assert (G: forall t, 0<=t<=T -> EE f g t<=e1^2). { apply rec_cont; auto. nra. lra. intros t Ht HS.
   assert (Bg: forall s p c, 0<=s<=t -> Rabs (g s p c)<=M). { intros s p c Hs. pose proof (B0 s p c ltac:(lra)) as q. pose proof (Un s p c) as u. pose proof (HS s Hs) as u'. assert (v: Rabs (f s p c-g s p c)<=1). { rewrite <- (Rabs_right 1) by lra. apply Rsqr_le_abs_0. unfold Rsqr. lra. } apply Rabs_le_between in q,v. apply Rabs_le. unfold M. lra. }
   eapply Rle_trans. apply (gron f g (-1) (T+1) 0 t M); auto; try lra. unfold M; lra. intros s p c Hs. pose proof (B0 s p c ltac:(lra)). unfold M; lra.
   assert (X: exp (3000*M^4*(t-0))<=w). { unfold w. fold K. destruct (Req_dec (K*(t-0)) (K*T)) as [->|n]. lra. apply Rlt_le,exp_increasing. assert (K*(t-0)<=K*T) by (apply Rmult_le_compat_l; lra). lra. }
   eapply Rle_trans. apply Rmult_le_compat; [|apply Rlt_le,exp_pos|exact E0|exact X]. eapply Rle_trans; [apply pow2_ge_0|apply (Un 0 A3 CX)]. apply Req_le. field. lra. }
 intros t Ht p c. eapply Rle_trans; [|apply e0]. rewrite <- (Rabs_right e1) by lra. apply Rsqr_le_abs_0. unfold Rsqr. pose proof (Un t p c). pose proof (G t Ht). lra. Qed.
