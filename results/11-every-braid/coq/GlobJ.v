(* La solution definie pour tout temps, avec rotation d'ensemble. Transcrit de Glob6. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Bouts Sym Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Miroir10 EtatJ VolsJ.
Import ListNotations. Open Scope R_scope.
Section G.
Variables (w wb:nat->v4) (ks kb:nat->nat) (TT Tb:nat->R) (tm j:R). Hypothesis t0m : 0<tm.
Hypothesis HV : forall l, volj tm j (ks l) (w l) (w (S l)) (TT l). Hypothesis HB : forall l, volj tm (-j) (kb l) (wb l) (wb (S l)) (Tb l). Hypothesis H0 : wb O = RR (w O).
Notation tf := (tt6 TT). Notation tb := (tt6 Tb).
Definition Bonnej N (F:R->etat) := exists d, 0<d /\ sol 1 F (-(tb N+d)) (tf N+d) /\ F 0 = SJ (w O) j.
Lemma tfp N : 0<=tf N. Proof. pose proof (tt_bigj w ks TT tm j HV N). pose proof (pos_INR N). nra. Qed.
Lemma tbp N : 0<=tb N. Proof. pose proof (tt_bigj wb kb Tb tm (-j) HB N). pose proof (pos_INR N). nra. Qed.
Lemma deux_cotes N : exists F, Bonnej N F /\
 (forall l, (l<=N)%nat -> exists c s, c^2+s^2 = 1 /\ F (tf l) = rot c s (Pm ks l (SJ (w l) j))) /\ (forall l t, (l<N)%nat -> tf l<t<tf (S l) -> aire (F t)<>0) /\
 (forall l, (l<=N)%nat -> exists c s, c^2+s^2 = 1 /\ ren (F (-tb l)) = rot c s (Pm kb l (SJ (wb l) (-j)))) /\ (forall l t, (l<N)%nat -> tb l<t<tb (S l) -> aire (F (-t))<>0).
Proof. destruct (recollej w ks TT tm j t0m HV N) as [f [d [d0 [Sf [F0 [FL NZ]]]]]]. destruct (recollej wb kb Tb tm (-j) t0m HB N) as [g [e [e0 [Sg [G0 [GL NG]]]]]]. pose proof (tfp N) as p1. pose proof (tbp N) as p2.
 assert (Sw: sainj (w O) j) by apply (HV O). set (r := Rmin d e). assert (R0: 0<r /\ r<=d /\ r<=e) by (unfold r; split; [now apply Rmin_pos|split; [apply Rmin_l|apply Rmin_r]]).
 set (h := fun t => ren (g (-t))). assert (h0: h 0 = SJ (w O) j). { unfold h. rewrite Ropp_0,G0,H0,<- ren_SJ. apply ren_ren. }
 pose proof (sol_ren g _ _ Sg) as Sh. fold h in Sh. rewrite Ropp_involutive in Sh.
 set (F := fun t => if Rle_dec t 0 then h t else f t). assert (E1: forall t, 0<=t -> F t = f t). { intros t Ht. unfold F. destruct (Rle_dec t 0); auto. replace t with 0 by lra. now rewrite h0,F0. } assert (E2: forall t, t<=0 -> F t = h t). { intros t Ht. unfold F. destruct (Rle_dec t 0); auto. lra. }
 exists F. split; [|split; [|split; [|split]]].
 - exists r. split. lra. split. { apply (colle_sol 1 h f 0 (-(tb N+r)) (tf N+r) r); try lra. eapply sol_inc; [| |exact Sh]; lra. eapply sol_inc; [| |exact Sf]; lra. now rewrite h0,F0. } rewrite E1 by lra. exact F0.
 - intros l Hl. rewrite E1 by apply tfp. now apply FL. - intros l t Hl Ht. pose proof (tfp l). rewrite E1 by lra. now apply (NZ l).
 - intros l Hl. pose proof (tbp l). rewrite E2 by lra. unfold h. rewrite ren_ren,Ropp_involutive. now apply GL.
 - intros l t Hl Ht. pose proof (tbp l). rewrite E2 by lra. unfold h. rewrite Ropp_involutive. pose proof (tt_monj wb kb Tb tm (-j) t0m HB (S l) N ltac:(lia)). destruct (Sg t ltac:(lra)) as [B _]. rewrite aire_ren by auto. pose proof (NG l t Hl Ht). lra. Qed.
Lemma bonnej_unique N M F G : Bonnej N F -> Bonnej M G -> forall t, -tb N<=t<=tf N -> -tb M<=t<=tf M -> F t = G t.
Proof. intros [d [d0 [SF F0]]] [e [e0 [SG G0]]] t Ht Ht'. pose proof (tfp N). pose proof (tbp N). pose proof (tfp M). pose proof (tbp M). set (A := Rmax (-(tb N+d)) (-(tb M+e))). set (B := Rmin (tf N+d) (tf M+e)).
 assert (HA: A<0 /\ A<t /\ -(tb N+d)<=A /\ -(tb M+e)<=A) by (unfold A; repeat split; try (apply Rmax_lub_lt; lra); [apply Rmax_l|apply Rmax_r]). assert (HBb: 0<B /\ t<B /\ B<=tf N+d /\ B<=tf M+e) by (unfold B; repeat split; try (apply Rmin_glb_lt; lra); [apply Rmin_l|apply Rmin_r]).
 apply (unicite F G A B 0); try lra. eapply sol_inc; [| |exact SF]; lra. eapply sol_inc; [| |exact SG]; lra. now rewrite F0,G0. Qed.
Definition Val t p c (r:R) := exists N F, Bonnej N F /\ -tb N<=t<=tf N /\ F t p c = r.
Definition QJ (t:R) : etat := fun p c => iota (Val t p c).
Lemma QJ_ok N F t : Bonnej N F -> -tb N<=t<=tf N -> QJ t = F t.
Proof. intros HF Ht. apply etat_ext. intros p c. unfold QJ. assert (U: Val t p c (iota (Val t p c))). { apply (iota_correct (V := R_CompleteNormedModule) (Val t p c)). exists (F t p c). split. exists N,F. auto. intros r [M [G [HG [Ht' <-]]]]. now rewrite (bonnej_unique N M F G HF HG t Ht Ht'). }
 destruct U as [M [G [HG [Ht' <-]]]]. now rewrite (bonnej_unique N M F G HF HG t Ht Ht'). Qed.
Lemma loin T : exists N, T<tf N /\ T<tb N.
Proof. destruct (nfloor_ex (Rmax 0 (T/tm)) (Rmax_l _ _)) as [n [_ Hn]]. exists (S n). rewrite <- S_INR in Hn. pose proof (Rmax_r 0 (T/tm)). assert (T<INR (S n)*tm). { apply Rmult_lt_reg_r with (/tm). now apply Rinv_0_lt_compat. rewrite Rmult_assoc,Rinv_r,Rmult_1_r by lra. unfold Rdiv in H. lra. }
 pose proof (tt_bigj w ks TT tm j HV (S n)). pose proof (tt_bigj wb kb Tb tm (-j) HB (S n)). lra. Qed.
Theorem globalej : (forall A B, sol 1 QJ A B) /\ QJ 0 = SJ (w O) j /\ (forall l, exists c s, c^2+s^2 = 1 /\ QJ (tf l) = rot c s (Pm ks l (SJ (w l) j))) /\ (forall l t, tf l<t<tf (S l) -> aire (QJ t)<>0) /\
 (forall l, exists c s, c^2+s^2 = 1 /\ ren (QJ (-tb l)) = rot c s (Pm kb l (SJ (wb l) (-j)))) /\ (forall l t, tb l<t<tb (S l) -> aire (QJ (-t))<>0).
Proof. split; [|split; [|split; [|split; [|split]]]].
 - intros A B t _. destruct (loin (Rabs t)) as [N [n1 n2]]. destruct (deux_cotes N) as [F [HF _]]. assert (Ht: -tb N<t<tf N) by (pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra). destruct HF as [d [d0 [SF F0]]]. assert (HF: Bonnej N F) by (exists d; auto).
   destruct (SF t ltac:(lra)) as [b0 D]. rewrite (QJ_ok N F t HF) by lra. split; auto. intros p c. assert (P: 0<Rmin (t+tb N) (tf N-t)) by (apply Rmin_pos; lra). apply (is_derive_ext_loc (fun t => F t p c)); auto. exists (mkposreal _ P). intros z Hz. apply Rabs_lt_between' in Hz. simpl in Hz. pose proof (Rmin_l (t+tb N) (tf N-t)). pose proof (Rmin_r (t+tb N) (tf N-t)). now rewrite (QJ_ok N F z HF) by lra.
 - destruct (deux_cotes O) as [F [HF _]]. rewrite (QJ_ok O F 0 HF) by (simpl; lra). destruct HF as [d [_ [_ F0]]]. exact F0.
 - intro l. destruct (deux_cotes l) as [F [HF [H1 _]]]. pose proof (tfp l). pose proof (tbp l). rewrite (QJ_ok l F _ HF) by lra. now apply H1.
 - intros l t Ht. destruct (deux_cotes (S l)) as [F [HF [_ [H1 _]]]]. pose proof (tfp l). pose proof (tbp (S l)). rewrite (QJ_ok (S l) F _ HF) by lra. apply (H1 l); auto.
 - intro l. destruct (deux_cotes l) as [F [HF [_ [_ [H1 _]]]]]. pose proof (tfp l). pose proof (tbp l). rewrite (QJ_ok l F _ HF) by lra. now apply H1.
 - intros l t Ht. destruct (deux_cotes (S l)) as [F [HF [_ [_ [_ H1]]]]]. pose proof (tfp (S l)). pose proof (tbp l). rewrite (QJ_ok (S l) F _ HF) by lra. apply (H1 l); auto. Qed.
End G.
