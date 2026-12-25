(* Vols avec rotation d'ensemble : renversement, recollement. Transcrit de Vols6, l'etat S6 w etant remplace par SJ w j. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Bouts Sym Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Miroir10 EtatJ.
Import ListNotations. Open Scope R_scope.
Definition volj (tm j:R) (k:nat) (w w':v4) (T:R) := lt2 k /\ sainj w j /\ sainj w' j /\ tm<=T /\ 0<T /\ exists f d c s, 0<d /\ sol 1 f (-d) (T+d) /\ f 0 = SJ w j /\ c^2+s^2 = 1 /\ f T = rot c s (pm k (SJ w' j)) /\ forall t, 0<t<T -> aire (f t)<>0.
Theorem volj_rev tm j k w w' T : volj tm j k w w' T -> volj tm (-j) (rk k) (RR w') (RR w) T.
Proof. intros [Hk [Sw [Sw' [Tm [T0 [f [d [c [s [d0 [Sf [F0 [cs [FT NZ]]]]]]]]]]]]]]. assert (cs': c^2+(-s)^2 = 1) by (rewrite <- cs; ring). assert (Hk': lt2 (rk k)) by now apply lt2_rk.
 split; auto. split. now apply sainj_RR. split. now apply sainj_RR. split; auto. split; auto. exists (fun t => pm (rk k) (rot c (-s) (ren (f (-(t-T)))))),d,c,(-s). split; auto. split.
 { apply sol_pm. apply (sol_rot 1 c (-s) (fun t => ren (f (-(t-T)))) (-d) (T+d) cs'). pose proof (sol_dec 1 (fun t => ren (f (-t))) _ _ T (sol_ren f _ _ Sf)) as Q. replace (- -d+T) with (T+d) in Q by ring. replace (-(T+d)+T) with (-d) in Q by ring. exact Q. }
 split. { replace (-(0-T)) with T by ring. rewrite FT,ren_rot,rot_inv,ren_pm,pm_pm by auto. apply ren_SJ. }
 split; auto. split. { replace (-(T-T)) with 0 by ring. rewrite F0,pm_rot,ren_SJ. reflexivity. }
 intros t Ht A. destruct (Sf (-(t-T)) ltac:(lra)) as [B _]. assert (B2: bon (ren (f (-(t-T))))) by now apply bon_ren. rewrite aire_pm in A; [|auto|now apply bon_rot]. rewrite aire_rot,aire_ren in A by auto. apply (NZ (-(t-T)) ltac:(lra)). lra. Qed.
Section Suite.
Variables (w:nat->v4) (ks:nat->nat) (TT:nat->R) (tm j:R). Hypothesis t0m : 0<tm. Hypothesis HV : forall l, volj tm j (ks l) (w l) (w (S l)) (TT l).
Notation Pm := (Vols6.Pm ks). Notation tt6 := (Vols6.tt6 TT).
Lemma TT0j l : tm<=TT l. Proof. apply (HV l). Qed.
Lemma tt_incj l : tt6 l+tm<=tt6 (S l). Proof. simpl. pose proof (TT0j l). lra. Qed.
Lemma tt_monj l m : (l<=m)%nat -> tt6 l<=tt6 m. Proof. induction 1. lra. pose proof (tt_incj m). lra. Qed.
Lemma tt_bigj n : INR n*tm<=tt6 n. Proof. induction n. simpl. lra. rewrite S_INR. pose proof (tt_incj n). lra. Qed.
Lemma Pm_rotj n : forall c s y, Pm n (rot c s y) = rot c s (Pm n y). Proof. induction n; intros; simpl; auto. now rewrite pm_rot,IHn. Qed.
Lemma Pm_bonj n : forall y, bon y -> bon (Pm n y). Proof. induction n; intros; simpl; auto. now apply IHn,bon_pm. Qed.
Lemma Pm_solj n : forall f A B, sol 1 f A B -> sol 1 (fun t => Pm n (f t)) A B. Proof. induction n; intros f A B H; simpl; auto. apply (IHn (fun t => pm (ks n) (f t))). now apply sol_pm. Qed.
Lemma Pm_airej n : forall y, bon y -> aire (Pm n y) = 0 -> aire y = 0. Proof. induction n; intros y B H; simpl in *; auto. apply IHn in H; [|now apply bon_pm]. rewrite aire_pm in H; auto. lra. apply (HV n). Qed.
Lemma recollej n : exists f d, 0<d /\ sol 1 f (-d) (tt6 n+d) /\ f 0 = SJ (w O) j /\ (forall l, (l<=n)%nat -> exists c s, c^2+s^2 = 1 /\ f (tt6 l) = rot c s (Pm l (SJ (w l) j))) /\ (forall l t, (l<n)%nat -> tt6 l<t<tt6 (S l) -> aire (f t)<>0).
Proof. induction n as [|n [f [d [d0 [Sf [F0 [FL NZ]]]]]]].
 - destruct (HV 0%nat) as [_ [Sw [_ [_ [T0 [f [d [c [s [d0 [Sf [F0 _]]]]]]]]]]]]. exists f,(Rmin d (TT 0%nat)). assert (0<Rmin d (TT 0%nat)) by now apply Rmin_pos. pose proof (Rmin_l d (TT 0%nat)). pose proof (Rmin_r d (TT 0%nat)). split; auto. split. eapply sol_inc; [| |exact Sf]; simpl; lra. split; auto. split; [|intros; lia].
   intros l Hl. replace l with 0%nat by lia. exists 1,0. split. ring. simpl. now rewrite rot_1.
 - destruct (HV n) as [Hk [Sw [Sw' [_ [T0 [g [e [c1 [s1 [e0 [Sg [G0 [cs1 [GT NG]]]]]]]]]]]]]]. destruct (FL n (Nat.le_refl n)) as [c [s [cs En]]]. set (T := tt6 n) in *.
   set (g' := fun t => rot c s (Pm n (g (t-T)))). assert (Sg': sol 1 g' (T-e) (T+TT n+e)). { apply sol_rot; auto. apply (Pm_solj n (fun t => g (t-T))). pose proof (sol_dec 1 g _ _ T Sg) as Q. eapply sol_inc; [| |exact Q]; lra. }
   set (r := Rmin d e). assert (R0: 0<r /\ r<=d /\ r<=e) by (unfold r; split; [now apply Rmin_pos|split; [apply Rmin_l|apply Rmin_r]]).
   assert (Pn: 0<=T) by (unfold T; pose proof (tt_bigj n); pose proof (pos_INR n); nra).
   exists (fun t => if Rle_dec t T then f t else g' t),r. split. lra. change (tt6 (S n)) with (T+TT n). split; [|split; [|split]].
   + apply (colle_sol 1 f g' T (-r) (T+TT n+r) r); try lra. eapply sol_inc; [| |exact Sf]; lra. eapply sol_inc; [| |exact Sg']; lra. unfold g'. replace (T-T) with 0 by ring. now rewrite G0,En.
   + destruct (Rle_dec 0 T); auto. lra.
   + intros l Hl. destruct (Nat.eq_dec l (S n)) as [->|N]. * change (tt6 (S n)) with (T+TT n). destruct (Rle_dec (T+TT n) T); [lra|]. unfold g'. replace (T+TT n-T) with (TT n) by ring. rewrite GT. cbn [Pm]. rewrite Pm_rotj,rot_rot. eexists _,_. split; [|reflexivity]. transitivity ((c^2+s^2)*(c1^2+s1^2)). ring. rewrite cs,cs1. ring.
     * destruct (FL l ltac:(lia)) as [c2 [s2 [q1 q2]]]. exists c2,s2. split; auto. pose proof (tt_monj l n ltac:(lia)). destruct (Rle_dec (tt6 l) T); auto. unfold T in *. lra.
   + intros l t Hl Ht. destruct (Nat.eq_dec l n) as [->|N]. * change (tt6 (S n)) with (T+TT n) in Ht. fold T in Ht. destruct (Rle_dec t T); [lra|]. unfold g'. rewrite aire_rot by auto. intro A. destruct (Sg (t-T) ltac:(lra)) as [Bg _]. apply Pm_airej in A; auto. apply (NG (t-T) ltac:(lra) A).
     * pose proof (tt_monj (S l) n ltac:(lia)). destruct (Rle_dec t T); [|unfold T in *; lra]. apply (NZ l t); auto. lia. Qed.
End Suite.
