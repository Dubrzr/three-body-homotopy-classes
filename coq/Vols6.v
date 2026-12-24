(* Resultat VI : la relation « un vol mene de w a w' », son renversement, et le recollement d'une suite de vols. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Sorted FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Bouts Sym Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6.
Import ListNotations. Open Scope R_scope.
Definition sain (w:v4) := 0<w K1 /\ 0<w K2 /\ 0<gam w.
Definition vol (tm:R) (k:nat) (w w':v4) (T:R) := lt2 k /\ sain w /\ sain w' /\ tm<=T /\ 0<T /\ exists f d c s, 0<d /\ sol 1 f (-d) (T+d) /\ f 0 = S6 w /\ c^2+s^2 = 1 /\ f T = rot c s (pm k (S6 w')) /\ forall t, 0<t<T -> aire (f t)<>0.
Lemma sain_RR w : sain w -> sain (RR w). Proof. intros [a [b c]]. split; [|split]; auto. now rewrite gam_RR. Qed.
Lemma mom_pm k y : bon y -> mom (pm k y) = mom y. Proof. intros [_ [h1 [h2 [h3 h4]]]]. destruct k as [|[|[|[|k]]]]; auto; unfold mom,pm,ng; ring. Qed.
Lemma ene_pm k y : bon y -> ene (pm k y) = ene y. Proof. intros [_ [h1 [h2 [h3 h4]]]]. destruct k as [|[|[|[|k]]]]; auto; unfold ene,pm,ng; field. Qed.
Lemma tau_kk k : lt2 k -> tau k k = 3%nat. Proof. intros [->|[->| ->]]; reflexivity. Qed.
Theorem passe_vol tm k w w' T : lt2 k -> passe tm k w w' T -> vol tm k w w' T.
Proof. intros Hk [w1 [w2 [g0 [y [Tm [T0 [[_ [f [d [L [d0 [Sf [F0 [FT [ML [OL [IL ZL]]]]]]]]]]] [By [Dy Ar]]]]]]]]].
 assert (A0: aire y = 0) by (pose proof (Ar F5) as q; exact q). assert (E2: exists t1 t2, L = [(t1,3%nat);(t2,k)] /\ t1<t2). { destruct L as [|[t1 a] [|[t2 b] [|]]]; try discriminate. simpl in ML. injection ML as -> ->. exists t1,t2. split; auto. inversion OL as [|? ? _ H]; subst. inversion H as [|? ? q _]; subst. exact q. }
 destruct E2 as [t1 [t2 [-> t12]]]. pose proof (IL (t1,3%nat) ltac:(simpl; auto)) as [a1 b1]. pose proof (IL (t2,k) ltac:(simpl; auto)) as [a2 b2]. simpl in a1,b1,a2,b2.
 assert (e1: t1 = 0). { destruct (ZL 0 ltac:(lra)) as [q|[q|[]]]. rewrite F0. apply (typ_S6 w w1 w2). exact q. simpl in q. lra. } assert (e2: t2 = T). { destruct (ZL T ltac:(lra)) as [q|[q|[]]]. rewrite FT. exact A0. simpl in q. lra. exact q. } subst t1 t2. rewrite FT in b2.
 destruct (cons f (-d) (T+d) Sf T 0 ltac:(lra) ltac:(lra)) as [c1 c2]. rewrite FT,F0,mom_S6 in c1. rewrite FT,F0,ene_S6 in c2 by auto.
 assert (Q: w0 (pm k y) = w'). { apply functional_extensionality. pose proof (Ar F1) as q1. pose proof (Ar F2) as q2. pose proof (Ar F3) as q3. pose proof (Ar F4) as q4. cbn [cib] in *. destruct Hk as [->|[->| ->]]; intros [| | |]; unfold w0,pm,ng,rv; rewrite <- ?q1,<- ?q2,<- ?q3,<- ?q4; unfold arr,cote,rv; ring. }
 destruct (normal (pm k y)) as [Gm [c [s [cs E]]]]; auto. now apply bon_pm. pose proof (typ_pm k k y Hk By b2) as t3. now rewrite tau_kk in t3. now rewrite mom_pm. now rewrite ene_pm. rewrite daire_pm by auto. lra.
 rewrite Q in Gm,E. split; auto. split. split; auto. split. { split; [|split; auto]. rewrite <- Q. unfold w0. apply (bon_pm k y By). rewrite <- Q. unfold w0. apply (bon_pm k y By). }
 split; auto. split; auto. exists f,d,c,s. split; auto. split; auto. split; auto. split; auto. split. rewrite FT,<- (pm_pm k y),E at 1. apply pm_rot.
 intros t Ht A. destruct (ZL t ltac:(lra) A) as [q|[q|[]]]; simpl in q; lra. Qed.
Lemma rot_inv c s y : c^2+s^2 = 1 -> rot c (-s) (rot c s y) = y.
Proof. intro E. rewrite rot_rot. replace (c*c- -s*s) with 1 by (rewrite <- E; ring). replace (-s*c+c*s) with 0 by ring. apply rot_1. Qed.
Theorem vol_rev tm k w w' T : vol tm k w w' T -> vol tm (rk k) (RR w') (RR w) T.
Proof. intros [Hk [Sw [Sw' [Tm [T0 [f [d [c [s [d0 [Sf [F0 [cs [FT NZ]]]]]]]]]]]]]]. assert (cs': c^2+(-s)^2 = 1) by (rewrite <- cs; ring). assert (Hk': lt2 (rk k)) by now apply lt2_rk.
 split; auto. split. now apply sain_RR. split. now apply sain_RR. split; auto. split; auto. exists (fun t => pm (rk k) (rot c (-s) (ren (f (-(t-T)))))),d,c,(-s). split; auto. split.
 { apply sol_pm. apply (sol_rot 1 c (-s) (fun t => ren (f (-(t-T)))) (-d) (T+d) cs'). pose proof (sol_dec 1 (fun t => ren (f (-t))) _ _ T (sol_ren f _ _ Sf)) as Q. replace (- -d+T) with (T+d) in Q by ring. replace (-(T+d)+T) with (-d) in Q by ring. exact Q. }
 split. { replace (-(0-T)) with T by ring. rewrite FT,ren_rot,rot_inv,ren_pm,pm_pm by auto. apply ren_S6; apply Sw'. }
 split; auto. split. { replace (-(T-T)) with 0 by ring. rewrite F0,pm_rot,ren_S6 by apply Sw. reflexivity. }
 intros t Ht A. destruct (Sf (-(t-T)) ltac:(lra)) as [B _]. assert (B2: bon (ren (f (-(t-T))))) by now apply bon_ren. rewrite aire_pm in A; [|auto|now apply bon_rot]. rewrite aire_rot,aire_ren in A by auto. apply (NZ (-(t-T)) ltac:(lra)). lra. Qed.
(* les coordonnees d'arrivee d'un vol sont celles de l'alignement atteint *)
Lemma arr_vol k c s w : lt2 k -> c^2+s^2 = 1 -> 0<w K1 -> 0<w K2 -> forall i, arr k (rot c s (pm k (S6 w))) i = cib w i.
Proof. intros Hk E W1 W2. pose proof (typ_S6 w W1 W2) as [A0 _]. assert (B: bon (S6 w)) by now apply bon_S6. assert (A1: aire (rot c s (pm k (S6 w))) = 0) by (rewrite aire_rot by auto; rewrite aire_pm by auto; rewrite A0; ring).
 assert (RV: forall y p, rv (rot c s y) p = rv y p) by (intros y p; unfold rv,rot; transitivity ((c^2+s^2)*(y p CX*y p CU+y p CY*y p CV)); [ring|rewrite E; ring]).
 intros [| | | |]; cbn [cib]; [| | | |exact A1]; unfold arr; rewrite ?RV; destruct Hk as [->|[->| ->]]; unfold cote,rot,pm,ng,rv; cbn [S6]; unfold ra,rb; try ring; field; lra. Qed.
(* recollement *)
Section Suite.
Variables (w:nat->v4) (ks:nat->nat) (TT:nat->R) (tm:R). Hypothesis t0m : 0<tm. Hypothesis HV : forall l, vol tm (ks l) (w l) (w (S l)) (TT l).
Fixpoint Pm (n:nat) (y:etat) : etat := match n with O => y | S n => Pm n (pm (ks n) y) end.
Fixpoint tt6 (n:nat) : R := match n with O => 0 | S n => tt6 n+TT n end.
Lemma TT0 l : tm<=TT l. Proof. apply (HV l). Qed.
Lemma tt_inc l : tt6 l+tm<=tt6 (S l). Proof. simpl. pose proof (TT0 l). lra. Qed.
Lemma tt_mon l m : (l<=m)%nat -> tt6 l<=tt6 m. Proof. induction 1. lra. pose proof (tt_inc m). lra. Qed.
Lemma tt_big n : INR n*tm<=tt6 n. Proof. induction n. simpl. lra. rewrite S_INR. pose proof (tt_inc n). lra. Qed.
Lemma Pm_rot n : forall c s y, Pm n (rot c s y) = rot c s (Pm n y). Proof. induction n; intros; simpl; auto. now rewrite pm_rot,IHn. Qed.
Lemma Pm_bon n : forall y, bon y -> bon (Pm n y). Proof. induction n; intros; simpl; auto. now apply IHn,bon_pm. Qed.
Lemma Pm_sol n : forall f A B, sol 1 f A B -> sol 1 (fun t => Pm n (f t)) A B. Proof. induction n; intros f A B H; simpl; auto. apply (IHn (fun t => pm (ks n) (f t))). now apply sol_pm. Qed.
Lemma Pm_aire n : forall y, bon y -> aire (Pm n y) = 0 -> aire y = 0. Proof. induction n; intros y B H; simpl in *; auto. apply IHn in H; [|now apply bon_pm]. rewrite aire_pm in H; auto. lra. apply (HV n). Qed.
Lemma recolle n : exists f d, 0<d /\ sol 1 f (-d) (tt6 n+d) /\ f 0 = S6 (w O) /\ (forall l, (l<=n)%nat -> exists c s, c^2+s^2 = 1 /\ f (tt6 l) = rot c s (Pm l (S6 (w l)))) /\ (forall l t, (l<n)%nat -> tt6 l<t<tt6 (S l) -> aire (f t)<>0).
Proof. induction n as [|n [f [d [d0 [Sf [F0 [FL NZ]]]]]]].
 - destruct (HV 0%nat) as [_ [Sw [_ [_ [T0 [f [d [c [s [d0 [Sf [F0 _]]]]]]]]]]]]. exists f,(Rmin d (TT 0%nat)). assert (0<Rmin d (TT 0%nat)) by now apply Rmin_pos. pose proof (Rmin_l d (TT 0%nat)). pose proof (Rmin_r d (TT 0%nat)). split; auto. split. eapply sol_inc; [| |exact Sf]; simpl; lra. split; auto. split; [|intros; lia].
   intros l Hl. replace l with 0%nat by lia. exists 1,0. split. ring. simpl. now rewrite rot_1.
 - destruct (HV n) as [Hk [Sw [Sw' [_ [T0 [g [e [c1 [s1 [e0 [Sg [G0 [cs1 [GT NG]]]]]]]]]]]]]]. destruct (FL n (Nat.le_refl n)) as [c [s [cs En]]]. set (T := tt6 n) in *.
   set (g' := fun t => rot c s (Pm n (g (t-T)))). assert (Sg': sol 1 g' (T-e) (T+TT n+e)). { apply sol_rot; auto. apply (Pm_sol n (fun t => g (t-T))). pose proof (sol_dec 1 g _ _ T Sg) as Q. eapply sol_inc; [| |exact Q]; lra. }
   set (r := Rmin d e). assert (R0: 0<r /\ r<=d /\ r<=e) by (unfold r; split; [now apply Rmin_pos|split; [apply Rmin_l|apply Rmin_r]]).
   assert (Pn: 0<=T) by (unfold T; pose proof (tt_big n); pose proof (pos_INR n); nra).
   exists (fun t => if Rle_dec t T then f t else g' t),r. split. lra. change (tt6 (S n)) with (T+TT n). split; [|split; [|split]].
   + apply (colle_sol 1 f g' T (-r) (T+TT n+r) r); try lra. eapply sol_inc; [| |exact Sf]; lra. eapply sol_inc; [| |exact Sg']; lra. unfold g'. replace (T-T) with 0 by ring. now rewrite G0,En.
   + destruct (Rle_dec 0 T); auto. lra.
   + intros l Hl. destruct (Nat.eq_dec l (S n)) as [->|N]. * change (tt6 (S n)) with (T+TT n). destruct (Rle_dec (T+TT n) T); [lra|]. unfold g'. replace (T+TT n-T) with (TT n) by ring. rewrite GT. cbn [Pm]. rewrite Pm_rot,rot_rot. eexists _,_. split; [|reflexivity]. transitivity ((c^2+s^2)*(c1^2+s1^2)). ring. rewrite cs,cs1. ring.
     * destruct (FL l ltac:(lia)) as [c2 [s2 [q1 q2]]]. exists c2,s2. split; auto. pose proof (tt_mon l n ltac:(lia)). destruct (Rle_dec (tt6 l) T); auto. unfold T in *. lra.
   + intros l t Hl Ht. destruct (Nat.eq_dec l n) as [->|N]. * change (tt6 (S n)) with (T+TT n) in Ht. fold T in Ht. destruct (Rle_dec t T); [lra|]. unfold g'. rewrite aire_rot by auto. intro A. destruct (Sg (t-T) ltac:(lra)) as [Bg _]. apply Pm_aire in A; auto. apply (NG (t-T) ltac:(lra) A).
     * pose proof (tt_mon (S l) n ltac:(lia)). destruct (Rle_dec t T); [|unfold T in *; lra]. apply (NZ l t); auto. lia. Qed.
End Suite.
