(* In English: finitely many flights, the first of which passes through rest, and whose last state satisfies the escape criterion of Evade14.v, give a
   solution defined for all time (globale_f): it follows the flights, and from the last syzygy on one body goes away for ever. *)
(* Un nombre fini de vols, dont le premier passe par l'arret et dont l'etat d'arrivee satisfait le critere d'evasion, donne une solution definie pour tout temps. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Repos9 Miroir10 Boucle10 Reseau10.
Require Import Evade14. Import ListNotations. Open Scope R_scope.
(* ---- des solutions de plus en plus longues issues du meme etat en font une seule ---- *)
Section Glo.
Variable y0:etat. Hypothesis H : forall T, 0<T -> exists f, sol 1 f (-T) T /\ f 0 = y0.
Definition Vl t p c (r:R) := exists T f, 0<T /\ sol 1 f (-T) T /\ f 0 = y0 /\ -T<t<T /\ f t p c = r.
Definition Gl (t:R) : etat := fun p c => iota (Vl t p c).
Lemma meme T f T' f' t : 0<T -> 0<T' -> sol 1 f (-T) T -> sol 1 f' (-T') T' -> f 0 = y0 -> f' 0 = y0 -> -T<t<T -> -T'<t<T' -> f t = f' t.
Proof. intros T0 T0' S S' F F' Ht Ht'. set (M := Rmin T T'). assert (HM: 0<M /\ M<=T /\ M<=T') by (unfold M; split; [now apply Rmin_pos|split; [apply Rmin_l|apply Rmin_r]]). assert (Hm: -M<t<M) by (unfold M,Rmin; destruct (Rle_dec T T'); lra).
 apply (unicite f f' (-M) M 0); auto; try lra. eapply sol_inc; [| |exact S]; lra. eapply sol_inc; [| |exact S']; lra. congruence. Qed.
Lemma Gl_ok T f t : 0<T -> sol 1 f (-T) T -> f 0 = y0 -> -T<t<T -> Gl t = f t.
Proof. intros T0 S F Ht. apply etat_ext. intros p c. unfold Gl. assert (U: Vl t p c (iota (Vl t p c))). { apply (iota_correct (V := R_CompleteNormedModule) (Vl t p c)). exists (f t p c). split. exists T,f. auto. intros r [T' [f' [a [b [d [e <-]]]]]]. now rewrite (meme T f T' f' t). }
 destruct U as [T' [f' [a [b [d [e <-]]]]]]. now rewrite (meme T f T' f' t). Qed.
Theorem Gl_sol A B : sol 1 Gl A B.
Proof. intros t _. set (T := Rabs t+1). pose proof (Rabs_pos t). assert (Ht: -T<t<T) by (unfold T; pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra). assert (T0: 0<T) by (unfold T; lra). destruct (H T T0) as [f [S F]]. destruct (S t Ht) as [b0 D]. rewrite (Gl_ok T f t T0 S F Ht). split; auto. intros p c.
 assert (P: 0<Rmin (t+T) (T-t)) by (apply Rmin_pos; lra). apply (is_derive_ext_loc (fun t => f t p c)); auto. exists (mkposreal _ P). intros z Hz. apply Rabs_lt_between' in Hz. simpl in Hz. pose proof (Rmin_l (t+T) (T-t)). pose proof (Rmin_r (t+T) (T-t)). now rewrite (Gl_ok T f z T0 S F) by lra. Qed.
Lemma Gl_0 : Gl 0 = y0. Proof. destruct (H 1 ltac:(lra)) as [f [S F]]. rewrite (Gl_ok 1 f 0); auto; lra. Qed.
End Glo.
Lemma pm3_ren' y : pm 3 (ren y) = rot (-1) 0 (trv y). Proof. rewrite trv_ren,rot_rot. replace (-1*-1-0*0) with 1 by ring. replace (0*-1+-1*0) with 0 by ring. now rewrite rot_1. Qed.
(* a mi-chemin entre un etat et le meme etat retourne dans le temps, l'arret *)
Lemma milieu_loc f d T c s : 0<d -> 0<T -> sol 1 f (-d) (T+d) -> c^2+s^2 = 1 -> f T = rot c s (trv (f 0)) -> nul (f (T/2)).
Proof. intros d0 T0 S cs E. pose proof (sol_dec 1 f (-d) (T+d) (-T) S) as S1. replace (-d+-T) with (-(T+d)) in S1 by ring. replace (T+d+-T) with d in S1 by ring.
 pose proof (sol_trv _ _ _ S) as S2. rewrite Ropp_involutive in S2. pose proof (sol_rot 1 c s _ _ _ cs S2) as S3.
 pose proof (unicite _ _ (-(T+d)) d 0 S1 S3 ltac:(lra)) as U. cbv beta in U. specialize (U ltac:(replace (0- -T) with T by ring; rewrite Ropp_0; exact E) (-(T/2)) ltac:(lra)).
 replace (-(T/2)- -T) with (T/2) in U by field. rewrite Ropp_involutive in U. assert (B: bon (f (T/2))) by (apply S; lra). now destruct (milieu_nul _ _ _ B U) as [_ [_ N]]. Qed.
Section Fini.
Variables (w:nat->v4) (ks:nat->nat) (TT:nat->R) (tm:R) (n:nat).
Hypotheses (t0m:0<tm)(HK:forall l, lt2 (ks l))(HT:forall l, tm<=TT l)(HV:forall l, (l<n)%nat -> vol tm (ks l) (w l) (w (S l)) (TT l))(n0:(0<n)%nat).
Notation tf := (tt6 TT).
Lemma tf_S l : tf (S l) = tf l+TT l. Proof. reflexivity. Qed.
Lemma tf_inc l : tf l+tm<=tf (S l). Proof. rewrite tf_S. pose proof (HT l). lra. Qed.
Lemma tf_mon l m : (l<=m)%nat -> tf l<=tf m. Proof. induction 1. lra. pose proof (tf_inc m). lra. Qed.
Lemma tf_pos l : 0<=tf l. Proof. change 0 with (tf 0). apply tf_mon. lia. Qed.
Lemma tf_lt l m : (l<m)%nat -> tf l+tm<=tf m. Proof. intro H. pose proof (tf_inc l). pose proof (tf_mon (S l) m H). lra. Qed.
Lemma Pm_solF m : forall f A B, sol 1 f A B -> sol 1 (fun t => Pm ks m (f t)) A B. Proof. induction m as [|m IH]; intros f A B H; simpl; auto. apply (IH (fun t => pm (ks m) (f t))). now apply sol_pm. Qed.
Lemma recolle_f m : (m<=n)%nat -> exists f d, 0<d /\ sol 1 f (-d) (tf m+d) /\ f 0 = S6 (w O) /\ (forall l, (l<=m)%nat -> exists c s, c^2+s^2 = 1 /\ f (tf l) = rot c s (Pm ks l (S6 (w l)))) /\ (forall l t, (l<m)%nat -> tf l<t<tf (S l) -> aire (f t)<>0).
Proof. induction m as [|m IH]; intro Hm.
 - destruct (HV 0%nat n0) as [_ [Sw [_ [_ [T0 [f [d [c [s [d0 [Sf [F0 _]]]]]]]]]]]]. exists f,(Rmin d (TT 0%nat)). assert (0<Rmin d (TT 0%nat)) by now apply Rmin_pos. pose proof (Rmin_l d (TT 0%nat)). pose proof (Rmin_r d (TT 0%nat)). split; auto. split. eapply sol_inc; [| |exact Sf]; simpl; lra. split; auto. split; [|intros; lia].
   intros l Hl. replace l with 0%nat by lia. exists 1,0. split. ring. simpl. now rewrite rot_1.
 - destruct (IH ltac:(lia)) as [f [d [d0 [Sf [F0 [FL NZ]]]]]]. destruct (HV m ltac:(lia)) as [Hk [Sw [Sw' [_ [T0 [g [e [c1 [s1 [e0 [Sg [G0 [cs1 [GT NG]]]]]]]]]]]]]]. destruct (FL m (Nat.le_refl m)) as [c [s [cs En]]]. set (T := tf m) in *.
   set (g' := fun t => rot c s (Pm ks m (g (t-T)))). assert (Sg': sol 1 g' (T-e) (T+TT m+e)). { apply sol_rot; auto. apply (Pm_solF m (fun t => g (t-T))). pose proof (sol_dec 1 g _ _ T Sg) as Q. eapply sol_inc; [| |exact Q]; lra. }
   set (r := Rmin d e). assert (R0: 0<r /\ r<=d /\ r<=e) by (unfold r; split; [now apply Rmin_pos|split; [apply Rmin_l|apply Rmin_r]]).
   assert (Pn: 0<=T) by apply tf_pos.
   exists (fun t => if Rle_dec t T then f t else g' t),r. split. lra. change (tf (S m)) with (T+TT m). split; [|split; [|split]].
   + apply (colle_sol 1 f g' T (-r) (T+TT m+r) r); try lra. eapply sol_inc; [| |exact Sf]; lra. eapply sol_inc; [| |exact Sg']; lra. unfold g'. replace (T-T) with 0 by ring. now rewrite G0,En.
   + destruct (Rle_dec 0 T); auto. lra.
   + intros l Hl. destruct (Nat.eq_dec l (S m)) as [->|N]. * change (tf (S m)) with (T+TT m). destruct (Rle_dec (T+TT m) T); [lra|]. unfold g'. replace (T+TT m-T) with (TT m) by ring. rewrite GT. cbn [Pm]. rewrite Pm_act,act_rot,<- Pm_act,rot_rot. eexists _,_. split; [|reflexivity]. transitivity ((c^2+s^2)*(c1^2+s1^2)). ring. rewrite cs,cs1. ring.
     * destruct (FL l ltac:(lia)) as [c2 [s2 [q1 q2]]]. exists c2,s2. split; auto. pose proof (tf_mon l m ltac:(lia)). destruct (Rle_dec (tf l) T); auto. unfold T in *. lra.
   + intros l t Hl Ht. destruct (Nat.eq_dec l m) as [->|N]. * change (tf (S m)) with (T+TT m) in Ht. fold T in Ht. destruct (Rle_dec t T); [lra|]. unfold g'. rewrite aire_rot by auto. intro A. destruct (Sg (t-T) ltac:(lra)) as [Bg _]. rewrite Pm_act in A. apply act_aire in A; auto. apply (NG (t-T) ltac:(lra) A). apply deb6_tous. exact HK.
     * pose proof (tf_mon (S l) m ltac:(lia)). destruct (Rle_dec t T); [|unfold T in *; lra]. apply (NZ l t); auto. lia. Qed.
Hypotheses (K0:ks 0%nat = 3%nat)(W1:w 1%nat = RR (w 0%nat))(Cr:crit (S6 (w n))).
Definition m0 := TT 0%nat/2.
Lemma m0_pos : 0<m0. Proof. unfold m0. pose proof (HT 0%nat). lra. Qed.
Lemma crit_loc y : crit y -> exists g, sol 1 g (-h1) h1 /\ g 0 = y.
Proof. intros [B [E [S [v0 [K [G C]]]]]]. destruct (bornes y B E ltac:(lra) S ltac:(lra)) as [b1 b2]. exact (loc y B b1 b2). Qed.
(* la suite des vols, puis l'evasion, jusqu'a un instant aussi lointain qu'on veut *)
Lemma longue : exists f d c s, 0<d /\ c^2+s^2 = 1 /\ sol 1 f (-d) (tf n+d) /\ f 0 = S6 (w O) /\ nul (f m0) /\ (forall l, (l<=n)%nat -> exists c s, c^2+s^2 = 1 /\ f (tf l) = rot c s (Pm ks l (S6 (w l)))) /\ (forall l t, (l<n)%nat -> tf l<t<tf (S l) -> aire (f t)<>0) /\
 forall T, 0<T -> exists F g, sol 1 F (-d) (tf n+T) /\ (forall t, t<=tf n -> F t = f t) /\ (forall t, tf n<=t<tf n+T -> F t = rot c s (Pm ks n (g (t-tf n))) /\ parti (g (t-tf n)) (6+11/10*(t-tf n))).
Proof. destruct (recolle_f n (Nat.le_refl n)) as [f [d [d0 [Sf [F0 [FL NZ]]]]]]. destruct (FL n (Nat.le_refl n)) as [c [s [cs En]]]. assert (h0: 0<h1) by (unfold h1; lra).
 assert (N0: nul (f m0)). { destruct (FL 1%nat ltac:(lia)) as [c1 [s1 [cs1 E1]]]. cbn [Pm] in E1. rewrite K0,W1 in E1. destruct (HV 0%nat n0) as [_ [[w1 [w2 _]] _]]. rewrite <- ren_S6 in E1 by auto. rewrite pm3_ren',rot_rot,<- F0 in E1.
   assert (t1: tf 1 = TT 0%nat) by (simpl; ring). rewrite t1 in E1. pose proof (HT 0%nat). pose proof (tf_mon 1 n ltac:(lia)). rewrite t1 in *. unfold m0. eapply (milieu_loc f d (TT 0%nat)); [exact d0|lra| | |exact E1]. eapply sol_inc; [| |exact Sf]; lra. transitivity (c1^2+s1^2). ring. exact cs1. }
 exists f,d,c,s. repeat (split; [assumption|]). intros T T0. destruct (prolonge_tout (S6 (w n)) h1 h0 Cr (crit_loc _ Cr) T) as [g [Sg G0]]. set (tn := tf n) in *. pose proof (tf_pos n) as tn0. fold tn in tn0.
 set (g' := fun t => rot c s (Pm ks n (g (t-tn)))). assert (Sg': sol 1 g' (tn-h1) (tn+T)). { apply sol_rot; auto. apply (Pm_solF n (fun t => g (t-tn))). pose proof (sol_dec 1 g _ _ tn Sg) as Q. eapply sol_inc; [| |exact Q]; lra. }
 set (r := Rmin d h1). assert (R0: 0<r /\ r<=d /\ r<=h1) by (unfold r; split; [now apply Rmin_pos|split; [apply Rmin_l|apply Rmin_r]]). assert (Et: g' tn = f tn) by (unfold g'; replace (tn-tn) with 0 by ring; now rewrite G0,En).
 exists (fun t => if Rle_dec t tn then f t else g' t),g. split; [|split].
 - apply (colle_sol 1 f g' tn (-d) (tn+T) r); try lra. eapply sol_inc; [| |exact Sf]; lra. eapply sol_inc; [| |exact Sg']; lra. now symmetry.
 - intros t Ht. destruct (Rle_dec t tn); [reflexivity|lra].
 - intros t Ht. split. destruct (Rle_dec t tn); [|reflexivity]. replace t with tn by lra. rewrite <- Et. reflexivity. apply (parti_pour_toujours g h1 T h0 Sg). now rewrite G0. lra. Qed.
Theorem globale_f : exists (G:R->etat) (c s:R), (forall A B, sol 1 G A B) /\ G 0 = S6 (w O) /\ nul (G m0) /\ (forall l, (l<=n)%nat -> exists c s, c^2+s^2 = 1 /\ G (tf l) = rot c s (Pm ks l (S6 (w l)))) /\ (forall l t, (l<n)%nat -> tf l<t<tf (S l) -> aire (G t)<>0) /\
 c^2+s^2 = 1 /\ forall t, tf n<=t -> exists y, G t = rot c s (Pm ks n y) /\ parti y (6+11/10*(t-tf n)).
Proof. destruct longue as [f [d [c [s [d0 [cs [Sf [F0 [N0 [FL [NZ LG]]]]]]]]]]]. pose proof m0_pos as mp. pose proof (tf_mon 1 n ltac:(lia)) as t1. assert (t1': tf 1 = 2*m0) by (unfold m0; simpl; field). rewrite t1' in t1. set (tn := tf n) in *. set (yr := f m0) in *.
 (* depuis l'arret, vers le futur et vers le passe *)
 assert (H: forall T, 0<T -> exists phi, sol 1 phi (-T) T /\ phi 0 = yr).
 { intros T T0. destruct (LG T T0) as [F [g [SF [Fa _]]]]. set (ph := fun t => F (t- -m0)). pose proof (sol_dec 1 F _ _ (-m0) SF) as S1. assert (P0: ph 0 = yr) by (unfold ph,yr; replace (0- -m0) with m0 by ring; apply Fa; lra).
   set (e := Rmin d m0). assert (e0: 0<e /\ e<=d /\ e<=m0) by (unfold e; split; [now apply Rmin_pos|split; [apply Rmin_l|apply Rmin_r]]).
   assert (S2: sol 1 ph (-m0) T) by (eapply sol_inc; [| |exact S1]; lra). pose proof (sol_trv ph _ _ S2) as S3. rewrite Ropp_involutive in S3.
   exists (fun t => if Rle_dec t 0 then trv (ph (-t)) else ph t). split. apply (colle_sol 1 (fun t => trv (ph (-t))) ph 0 (-T) T e); try lra. eapply sol_inc; [| |exact S3]; lra. eapply sol_inc; [| |exact S2]; lra. rewrite Ropp_0,P0. apply nul_trv. exact N0.
   destruct (Rle_dec 0 0); [|lra]. rewrite Ropp_0,P0. apply nul_trv. exact N0. }
 set (G0 := Gl yr). pose proof (Gl_sol yr H) as SG. pose proof (Gl_0 yr H) as GG. fold G0 in SG,GG. set (G := fun t => G0 (t-m0)).
 assert (SGm: forall A B, sol 1 G A B). { intros A B. pose proof (sol_dec 1 G0 (A-m0) (B-m0) m0 (SG _ _)) as q. replace (A-m0+m0) with A in q by ring. replace (B-m0+m0) with B in q by ring. exact q. }
 assert (Gm: G m0 = f m0) by (unfold G; replace (m0-m0) with 0 by ring; exact GG).
 assert (UF: forall F B, m0<B -> sol 1 F (-d) B -> F m0 = f m0 -> forall t, -d<t<B -> G t = F t). { intros F B Hb SF E t Ht. apply (unicite G F (-d) B m0); auto. lra. congruence. }
 assert (Gf: forall t, 0<=t<=tn -> G t = f t) by (intros t Ht; apply (UF f (tn+d)); auto; lra).
 exists G,c,s. split. exact SGm. split. rewrite Gf by lra. exact F0. split. rewrite Gm. exact N0.
 split. { intros l Hl. pose proof (tf_pos l). pose proof (tf_mon l n Hl). rewrite Gf by (unfold tn; lra). now apply FL. }
 split. { intros l t Hl Ht. pose proof (tf_pos l). pose proof (tf_mon (S l) n Hl). rewrite Gf by (unfold tn; lra). now apply (NZ l). }
 split. exact cs. intros t Ht. destruct (LG (t-tn+1) ltac:(lra)) as [F [g [SF [Fa Fb]]]]. destruct (Fb t ltac:(lra)) as [e1 e2]. exists (g (t-tn)). split; auto. rewrite <- e1. apply (UF F (tn+(t-tn+1))); auto; try lra. apply Fa. lra. Qed.
End Fini.
