(* RESULTAT IX, suite : un seul mouvement parti de l'arret, borne, qui passe aussi pres qu'on veut, a des dates aussi tardives qu'on veut, de chacun des mouvements periodiques de ChuteLibre9.v,
   a une rotation et un echange des corps pres. Vocabulaire : Mouvement2.v, Perm2.v, Final2.v, Sym.v (rot), Norm6.v (pm), Real9.v (act), debut de Repos9.v et de Borne9.v. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Cantor. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Mouvement2 Perm2 Final2 Suites2 Suite Flot Code Arc Point Bouts Sym Ballet Code6 Depart6 Vol6 Fam6 Lien6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9 Listes9 Don9 Atlas9 DicteeLibre9 Atlas9b Borne9 Bornes9 Atlas9c Voisin9 Sensible9 Dense9.
Import ListNotations. Open Scope R_scope.
(* une suite qui contient chaque entier n en blocs aussi longs qu'on veut *)
Definition univ (k:nat) : nat := fst (Cantor.of_nat (Nat.log2 (S k))).
Lemma univ_bloc n N : exists k1, (N<=k1)%nat /\ forall j, (k1<=j<k1+(2*N+1))%nat -> univ j = n.
Proof. set (b := Cantor.to_nat (n,(2*N+1)%nat)). pose proof (Cantor.to_nat_non_decreasing n (2*N+1)) as h. fold b in h. pose proof (Nat.pow_gt_lin_r 2 b ltac:(lia)) as g. exists (2^b-1)%nat. split. lia.
 intros j Hj. unfold univ. rewrite (Nat.log2_unique (S j) b). unfold b. now rewrite Cantor.cancel_of_to. lia. cbn [Nat.pow]. lia. Qed.
Lemma debut_bloc e n k1 K : (forall j, (k1<=j<k1+K)%nat -> e j = n) -> forall q, (q<=K)%nat -> debut e (k1+q) = (debut e k1+q*mR n)%nat.
Proof. intros H q. induction q as [|q IH]; intro Hq. rewrite Nat.add_0_r. lia. replace (k1+S q)%nat with (S (k1+q)) by lia. cbn [debut]. rewrite IH,H by lia. lia. Qed.
Lemma mot_bloc e n k1 K : (forall j, (k1<=j<k1+K)%nat -> e j = n) -> forall y, (y<K*mR n)%nat -> mot e (debut e k1+y) = tyi n (y mod mR n).
Proof. intros H y Hy. pose proof (mR1 n) as m1. pose proof (Nat.div_mod y (mR n) ltac:(lia)) as D. pose proof (Nat.mod_upper_bound y (mR n) ltac:(lia)) as B. set (q := (y/mR n)%nat) in *. set (i := (y mod mR n)%nat) in *. assert (qK: (q<K)%nat) by nia.
 unfold mot. replace (debut e k1+y)%nat with (debut e (k1+q)+i)%nat by (rewrite (debut_bloc e n k1 K H q) by lia; lia). assert (E: e (k1+q)%nat = n) by (apply H; lia). rewrite pos_uni by (rewrite E; exact B). now rewrite E. Qed.
Lemma types_bloc e n k1 N l : (forall j, (k1<=j<k1+(2*N+1))%nat -> e j = n) -> (Z.abs l<=Z.of_nat N)%Z -> tyP (mot (cst_ n)) (mR n) l = tyI (mot e) (l+Z.of_nat (debut e (k1+N)))%Z.
Proof. intros H Hl. pose proof (mR1 n) as m1. rewrite (debut_bloc e n k1 (2*N+1) H N) by lia. set (y := Z.to_nat (Z.of_nat (N*mR n)+l)). assert (Ny: (N<=N*mR n)%nat) by nia. assert (yl: (y<(2*N+1)*mR n)%nat) by (unfold y; nia).
 replace (l+Z.of_nat (debut e k1+N*mR n))%Z with (Z.of_nat (debut e k1+y)) by (unfold y; lia). rewrite tyI_n,(mot_bloc e n k1 _ H y yl).
 rewrite <- (tyP_per (mot (cst_ n)) (mR n) (Nat.lt_le_incl _ _ m1) l (Z.of_nat N)). replace (l+Z.of_nat N*(2*Z.of_nat (mR n)))%Z with (Z.of_nat (y+N*mR n)) by (unfold y; lia). rewrite per_c,mot_c. now rewrite Nat.mod_add by lia. Qed.
Lemma act_proche ks : forall (y y':etat) e, (forall p c, Rabs (y p c-y' p c)<=e) -> forall p c, Rabs (act ks y p c-act ks y' p c)<=e.
Proof. induction ks as [|k r IH]; intros y y' e H. exact H. cbn [act]. specialize (IH y y' e H). set (u := act r y) in *. set (u' := act r y') in *.
 assert (N: forall p c, Rabs (ng c (u p c)-ng c (u' p c))<=e). { intros p c. pose proof (IH p c) as h. destruct c; cbn [ng]; auto; (rewrite <- Rabs_Ropp; eapply Rle_trans; [|exact h]; apply Req_le; f_equal; ring). }
 intros p c. destruct k as [|[|[|[|k]]]]; try apply IH; destruct p; cbn [pm]; auto. Qed.
Lemma rot_proche c s y y' e : c^2+s^2 = 1 -> (forall p o, Rabs (y p o-y' p o)<=e) -> forall p o, Rabs (rot c s y p o-rot c s y' p o)<=2*e.
Proof. intros E H. assert (c1: Rabs c<=1) by (apply Rabs_le; nra). assert (s1: Rabs s<=1) by (apply Rabs_le; nra).
 assert (M: forall a x, Rabs a<=1 -> Rabs x<=e -> Rabs (a*x)<=e). { intros a x ha hx. rewrite Rabs_mult. pose proof (Rabs_pos a). pose proof (Rabs_pos x). nra. }
 intros p o. destruct o; cbn [rot].
 - replace (c*y p CX-s*y p CY-(c*y' p CX-s*y' p CY)) with (c*(y p CX-y' p CX)+-(s*(y p CY-y' p CY))) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. pose proof (M c _ c1 (H p CX)). pose proof (M s _ s1 (H p CY)). lra.
 - replace (s*y p CX+c*y p CY-(s*y' p CX+c*y' p CY)) with (s*(y p CX-y' p CX)+c*(y p CY-y' p CY)) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (M s _ s1 (H p CX)). pose proof (M c _ c1 (H p CY)). lra.
 - replace (c*y p CU-s*y p CV-(c*y' p CU-s*y' p CV)) with (c*(y p CU-y' p CU)+-(s*(y p CV-y' p CV))) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. pose proof (M c _ c1 (H p CU)). pose proof (M s _ s1 (H p CV)). lra.
 - replace (s*y p CU+c*y p CV-(s*y' p CU+c*y' p CV)) with (s*(y p CU-y' p CU)+c*(y p CV-y' p CV)) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (M s _ s1 (H p CU)). pose proof (M c _ c1 (H p CV)). lra.
 - pose proof (H p CG) as h. pose proof (Rabs_pos (y p CG-y' p CG)). lra. Qed.
(* positions et vitesses des trois corps : chaque coordonnee de q a l'instant t differe d'au plus eps de celle de q' a l'instant t' *)
Definition etats_voisins (eps:R) (q:mouvement) (t:R) (q':mouvement) (t':R) :=
 ((Rabs (x1 q t-x1 q' t')<=eps /\ Rabs (y1 q t-y1 q' t')<=eps) /\ (Rabs (x2 q t-x2 q' t')<=eps /\ Rabs (y2 q t-y2 q' t')<=eps) /\ (Rabs (x3 q t-x3 q' t')<=eps /\ Rabs (y3 q t-y3 q' t')<=eps)) /\
 ((Rabs (vx1 q t-vx1 q' t')<=eps /\ Rabs (vy1 q t-vy1 q' t')<=eps) /\ (Rabs (vx2 q t-vx2 q' t')<=eps /\ Rabs (vy2 q t-vy2 q' t')<=eps) /\ (Rabs (vx3 q t-vx3 q' t')<=eps /\ Rabs (vy3 q t-vy3 q' t')<=eps)).
Lemma etats_mv f t g t' e : (forall p c, Rabs (f t p c-g t' p c)<=e) -> etats_voisins (2*e) (mv 1 f) t (mv 1 g) t'.
Proof. intro V. assert (e0: 0<=e) by (pose proof (V A3 CX); pose proof (Rabs_pos (f t A3 CX-g t' A3 CX)); lra).
 assert (L: forall al be:R, Rabs al<=2 -> Rabs be<=2 -> forall c, Rabs ((al*f t A3 c+be*f t A2 c)/(2+1)-(al*g t' A3 c+be*g t' A2 c)/(2+1))<=2*e).
 { intros al be ha hb c. replace ((al*f t A3 c+be*f t A2 c)/(2+1)-(al*g t' A3 c+be*g t' A2 c)/(2+1)) with ((al*(f t A3 c-g t' A3 c)+be*(f t A2 c-g t' A2 c))/3) by field. unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/3)) by lra.
   pose proof (Rabs_triang (al*(f t A3 c-g t' A3 c)) (be*(f t A2 c-g t' A2 c))) as T. rewrite !Rabs_mult in T. pose proof (V A3 c). pose proof (V A2 c). assert (Rabs al*Rabs (f t A3 c-g t' A3 c)<=2*e) by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs be*Rabs (f t A2 c-g t' A2 c)<=2*e) by (apply Rmult_le_compat; auto using Rabs_pos). lra. }
 assert (r: forall r:R, r = 1 \/ r = -1 \/ r = 1+1 \/ r = -2 -> Rabs r<=2) by (intros r [->|[->|[->| ->]]]; unfold Rabs; destruct (Rcase_abs _); lra).
 unfold etats_voisins; cbn [mv x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3]. repeat split; apply L; apply r; auto. Qed.
(* version de travail, sur les etats relatifs : h passe pres de l'image de g u par une rotation et un echange des corps *)
Theorem universel_etat : exists (M:R) (h:R->etat), (forall A B, sol 1 h A B) /\ solution_globale 1 1 1 (mv 1 h) /\ arret (mv 1 h) 0 /\ energie 1 1 1 (mv 1 h) 0 = -1 /\ (forall t, borne_par M (mv 1 h) t) /\
 forall n:nat, exists (g:R->etat) (P u:R),
 ((forall A B, sol 1 g A B) /\ solution_globale 1 1 1 (mv 1 g) /\ arret (mv 1 g) 0 /\ energie 1 1 1 (mv 1 g) 0 = -1 /\ 0<P /\ arret (mv 1 g) P /\ (forall t, memes_places (mv 1 g) (t+2*P) t) /\
  (exists tau:nat->R, 0<tau 0%nat /\ (forall i, tau i<tau (S i)) /\ tau (264+16*n)%nat<P /\ forall t, 0<=t<=P -> (aligne (mv 1 g) t <-> exists i, (i<265+16*n)%nat /\ tau i = t))) /\
 forall eps T0:R, 0<eps -> exists (T c a:R) (ks:list nat), T0<T /\ c^2+a^2 = 1 /\ tous2 ks /\ forall p o, Rabs (h T p o-rot c a (act ks (g u)) p o)<=eps.
Proof. destruct atlas9c as [NP [NF [NB [TP [TF [TB [TM [a [b [HP [HF [HB [HR [UP [UF [UB AF]]]]]]]]]]]]]]]]. set (d := /IZR (2^12)). assert (d0: 0<d) by (apply Rinv_0_lt_compat,IZR_lt; reflexivity).
 exists (2*(1+Cb d TM)). set (e := univ). set (tyU := tyI (mot e)).
 assert (HbU: forall l, bon6 (tyU l)) by (intro; apply tyI_bon; apply mot_bon). assert (HcU: forall l, comp6 (tyU l) (tyU (l+1)%Z)) by (intro; apply tyI_comp; [apply mot_0|apply mot_bon|apply mot_comp]).
 destruct (chaine_ex kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 tyU HbU HcU) as [zU [sU HZU]]. assert (t0U: tyU (Z.of_nat 0) = LB) by reflexivity.
 pose proof (Qo_sol kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 tyU HbU HcU zU sU HZU) as SoU. set (fU := Qo cP9 cF9 TP TF TB tyU zU sU) in *.
 assert (BfU: forall t, bon (fU t)) by (intro t; apply (SoU (t-1) (t+1)); lra).
 assert (A0U: arret (mv 1 fU) 0). { pose proof (arret_o kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 tyU HbU HcU zU sU HZU 0%nat) as A. replace (mil TP TF TB tyU sU 0-mil TP TF TB tyU sU 0) with 0 in A by ring. apply A. reflexivity. intro l. apply (tyI_sym (mot e)). apply mot_0. }
 assert (n0U: nul (fU 0)) by (apply arret_nul; auto).
 exists fU. split. exact SoU. split. exact (Qo_glob kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 tyU HbU HcU zU sU HZU). split. exact A0U.
 split. { apply ene_energie; [apply BfU|exact n0U|]. apply (eneQ kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 tyU HbU HcU zU sU HZU). }
 split. exact (borneG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 d TM d0 basP basF UP UF UB tyU HbU HcU zU sU HZU n0U).
 intros n. set (m := mR n). pose proof (mR1 n) as m1. fold m in m1. assert (wm: mot (cst_ n) m = LB) by (apply mot_LB; exists 1%nat; rewrite debut_c; unfold m; lia).
 set (ty := tyP (mot (cst_ n)) m).
 assert (Hb: forall l, bon6 (ty l)) by (intro; apply tyP_bon; apply mot_bon). assert (Hc: forall l, comp6 (ty l) (ty (l+1)%Z)) by (intro; apply tyP_comp; auto using mot_0,mot_bon,mot_comp; lia).
 destruct (chaine_ex kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc) as [z [s HZ]].
 assert (y0: forall l, ty (2*Z.of_nat 0-l)%Z = rv6 (ty l)) by (intro l; apply tyP_sym; auto using mot_0; lia). assert (yM: forall l, ty (2*Z.of_nat m-l)%Z = rv6 (ty l)) by (intro l; apply tyP_symM; auto using mot_0; lia).
 assert (t0: ty (Z.of_nat 0) = LB) by (unfold ty; rewrite tyP_i by lia; apply mot_0). assert (tM: ty (Z.of_nat m) = LB) by (unfold ty; rewrite tyP_i by lia; exact wm).
 (* le mouvement periodique *)
 pose proof (arret_o kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 ty Hb Hc z s HZ 0%nat t0 y0) as A0. pose proof (arret_o kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 ty Hb Hc z s HZ m tM yM) as AM.
 replace (mil TP TF TB ty s 0-mil TP TF TB ty s 0) with 0 in A0 by ring. set (P := mil TP TF TB ty s m-mil TP TF TB ty s 0) in *.
 pose proof (tau_S kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as TS. pose proof (tau_0 kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as T0. pose proof tm9_0 as t9.
 set (ta := tau TP TF TB ty s) in *. assert (Tl: forall a b, (a<b)%nat -> ta a<ta b). { intros a' b' H. induction b' as [|b' IH]. lia. pose proof (TS b'). destruct (Nat.eq_dec a' b') as [->|N]. lra. specialize (IH ltac:(lia)). lra. }
 assert (EP: P = (ta (m-1)%nat+ta m)/2). { unfold P,ta,tau. unfold mil at 1. replace (S (m-1)) with m by lia. replace (Z.of_nat (S m)) with (Z.of_nat m+1)%Z by lia. field. }
 assert (P1: ta (m-1)%nat<P<ta m) by (rewrite EP; pose proof (Tl (m-1)%nat m ltac:(lia)); lra).
 assert (Pp: 0<P). { pose proof (Tl 0%nat (m-1)%nat ltac:(lia)). lra. }
 pose proof (Qo_sol kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as So. set (f := Qo cP9 cF9 TP TF TB ty z s) in *.
 assert (Bf: forall t, bon (f t)) by (intro t; apply (So (t-1) (t+1)); lra). assert (n0: nul (f 0)) by (apply arret_nul; auto). assert (nP: nul (f P)) by (apply arret_nul; auto).
 assert (per: forall t, f (t+2*P) = f t). { intro t. replace (t+2*P) with (P+(t+P)) by ring. rewrite (sym_arret f _ So nP). replace (P-(t+P)) with (0-t) by ring. rewrite <- (sym_arret f _ So n0). f_equal. ring. }
 set (Q := Qz cP9 cF9 TP TF TB ty z s). pose proof (QsG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as SQ. fold Q in SQ.
 assert (Q00: Q 0 = S6 (cF9 nF (z 0%Z))). { destruct (QokG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as [_ [E _]]. unfold Q. rewrite E. unfold Wz. change 0%Z with (Z.of_nat 0). rewrite t0. reflexivity. }
 pose proof (sain_G kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ 0%Z) as Sa. unfold Wz in Sa. change 0%Z with (Z.of_nat 0) in Sa. rewrite t0 in Sa. cbn [gau] in Sa. change (Z.of_nat 0) with 0%Z in Sa.
 exists f,P,(-mil TP TF TB ty s 0). split. { split. exact So. split. exact (Qo_glob kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ). split. exact A0.
 split. { apply ene_energie; [apply Bf|exact n0|]. apply (eneQ kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ). }
 split. exact Pp. split. exact AM.
 split. { intro t. unfold memes_places; cbn [mv x1 y1 x2 y2 x3 y3]. rewrite per. repeat split. }
 exists ta. split. exact T0. split. { intro i. pose proof (TS i). lra. } assert (m265: m = (265+16*n)%nat) by (unfold m,mR,nF; lia). split. { replace (264+16*n)%nat with (m-1)%nat by lia. apply P1. } rewrite <- m265.
   intros t Ht. unfold f. rewrite (tau_tous kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ t) by lra. fold ta. split; [|intros [i [_ E]]; exists i; exact E]. intros [i E]. exists i. split; auto. destruct (Nat.lt_ge_cases i m) as [q|q]; auto. exfalso. destruct (Nat.eq_dec i m) as [->|K]. lra. pose proof (Tl m i ltac:(lia)). lra. }
 intros eps Td He.
 destruct (S6_proche P_ (posF9 nF) (z 0%Z) Sa (eps/4) ltac:(lra)) as [e2 [e20 He2]]. destruct (petit2 e2 e20) as [N1 HN1].
 set (r0 := Td+mil TP TF TB tyU sU 0). set (N := (N1+Z.to_nat (up (Rabs r0/tm9)))%nat).
 assert (HN: 2*(63/64)^N<e2). { unfold N. rewrite pow_add. pose proof (pow_lt (63/64) N1 ltac:(lra)) as h1. assert (h2: (63/64)^(Z.to_nat (up (Rabs r0/tm9)))<=1) by (rewrite <- (pow1 (Z.to_nat (up (Rabs r0/tm9)))); apply pow_incr; lra). nra. }
 assert (Nr: r0<INR N*tm9). { pose proof tm9_0 as t9'. pose proof (archimed (Rabs r0/tm9)) as [h _]. assert (h0: 0<=Rabs r0/tm9) by (apply Rmult_le_pos; [apply Rabs_pos|apply Rlt_le,Rinv_0_lt_compat; lra]). assert (h1: IZR (up (Rabs r0/tm9))<=INR N). { unfold N. rewrite plus_INR,(INR_IZR_INZ (Z.to_nat (up (Rabs r0/tm9)))). rewrite Z2Nat.id by (apply le_IZR; lra). pose proof (pos_INR N1). lra. }
   assert (h2: Rabs r0/tm9<INR N) by lra. apply (Rmult_lt_compat_r tm9) in h2; [|lra]. replace (Rabs r0/tm9*tm9) with (Rabs r0) in h2 by (field; lra). pose proof (Rle_abs r0). lra. }
 destruct (univ_bloc n N) as [k1 [Hk1 Bl]]. set (c := debut e (k1+N)). assert (cN: (N<=c)%nat) by (unfold c; pose proof (debut_grand e (k1+N)); lia).
 (* la suite universelle, vue depuis le centre du bloc *)
 assert (HS: solch Z (fun l => l+1)%Z (fun l => Nt NP NF NB (tyU (l+Z.of_nat c)%Z)) (fun l => zU (l+Z.of_nat c)%Z) (fun l => sU (l+Z.of_nat c)%Z)).
 { destruct HZU as [a1 a2 a3]. constructor. intro p. apply a1. intro p. apply a2. intros p i. cbv beta. replace (p+1+Z.of_nat c)%Z with (p+Z.of_nat c+1)%Z by lia. apply a3. }
 destruct (proche kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB ty (fun l => tyU (l+Z.of_nat c)%Z) Hb z (fun l => zU (l+Z.of_nat c)%Z) s (fun l => sU (l+Z.of_nat c)%Z) HZ HS N (fun l Hl => types_bloc e n k1 N l Bl Hl) N (Nat.le_refl N) 0%Z ltac:(lia)) as [D1 _].
 cbv beta in D1. replace (0+Z.of_nat c)%Z with (Z.of_nat c) in D1 by lia.
 assert (tc: tyU (Z.of_nat c) = LB) by (unfold tyU; rewrite tyI_n; apply mot_LB; now exists (k1+N)%nat).
 destruct (QokG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 tyU HbU HcU zU sU HZU) as [_ [_ [_ F]]]. destruct (F c) as [cc [aa [cs EQ]]]. rewrite Pm_act in EQ. unfold wf,Wz in EQ. rewrite tc in EQ. cbn [gau] in EQ.
 set (ks := deb6 (kf kP9 kF9 tyU) c) in *. set (TT := tt6 (Tf TP TF TB tyU sU) c) in *.
 assert (Tt_: INR c*tm9<=TT). { unfold TT. rewrite <- tz_pos. clear - HP HF HB HbU HcU HZU. induction c as [|c IH]. simpl. change (Z.of_nat 0) with 0%Z. rewrite tz0G. lra. rewrite S_INR. replace (Z.of_nat (S c)) with (Z.of_nat c+1)%Z by lia. pose proof (tziG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 tyU HbU HcU zU sU HZU (Z.of_nat c)). lra. }
 exists (TT-mil TP TF TB tyU sU 0),cc,aa,ks. split. { assert (INR N*tm9<=INR c*tm9) by (apply Rmult_le_compat_r; [pose proof tm9_0; lra|now apply le_INR]). unfold r0 in Nr. lra. } split. exact cs.
 split. { apply deb6_tous. intro l. apply (volG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 tyU HbU HcU zU sU HZU (Z.of_nat l)). }
 assert (e4: 2*(eps/4)<=eps) by lra. intros p0 o0. apply Rle_trans with (2*(eps/4)); [|exact e4]. revert p0 o0. unfold fU,f,Qo. replace (mil TP TF TB tyU sU 0+(TT-mil TP TF TB tyU sU 0)) with TT by ring. replace (mil TP TF TB ty s 0+-mil TP TF TB ty s 0) with 0 by ring. fold Q. rewrite EQ,Q00.
 apply rot_proche. exact cs. apply act_proche. intros p o. rewrite Rabs_minus_sym. apply He2. intro i. pose proof (D1 i). lra. Qed.


(* ---- rotation et echange des corps, dits sur les corps eux-memes ---- *)
(* echange de deux corps : 1 : les corps 1 et 3 ; 2 : les corps 2 et 3 ; 3 : les corps 1 et 2 *)
Definition echange (k:nat) (q:mouvement) : mouvement := match k with
 | 1%nat => Mv (x3 q) (y3 q) (x2 q) (y2 q) (x1 q) (y1 q) (vx3 q) (vy3 q) (vx2 q) (vy2 q) (vx1 q) (vy1 q)
 | 2%nat => Mv (x1 q) (y1 q) (x3 q) (y3 q) (x2 q) (y2 q) (vx1 q) (vy1 q) (vx3 q) (vy3 q) (vx2 q) (vy2 q)
 | 3%nat => Mv (x2 q) (y2 q) (x1 q) (y1 q) (x3 q) (y3 q) (vx2 q) (vy2 q) (vx1 q) (vy1 q) (vx3 q) (vy3 q)
 | _ => q end.
Fixpoint echanges (ks:list nat) (q:mouvement) : mouvement := match ks with [] => q | k::r => echange k (echanges r q) end.
(* tout le plan tourne autour du centre de gravite, vitesses comprises *)
Definition tourne (c a:R) (q:mouvement) : mouvement := Mv
 (fun t => c*x1 q t-a*y1 q t) (fun t => a*x1 q t+c*y1 q t) (fun t => c*x2 q t-a*y2 q t) (fun t => a*x2 q t+c*y2 q t) (fun t => c*x3 q t-a*y3 q t) (fun t => a*x3 q t+c*y3 q t)
 (fun t => c*vx1 q t-a*vy1 q t) (fun t => a*vx1 q t+c*vy1 q t) (fun t => c*vx2 q t-a*vy2 q t) (fun t => a*vx2 q t+c*vy2 q t) (fun t => c*vx3 q t-a*vy3 q t) (fun t => a*vx3 q t+c*vy3 q t).
Definition pareil (q q':mouvement) (t:R) := (x1 q t = x1 q' t /\ y1 q t = y1 q' t /\ x2 q t = x2 q' t /\ y2 q t = y2 q' t /\ x3 q t = x3 q' t /\ y3 q t = y3 q' t) /\
 (vx1 q t = vx1 q' t /\ vy1 q t = vy1 q' t /\ vx2 q t = vx2 q' t /\ vy2 q t = vy2 q' t /\ vx3 q t = vx3 q' t /\ vy3 q t = vy3 q' t).
Lemma pm_corps k f t : bon (f t) -> pareil (mv 1 (fun t => pm k (f t))) (echange k (mv 1 f)) t.
Proof. intros [_ [h1 [h2 [h3 h4]]]]. destruct k as [|[|[|[|k]]]]; unfold pareil; cbn [echange mv x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3 pm ng]; rewrite ?h1,?h2,?h3,?h4; repeat split; field. Qed.
Lemma ech_pareil k q q' t : pareil q q' t -> pareil (echange k q) (echange k q') t.
Proof. unfold pareil. intros [[a1 [a2 [a3 [a4 [a5 a6]]]]] [b1 [b2 [b3 [b4 [b5 b6]]]]]]. destruct k as [|[|[|[|k]]]]; cbn [echange x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3]; repeat split; assumption. Qed.
Lemma pareil_tr q1 q2 q3 t : pareil q1 q2 t -> pareil q2 q3 t -> pareil q1 q3 t.
Proof. unfold pareil. intros [[a1 [a2 [a3 [a4 [a5 a6]]]]] [b1 [b2 [b3 [b4 [b5 b6]]]]]] [[c1 [c2 [c3 [c4 [c5 c6]]]]] [d1 [d2 [d3 [d4 [d5 d6]]]]]]. repeat split; congruence. Qed.
Lemma act_corps ks g t : (forall t, bon (g t)) -> pareil (mv 1 (fun t => act ks (g t))) (echanges ks (mv 1 g)) t.
Proof. intro B. induction ks as [|k r IH]. unfold pareil; repeat split. cbn [act echanges]. eapply pareil_tr. apply (pm_corps k (fun t => act r (g t))). now apply act_bon. now apply ech_pareil. Qed.
Lemma rot_corps c a f t : pareil (mv 1 (fun t => rot c a (f t))) (tourne c a (mv 1 f)) t.
Proof. unfold pareil; cbn [tourne mv x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3 rot]. repeat split; field. Qed.
Lemma tou_pareil c a q q' t : pareil q q' t -> pareil (tourne c a q) (tourne c a q') t.
Proof. unfold pareil. intros [[a1 [a2 [a3 [a4 [a5 a6]]]]] [b1 [b2 [b3 [b4 [b5 b6]]]]]]. cbn [tourne x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3]. rewrite a1,a2,a3,a4,a5,a6,b1,b2,b3,b4,b5,b6. repeat split. Qed.
Lemma voisins_pareil eps q t q1 q2 t' : pareil q1 q2 t' -> etats_voisins eps q t q1 t' -> etats_voisins eps q t q2 t'.
Proof. unfold pareil,etats_voisins. intros [[a1 [a2 [a3 [a4 [a5 a6]]]]] [b1 [b2 [b3 [b4 [b5 b6]]]]]]. rewrite a1,a2,a3,a4,a5,a6,b1,b2,b3,b4,b5,b6. auto. Qed.

Lemma act_rev ks y : act (List.rev ks) (act ks y) = y.
Proof. induction ks as [|k r IH]. reflexivity. cbn [List.rev act]. rewrite act_app. cbn [act]. now rewrite pm_pm. Qed.
Lemma act_rev2 ks y : act ks (act (List.rev ks) y) = y.
Proof. rewrite <- (List.rev_involutive ks) at 1. apply act_rev. Qed.
Lemma rot_inv2 c a y : c^2+a^2 = 1 -> rot c a (rot c (-a) y) = y.
Proof. intro H. replace a with (- -a) at 1 by ring. apply rot_inv. rewrite <- H. ring. Qed.
Lemma sol_dep g u : (forall A B, sol 1 g A B) -> forall A B, sol 1 (fun t => g (u+t)) A B.
Proof. intros S A B. replace (fun t => g (u+t)) with (fun t => g (t- -u)) by (apply FunctionalExtensionality.functional_extensionality; intro; f_equal; ring). replace A with ((A+u)+ -u) by ring. replace B with ((B+u)+ -u) by ring. apply sol_dec. apply S. Qed.
(* passer pres d'un etat, c'est suivre le mouvement aussi longtemps qu'on veut *)
Lemma suivre h g u : (forall A B, sol 1 h A B) -> (forall A B, sol 1 g A B) ->
 (forall eps T0:R, 0<eps -> exists (T c a:R) (ks:list nat), T0<T /\ c^2+a^2 = 1 /\ tous2 ks /\ forall p o, Rabs (h T p o-rot c a (act ks (g u)) p o)<=eps) ->
 forall eps T0 D:R, 0<eps -> 0<=D -> exists (T c a:R) (ks:list nat), T0<T /\ c^2+a^2 = 1 /\ tous2 ks /\ forall t, 0<=t<=D -> forall p o, Rabs (h (T+t) p o-rot c a (act ks (g (u+t))) p o)<=eps.
Proof. intros Sh Sg H eps T0 D He HD. destruct (dep_cont (fun t => g (u+t)) D HD (sol_dep g u Sg) (eps/2) ltac:(lra)) as [eta [eta0 Het]]. destruct (H (eta/2) T0 ltac:(lra)) as [T [c [a [ks [h1 [h2 [h3 h4]]]]]]].
 exists T,c,a,ks. split; auto. split; auto. split; auto. set (G := fun t => act (List.rev ks) (rot c (-a) (h (T+t)))). assert (h2': c^2+(-a)^2 = 1) by (rewrite <- h2; ring).
 assert (SG: forall A B, sol 1 G A B). { intros A B. unfold G. apply (act_sol (List.rev ks) (fun t => rot c (-a) (h (T+t)))). apply (sol_rot 1 c (-a) (fun t => h (T+t))). exact h2'. now apply sol_dep. }
 assert (I: g u = act (List.rev ks) (rot c (-a) (rot c a (act ks (g u))))) by (rewrite rot_inv by exact h2; symmetry; apply act_rev).
 assert (C0: forall p o, Rabs (g (u+0) p o-G 0 p o)<=eta). { rewrite Rplus_0_r. unfold G. rewrite Rplus_0_r. rewrite I. replace eta with (2*(eta/2)) by field. apply act_proche. apply rot_proche. exact h2'. intros p o. rewrite Rabs_minus_sym. apply h4. }
 intros t Ht. pose proof (Het G SG C0 t Ht) as C. cbv beta in C. assert (E: h (T+t) = rot c a (act ks (G t))). { unfold G. rewrite act_rev2. symmetry. now apply rot_inv2. }
 rewrite E. replace eps with (2*(eps/2)) by field. apply rot_proche. exact h2. apply act_proche. intros p o. rewrite Rabs_minus_sym. apply C. Qed.
(* Il existe une borne M et un mouvement q de trois masses egales, solution de la loi de Newton pour tout temps, sans collision, d'energie -1, a l'arret a l'instant 0, qui reste entre -M et M, tels que
   pour tout entier n on ait ceci. Il existe un mouvement periodique q', sans collision, d'energie -1, a l'arret aux instants 0 et P, avec exactement 265 + 16 n alignements entre les deux, et un
   instant u. Pour tout eps > 0, toute date T0 et toute duree D, il existe une date T > T0, une rotation (c,a) et un echange des corps ks tels que, pendant toute la duree D, q a partir de T suive
   a eps pres, positions et vitesses, le mouvement q' a partir de u, une fois celui-ci tourne et ses corps echanges. Autrement dit, q refait chacun de ces mouvements periodiques, aussi fidelement
   et aussi longtemps qu'on veut, une infinite de fois. *)
Theorem universel : exists (M:R) (q:mouvement), solution_globale 1 1 1 q /\ arret q 0 /\ energie 1 1 1 q 0 = -1 /\ (forall t, borne_par M q t) /\
 forall n:nat, exists (q':mouvement) (P u:R),
 (solution_globale 1 1 1 q' /\ arret q' 0 /\ energie 1 1 1 q' 0 = -1 /\ 0<P /\ arret q' P /\ (forall t, memes_places q' (t+2*P) t) /\
  (exists tau:nat->R, 0<tau 0%nat /\ (forall i, tau i<tau (S i)) /\ tau (264+16*n)%nat<P /\ forall t, 0<=t<=P -> (aligne q' t <-> exists i, (i<265+16*n)%nat /\ tau i = t))) /\
 forall eps T0 D:R, 0<eps -> 0<=D -> exists (T c a:R) (ks:list nat), T0<T /\ c^2+a^2 = 1 /\ tous2 ks /\ forall t, 0<=t<=D -> etats_voisins eps q (T+t) (tourne c a (echanges ks q')) (u+t).
Proof. destruct universel_etat as [M [h [Sh [So [A0 [En [Bo H]]]]]]]. exists M,(mv 1 h). split; auto. split; auto. split; auto. split; auto. intro n. destruct (H n) as [g [P [u [[Sg R] V]]]]. exists (mv 1 g),P,u. split. exact R.
 intros eps T0 D He HD. destruct (suivre h g u Sh Sg V (eps/2) T0 D ltac:(lra) HD) as [T [c [a [ks [h1 [h2 [h3 h4]]]]]]]. exists T,c,a,ks. split; auto. split; auto. split; auto. intros t Ht.
 assert (B: forall t, bon (g t)) by (intro x; apply (Sg (x-1) (x+1)); lra).
 apply (voisins_pareil eps (mv 1 h) (T+t) (mv 1 (fun t => rot c a (act ks (g t))))). eapply pareil_tr. apply (rot_corps c a (fun t => act ks (g t))). apply tou_pareil. now apply act_corps.
 replace eps with (2*(eps/2)) by field. apply etats_mv. exact (h4 t Ht). Qed.
Print Assumptions universel.
