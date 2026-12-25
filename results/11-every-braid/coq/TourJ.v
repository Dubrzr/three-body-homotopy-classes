(* Pour un type de vol donne, l'angle balaye par les trois cotes vaut trois fois l'angle de l'axe plus un nombre entier de demi-tours, le meme pour tous les vols de ce type. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Bouts Sym Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Real9 Miroir10 EtatJ CodeJ LienJ Proche AngleJ.
Import ListNotations. Open Scope R_scope.
Definition satan (y:etat) := atan (y A3 CY/y A3 CX)+atan (y A2 CY/y A2 CX)+atan (y A1 CY/y A1 CX).
(* ---- continuite de l'etat de depart ---- *)
Section Cont.
Context {T:UniformSpace}.
Lemma cadd (f g:T->R) (x:T) : continuous f x -> continuous g x -> continuous (fun t => f t+g t) x. Proof. intros. now apply (continuous_plus f g). Qed.
Lemma csub (f g:T->R) (x:T) : continuous f x -> continuous g x -> continuous (fun t => f t-g t) x. Proof. intros. now apply (continuous_minus f g). Qed.
Lemma copp (f:T->R) (x:T) : continuous f x -> continuous (fun t => -f t) x. Proof. intros. now apply (continuous_opp f). Qed.
Lemma cmul (f g:T->R) (x:T) : continuous f x -> continuous g x -> continuous (fun t => f t*g t) x. Proof. intros. now apply (continuous_mult (K := R_AbsRing) f g). Qed.
Lemma ccst (c:R) (x:T) : continuous (fun _:T => c) x. Proof. apply continuous_const. Qed.
Lemma cinv (f:T->R) (x:T) : continuous f x -> f x<>0 -> continuous (fun t => /f t) x.
Proof. intros H N. apply (continuous_comp f Rinv x H). apply continuity_pt_filterlim. apply (continuity_pt_inv id (f x)); auto. apply derivable_continuous_pt,derivable_pt_id. Qed.
Lemma csqr (f:T->R) (x:T) : continuous f x -> 0<f x -> continuous (fun t => sqrt (f t)) x.
Proof. intros H N. apply (continuous_comp f sqrt x H). apply continuity_pt_filterlim. apply continuity_pt_sqrt. lra. Qed.
Lemma cdiv (f:T->R) c (x:T) : continuous f x -> continuous (fun t => f t/c) x. Proof. intro H. unfold Rdiv. apply cmul. exact H. apply ccst. Qed.
Lemma SJ_cont (w:T->v4) (jj:T->R) (x:T) : (forall i, continuous (fun t => w t i) x) -> continuous jj x -> sainj (w x) (jj x) -> forall p c, continuous (fun t => SJ (w t) (jj t) p c) x.
Proof. intros W J [w1 [w2 g0]]. pose proof (Rinv_0_lt_compat _ w1) as r1. pose proof (Rinv_0_lt_compat _ w2) as r2.
 assert (c1: continuous (fun t => /w t K1) x) by (apply cinv; [apply W|lra]). assert (c2: continuous (fun t => /w t K2) x) by (apply cinv; [apply W|lra]).
 assert (cD: continuous (fun t => dD (/w t K1) (/w t K2)) x) by (unfold dD; repeat apply cadd; apply cmul; auto).
 assert (cE: continuous (fun t => Ej (w t)) x) by (unfold Ej; apply cinv; auto; pose proof (dD0 _ _ r1 r2); lra).
 assert (ca: continuous (fun t => ra (w t)) x) by (unfold ra; apply cmul; apply W). assert (cb: continuous (fun t => rb (w t)) x) by (unfold rb; apply cmul; apply W).
 assert (cg: continuous (fun t => g12 (w t)) x) by (unfold g12; apply cinv; [now apply cadd|lra]).
 assert (cn: continuous (fun t => nu6 (w t)) x). { unfold nu6. apply csub. apply cadd. apply W. apply cadd. apply W. exact cg. apply cadd. apply ccst. apply cdiv. apply cadd. now apply cmul. apply cadd; now apply cmul. }
 assert (cG: continuous (fun t => gaj (w t) (jj t)) x). { unfold gaj,nuj. apply cmul; auto. apply csub; auto. apply cdiv. apply cmul; auto. now apply cmul. }
 assert (cc': continuous (fun t => ccj (w t) (jj t)) x) by (unfold ccj; now apply csqr). assert (cO: continuous (fun t => Omj (w t) (jj t)) x) by (unfold Omj; apply cdiv; now apply cmul).
 assert (s13: continuous (fun t => ccj (w t) (jj t)*(/w t K1+(/w t K2+/w t K2))) x) by (apply cmul; [exact cc'|apply cadd; [exact c1|apply cadd; exact c2]]).
 assert (s23: continuous (fun t => ccj (w t) (jj t)*(/w t K1+/w t K1+/w t K2)) x) by (apply cmul; [exact cc'|apply cadd; [apply cadd; exact c1|exact c2]]).
 assert (o1: continuous (fun t => Omj (w t) (jj t)*/w t K1) x) by (apply cmul; auto). assert (o2: continuous (fun t => Omj (w t) (jj t)*/w t K2) x) by (apply cmul; auto). assert (o3: continuous (fun t => Omj (w t) (jj t)*(/w t K1+/w t K2)) x) by (apply cmul; [auto|now apply cadd]).
 intros p c. destruct p,c; cbn [SJ].
 - exact (copp _ _ c1). - apply ccst. - exact (copp _ _ ca). - exact (csub _ _ _ s13 o1). - apply W.
 - exact (cadd _ _ _ c1 c2). - apply ccst. - exact (cadd _ _ _ cb ca). - exact (cadd _ _ _ (csub _ _ _ s23 s13) o3). - exact cg.
 - exact c2. - apply ccst. - exact cb. - exact (cadd _ _ _ s23 o2). - apply W. Qed.
End Cont.
(* ---- fonctions continues a valeurs entieres ---- *)
Definition cl (x:R) := Rmax 0 (Rmin 1 x).
Lemma cl01 x : 0<=cl x<=1. Proof. unfold cl,Rmax,Rmin. destruct (Rle_dec 1 x); destruct (Rle_dec 0 _); lra. Qed.
Lemma cl0 : cl 0 = 0. Proof. unfold cl,Rmax,Rmin. destruct (Rle_dec 1 0); destruct (Rle_dec 0 _); lra. Qed.
Lemma cl1 : cl 1 = 1. Proof. unfold cl,Rmax,Rmin. destruct (Rle_dec 1 1); destruct (Rle_dec 0 _); lra. Qed.
Lemma cl_cas (x:R) : (x<=0 /\ cl x = 0) \/ (1<=x /\ cl x = 1) \/ (0<=x<=1 /\ cl x = x).
Proof. unfold cl. destruct (Rle_dec 1 x) as [a|a]. right; left. split; auto. rewrite Rmin_left by auto. apply Rmax_right. lra. rewrite Rmin_right by lra. destruct (Rle_dec 0 x) as [b|b]. right; right. split. lra. now apply Rmax_right. left. split. lra. apply Rmax_left. lra. Qed.
Lemma cl_lip (x y:R) : Rabs (cl y-cl x)<=Rabs (y-x).
Proof. destruct (cl_cas x) as [[a ->]|[[a ->]|[a ->]]]; destruct (cl_cas y) as [[b ->]|[[b ->]|[b ->]]]; unfold Rabs; repeat match goal with |- context [Rcase_abs ?u] => destruct (Rcase_abs u) end; lra. Qed.
Lemma cl_cont (x:R) : continuous cl x.
Proof. apply eps_cont. intros e He. exists e. split; [exact He|]. intros y Hy. eapply Rle_lt_trans; [apply cl_lip|exact Hy]. Qed.
Lemma cst_entier (h:R->R) : (forall x, continuous h x) -> (forall x, exists n:Z, h x = IZR n) -> forall x, h x = h 0.
Proof. intros C I x. destruct (I x) as [n En]. destruct (I 0) as [m Em]. destruct (Z.eq_dec n m) as [->|N]. congruence. exfalso.
 set (y := IZR m+(if Z_lt_dec m n then 1/2 else -1/2)). assert (Hy: Rmin (h 0) (h x)<=y<=Rmax (h 0) (h x)). { rewrite En,Em. unfold y. destruct (Z_lt_dec m n) as [L|L].
   - assert (IZR (m+1)<=IZR n) by (apply IZR_le; lia). rewrite plus_IZR in H. rewrite Rmin_left,Rmax_right by lra. lra. - assert (IZR (n+1)<=IZR m) by (apply IZR_le; lia). rewrite plus_IZR in H. rewrite Rmin_right,Rmax_left by lra. lra. }
 destruct (IVT_gen h 0 x y) as [z [_ Hz]]; auto. intro u. apply continuity_pt_filterlim. apply C. destruct (I z) as [k Ek]. rewrite Ek in Hz. unfold y in Hz. destruct (Z_lt_dec m n).
 - assert (Q: IZR (2*k) = IZR (2*m+1)) by (rewrite plus_IZR,!mult_IZR; lra). apply eq_IZR in Q. lia. - assert (Q: IZR (2*k) = IZR (2*m-1)) by (rewrite minus_IZR,!mult_IZR; lra). apply eq_IZR in Q. lia. Qed.
(* ---- la direction d'un cote depend continument de l'etat ---- *)
Lemma atan_proche (y:etat) p : y p CX<>0 -> forall e, 0<e -> exists d, 0<d /\ forall y':etat, (forall p c, Rabs (y' p c-y p c)<d) -> Rabs (atan (y' p CY/y' p CX)-atan (y p CY/y p CX))<e.
Proof. intros N e He. set (X := y p CX) in *. set (Yy := y p CY). destruct (cont_eps atan (Yy/X)) with (e := e) as [d1 [d10 H1]]; auto. { apply continuity_pt_filterlim. apply derivable_continuous_pt. apply derivable_pt_atan. }
 assert (aX: 0<Rabs X) by now apply Rabs_pos_lt. set (S := Rabs X+Rabs Yy+1). assert (S0: 0<S) by (unfold S; pose proof (Rabs_pos Yy); lra). set (d := Rmin (Rabs X/2) (d1*(Rabs X*Rabs X)/(4*S))).
 assert (D0: 0<d1*(Rabs X*Rabs X)/(4*S)) by (apply Rdiv_lt_0_compat; [apply Rmult_lt_0_compat; auto; now apply Rmult_lt_0_compat|lra]). assert (D: 0<d /\ d<=Rabs X/2 /\ d<=d1*(Rabs X*Rabs X)/(4*S)) by (unfold d; split; [apply Rmin_pos; lra|split; [apply Rmin_l|apply Rmin_r]]).
 exists d. split. apply D. intros y' H'. apply H1. pose proof (H' p CX) as hx. pose proof (H' p CY) as hy. fold X in hx. fold Yy in hy. set (X' := y' p CX) in *. set (Y' := y' p CY) in *.
 assert (aX': Rabs X/2<=Rabs X'). { pose proof (Rabs_triang_inv X (X-X')) as t. replace (X-(X-X')) with X' in t by ring. rewrite (Rabs_minus_sym X X') in t. lra. } assert (N': X'<>0) by (intro z; rewrite z,Rabs_R0 in aX'; lra).
 replace (Y'/X'-Yy/X) with (((Y'-Yy)*X-Yy*(X'-X))*/(X'*X)) by (field; auto). rewrite Rabs_mult,Rabs_inv,Rabs_mult.
 assert (B: Rabs ((Y'-Yy)*X-Yy*(X'-X))<=d*S). { unfold Rminus at 1. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp,!Rabs_mult. assert (Rabs (Y'-Yy)*Rabs X<=d*Rabs X) by (apply Rmult_le_compat_r; lra). assert (Rabs Yy*Rabs (X'-X)<=Rabs Yy*d) by (apply Rmult_le_compat_l; [apply Rabs_pos|lra]). unfold S. lra. }
 assert (P: 0<Rabs X'*Rabs X) by (apply Rmult_lt_0_compat; lra). apply Rmult_lt_reg_r with (Rabs X'*Rabs X); auto. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. eapply Rle_lt_trans; [exact B|].
 apply Rle_lt_trans with (d1*(Rabs X*Rabs X)/4). { apply Rle_trans with (d1*(Rabs X*Rabs X)/(4*S)*S). apply Rmult_le_compat_r; lra. apply Req_le. field. lra. }
 assert (Rabs X*Rabs X/2<=Rabs X'*Rabs X) by (replace (Rabs X*Rabs X/2) with (Rabs X/2*Rabs X) by field; apply Rmult_le_compat_r; lra). assert (0<Rabs X*Rabs X) by now apply Rmult_lt_0_compat. nra. Qed.
Section Cst.
Variables (cL:v4->v4)(TT:R->R)(j0:R)(E:R->v4->R->etat).
Hypothesis HT : forall t, continuous TT t. Hypothesis HT0 : forall t, Rabs t<=1 -> 0<TT t.
Hypothesis HC : forall z i x, continuous (fun m => cL (fun k => m*z k) i) x.
Hypothesis HS : forall z j, bx z -> Rabs j<=j0 -> sainj (cL z) j.
Definition volde (j:R) (z:v4) (t:R) (f:R->etat) := exists e, 0<e /\ sol 1 f (-e) (TT t+e) /\ f 0 = SJ (cL z) j.
Hypothesis HE : forall j z t, Rabs j<=j0 -> bx z -> Rabs t<=1 -> exists f, volde j z t f /\ f (TT t) = E j z t.
Hypothesis HX : forall j z t p, Rabs j<=j0 -> bx z -> Rabs t<=1 -> E j z t p CX<>0.
Definition Pin j z t (x:R) := exists f, volde j z t f /\ x = RInt (fun s => Wt (f s)) 0 (TT t).
Definition Ib j z t := iota (Pin j z t).
Lemma volde_uni j z t f g : Rabs t<=1 -> volde j z t f -> volde j z t g -> forall u, 0<=u<=TT t -> f u = g u.
Proof. intros Ht [e [e0 [S F0]]] [d [d0 [S' G0]]] u Hu. pose proof (HT0 t Ht). set (r := Rmin e d). assert (R0: 0<r /\ r<=e /\ r<=d) by (unfold r; split; [now apply Rmin_pos|split; [apply Rmin_l|apply Rmin_r]]).
 apply (unicite f g (-r) (TT t+r) 0). eapply sol_inc; [| |exact S]; lra. eapply sol_inc; [| |exact S']; lra. lra. now rewrite F0,G0. lra. Qed.
Lemma Ib_ok j z t f : Rabs t<=1 -> volde j z t f -> Ib j z t = RInt (fun s => Wt (f s)) 0 (TT t).
Proof. intros Ht H. pose proof (HT0 t Ht). assert (U: forall x, Pin j z t x -> x = RInt (fun s => Wt (f s)) 0 (TT t)). { intros x [g [Hg ->]]. apply RInt_ext. intros u Hu. rewrite Rmin_left,Rmax_right in Hu by lra. f_equal. apply (volde_uni j z t); auto. lra. }
 apply U. apply (iota_correct (V := R_CompleteNormedModule) (Pin j z t)). exists (RInt (fun s => Wt (f s)) 0 (TT t)). split. now exists f. intros x Hx. symmetry. now apply U. Qed.
Lemma entier j z t f : Rabs j<=j0 -> bx z -> Rabs t<=1 -> volde j z t f -> f (TT t) = E j z t -> exists n:Z, RInt (fun s => Wt (f s)) 0 (TT t) = satan (E j z t)+IZR n*PI.
Proof. intros Hj Hz Ht [e [e0 [S F0]]] FT. pose proof (HT0 t Ht) as T0. assert (K: forall p, exists n:Z, RInt (fun s => om (f s) p) 0 (TT t) = atan (E j z t p CY/E j z t p CX)+IZR n*PI).
 { intro p. rewrite <- FT. apply (cote_tour f (-e) (TT t+e)); auto; try lra. rewrite F0. destruct p; reflexivity. rewrite FT. now apply HX. }
 destruct (K A3) as [n3 k3]. destruct (K A2) as [n2 k2]. destruct (K A1) as [n1 k1]. exists (n3+n2+n1)%Z. unfold Wt.
 assert (I: forall p, ex_RInt (fun s => om (f s) p) 0 (TT t)) by (intro p; apply (int_cont _ (-e) (TT t+e)); [intros; now apply (om_cont f (-e) (TT t+e))|lra|lra]).
 rewrite (RInt_plus (V := R_CompleteNormedModule) (fun s => om (f s) A3+om (f s) A2) (fun s => om (f s) A1)); [|apply (ex_RInt_plus (V := R_NormedModule)); auto|auto]. rewrite (RInt_plus (V := R_CompleteNormedModule) (fun s => om (f s) A3) (fun s => om (f s) A2)) by auto. unfold plus; simpl.
 rewrite k3,k2,k1. unfold satan. rewrite !plus_IZR. ring. Qed.
(* l'etat d'arrivee depend continument de tout a la fois *)
Hypothesis HC5 : forall z i e, 0<e -> exists d, 0<d /\ forall u:v4, (forall k, Rabs (u k-z k)<d) -> Rabs (cL u i-cL z i)<e.
Lemma SJ_joint z j : sainj (cL z) j -> forall e, 0<e -> exists d, 0<d /\ forall u j', (forall k, Rabs (u k-z k)<d) -> Rabs (j'-j)<d -> forall p c, Rabs (SJ (cL u) j' p c-SJ (cL z) j p c)<e.
Proof. intros SA e He. set (mk := fun v:R*(R*(R*R)) => (fun i => match i with K1 => fst v | K2 => fst (snd v) | K3 => fst (snd (snd v)) | K4 => snd (snd (snd v)) end):v4). set (w := cL z).
 assert (Cw: forall i (x:prod_UniformSpace (prod_UniformSpace R_UniformSpace (prod_UniformSpace R_UniformSpace (prod_UniformSpace R_UniformSpace R_UniformSpace))) R_UniformSpace), continuous (fun x => mk (fst x) i) x).
 { intros i x. destruct i; cbn [mk]; repeat first [apply continuous_fst|apply continuous_snd|apply (continuous_comp fst fst)|apply (continuous_comp fst (fun v => fst (snd v)))|apply (continuous_comp fst (fun v => fst (snd (snd v))))|apply (continuous_comp fst (fun v => snd (snd (snd v))))|apply (continuous_comp snd fst)|apply (continuous_comp snd (fun v => fst (snd v)))|apply (continuous_comp snd (fun v => snd (snd v)))|apply (continuous_comp snd snd)]. }
 set (x0 := ((w K1,(w K2,(w K3,w K4))),j)). assert (E0: mk (fst x0) = w) by (apply functional_extensionality; intros [| | |]; reflexivity).
 destruct (unif15 (fun p c d => forall x, ball x0 d x -> Rabs (SJ (mk (fst x)) (snd x) p c-SJ w j p c)<e)) as [d1 [d10 H1]].
 { intros p c. assert (C: continuous (fun x => SJ (mk (fst x)) (snd x) p c) x0). { apply (SJ_cont (fun x => mk (fst x)) (fun x => snd x) x0). intro i; apply Cw. apply continuous_snd. change (sainj (mk (fst x0)) j). rewrite E0. exact SA. }
   destruct (proj1 (filterlim_locally _ _) C (mkposreal e He)) as [d Hd]. exists d. split. apply cond_pos. intros x Hx. specialize (Hd x Hx). change (Rabs (SJ (mk (fst x)) (snd x) p c-SJ (mk (fst x0)) j p c)<e) in Hd. rewrite E0 in Hd. exact Hd. } { intros p c d d' _ L H x Hx. apply H. eapply ball_le; [exact L|exact Hx]. }
 destruct (HC5 z K1 d1 d10) as [a1 [a10 A1']]. destruct (HC5 z K2 d1 d10) as [a2 [a20 A2']]. destruct (HC5 z K3 d1 d10) as [a3 [a30 A3']]. destruct (HC5 z K4 d1 d10) as [a4 [a40 A4']].
 set (d := Rmin d1 (Rmin a1 (Rmin a2 (Rmin a3 a4)))). assert (D: 0<d /\ d<=d1 /\ d<=a1 /\ d<=a2 /\ d<=a3 /\ d<=a4). { unfold d. split. repeat apply Rmin_pos; auto. pose proof (Rmin_l d1 (Rmin a1 (Rmin a2 (Rmin a3 a4)))). pose proof (Rmin_r d1 (Rmin a1 (Rmin a2 (Rmin a3 a4)))). pose proof (Rmin_l a1 (Rmin a2 (Rmin a3 a4))). pose proof (Rmin_r a1 (Rmin a2 (Rmin a3 a4))). pose proof (Rmin_l a2 (Rmin a3 a4)). pose proof (Rmin_r a2 (Rmin a3 a4)). pose proof (Rmin_l a3 a4). pose proof (Rmin_r a3 a4). lra. }
 destruct D as [d0 [q0 [q1 [q2 [q3 q4]]]]]. exists d. split; auto. intros u j' Hu Hj p c. set (v := cL u).
 pose proof (H1 p c ((v K1,(v K2,(v K3,v K4))),j')) as K. replace (mk (fst ((v K1,(v K2,(v K3,v K4))),j'))) with v in K by (apply functional_extensionality; intros [| | |]; reflexivity). cbn [snd] in K. apply K.
 repeat split; cbn [fst snd]; [apply (A1' u)|apply (A2' u)|apply (A3' u)|apply (A4' u)|]; intros; try (eapply Rlt_le_trans; [apply Hu|assumption]). change (Rabs (j'-j)<d1). lra. Qed.
Lemma E_proche j z t : Rabs j<=j0 -> bx z -> Rabs t<=1 -> forall e, 0<e -> exists d, 0<d /\ forall j' u s, Rabs j'<=j0 -> bx u -> Rabs s<=1 -> Rabs (j'-j)<d -> (forall k, Rabs (u k-z k)<d) -> Rabs (s-t)<d -> forall p c, Rabs (E j' u s p c-E j z t p c)<e.
Proof. intros Hj Hz Ht e He. destruct (HE j z t Hj Hz Ht) as [g [[r [r0 [Sg G0]]] Eg]]. pose proof (HT0 _ Ht) as T0. destruct (proche2 g (-r) (TT t+r) (TT t) Sg ltac:(lra) ltac:(lra) e He) as [d [d0 P]].
 destruct (SJ_joint z j (HS z j Hz Hj) d d0) as [b1 [b10 B1]]. destruct (cont_eps TT t (HT t) d d0) as [b2 [b20 B2]]. exists (Rmin b1 b2). split. now apply Rmin_pos. pose proof (Rmin_l b1 b2). pose proof (Rmin_r b1 b2).
 intros j' u s Hj' Hu Hs Dj Dz Dt p c. destruct (HE j' u s Hj' Hu Hs) as [g' [[r' [r0' [Sg' G0']]] Eg']]. pose proof (HT0 _ Hs) as Ts. rewrite <- Eg,<- Eg'.
 apply (P g' (-r') (TT s+r') (TT s) Sg' ltac:(lra) ltac:(lra)). intros q o. rewrite G0',G0. apply B1. intro k; pose proof (Dz k); lra. lra. apply B2. lra. Qed.
Theorem tour_cst : exists n:Z, forall j z t f, Rabs j<=j0 -> bx z -> Rabs t<=1 -> volde j z t f -> f (TT t) = E j z t -> RInt (fun s => Wt (f s)) 0 (TT t) = satan (E j z t)+IZR n*PI.
Proof. destruct (Rle_dec 0 j0) as [J0|NJ]. 2:{ exists 0%Z. intros j z t f Hj. pose proof (Rabs_pos j). lra. }
 assert (z00: Rabs 0<=1) by (rewrite Rabs_R0; lra). assert (j00: Rabs 0<=j0) by (rewrite Rabs_R0; lra). set (o := (fun _:i4 => 0):v4). assert (o0: bx o) by (intro i; exact z00).
 destruct (HE 0 o 0 j00 o0 z00) as [f0 [V0 E0]]. destruct (entier 0 o 0 f0 j00 o0 z00 V0 E0) as [n Hn]. exists n. intros j z t f Hj Hz Ht V EF.
 set (jl := fun x => cl x*j). set (zl := fun x => (fun k => cl x*z k):v4). set (tl := fun x => cl x*t).
 assert (B: forall x a m, Rabs a<=m -> 0<=m -> Rabs (cl x*a)<=m). { intros x a m Ha Hm. rewrite Rabs_mult. pose proof (cl01 x). rewrite (Rabs_right (cl x)) by lra. pose proof (Rabs_pos a). nra. }
 assert (Bj: forall x, Rabs (jl x)<=j0) by (intro x; now apply B). assert (Bz: forall x, bx (zl x)) by (intros x k; apply B; [apply Hz|lra]). assert (Bt: forall x, Rabs (tl x)<=1) by (intro x; apply B; [exact Ht|lra]).
 set (h := fun x => (Ib (jl x) (zl x) (tl x)-satan (E (jl x) (zl x) (tl x)))/PI). pose proof PI_RGT_0 as PP.
 assert (HI: forall x, exists n:Z, h x = IZR n). { intro x. destruct (HE (jl x) (zl x) (tl x) (Bj x) (Bz x) (Bt x)) as [g [Vg Eg]]. destruct (entier _ _ _ g (Bj x) (Bz x) (Bt x) Vg Eg) as [m Hm]. exists m. unfold h. rewrite (Ib_ok _ _ _ g (Bt x) Vg),Hm. field. lra. }
 assert (HK: forall x, continuous h x).
 { intro x. apply eps_cont. intros e He. set (e1 := e*PI/4). assert (e10: 0<e1) by (unfold e1; apply Rdiv_lt_0_compat; [now apply Rmult_lt_0_compat|lra]).
   destruct (HE (jl x) (zl x) (tl x) (Bj x) (Bz x) (Bt x)) as [g [Vg Eg]]. pose proof Vg as [r [r0 [Sg G0]]]. pose proof (HT0 _ (Bt x)) as Tx.
   destruct (atan_proche (E (jl x) (zl x) (tl x)) A3 (HX _ _ _ A3 (Bj x) (Bz x) (Bt x)) e1 e10) as [a3 [a30 A3']]. destruct (atan_proche (E (jl x) (zl x) (tl x)) A2 (HX _ _ _ A2 (Bj x) (Bz x) (Bt x)) e1 e10) as [a2 [a20 A2']]. destruct (atan_proche (E (jl x) (zl x) (tl x)) A1 (HX _ _ _ A1 (Bj x) (Bz x) (Bt x)) e1 e10) as [a1 [a10 A1']].
   set (e2 := Rmin e1 (Rmin a3 (Rmin a2 a1))). assert (E2: 0<e2 /\ e2<=e1 /\ e2<=a3 /\ e2<=a2 /\ e2<=a1). { unfold e2. split. repeat apply Rmin_pos; auto. pose proof (Rmin_l e1 (Rmin a3 (Rmin a2 a1))). pose proof (Rmin_r e1 (Rmin a3 (Rmin a2 a1))). pose proof (Rmin_l a3 (Rmin a2 a1)). pose proof (Rmin_r a3 (Rmin a2 a1)). pose proof (Rmin_l a2 a1). pose proof (Rmin_r a2 a1). lra. }
   destruct E2 as [e20 [q1 [q2 [q3 q4]]]]. destruct (proche2 g (-r) (TT (tl x)+r) (TT (tl x)) Sg ltac:(lra) ltac:(lra) e2 e20) as [d [d0 P]].
   assert (cz: forall i, continuous (fun s => cL (zl s) i) x). { intro i. apply (continuous_comp cl (fun m => cL (fun k => m*z k) i)). apply cl_cont. apply HC. } assert (cj: continuous jl x) by (unfold jl; apply cmul; [apply cl_cont|apply ccst]). assert (ct: continuous (fun s => TT (tl s)) x). { apply (continuous_comp tl TT). unfold tl. apply cmul; [apply cl_cont|apply ccst]. apply HT. }
   destruct (unif15 (fun p c b => forall s, Rabs (s-x)<b -> Rabs (SJ (cL (zl s)) (jl s) p c-SJ (cL (zl x)) (jl x) p c)<d)) as [b1 [b10 B1]]. { intros p c. apply (cont_eps (fun s => SJ (cL (zl s)) (jl s) p c) x); auto. apply (SJ_cont (fun s => cL (zl s)) jl x cz cj). apply HS; auto. } { intros p c u v _ L H s Hs. apply H. lra. }
   destruct (cont_eps _ x ct d d0) as [b2 [b20 B2]]. exists (Rmin b1 b2). split. now apply Rmin_pos. intros s Hs. pose proof (Rmin_l b1 b2). pose proof (Rmin_r b1 b2).
   destruct (HE (jl s) (zl s) (tl s) (Bj s) (Bz s) (Bt s)) as [g' [Vg' Eg']]. pose proof Vg' as [r' [r0' [Sg' G0']]]. pose proof (HT0 _ (Bt s)) as Ts.
   destruct (P g' (-r') (TT (tl s)+r') (TT (tl s)) Sg' ltac:(lra) ltac:(lra)) as [P1 P2]. { intros p c. rewrite G0',G0. apply B1. lra. } { apply B2. lra. }
   rewrite Eg',Eg in P1. unfold h. rewrite (Ib_ok _ _ _ g' (Bt s) Vg'),(Ib_ok _ _ _ g (Bt x) Vg). set (I' := RInt (fun u => Wt (g' u)) 0 (TT (tl s))) in *. set (I0 := RInt (fun u => Wt (g u)) 0 (TT (tl x))) in *.
   pose proof (A3' _ (fun p c => Rlt_le_trans _ _ _ (P1 p c) q2)) as v3. pose proof (A2' _ (fun p c => Rlt_le_trans _ _ _ (P1 p c) q3)) as v2. pose proof (A1' _ (fun p c => Rlt_le_trans _ _ _ (P1 p c) q4)) as v1. unfold satan.
   set (u3 := atan (E (jl s) (zl s) (tl s) A3 CY/E (jl s) (zl s) (tl s) A3 CX)) in *. set (u2 := atan (E (jl s) (zl s) (tl s) A2 CY/E (jl s) (zl s) (tl s) A2 CX)) in *. set (u1 := atan (E (jl s) (zl s) (tl s) A1 CY/E (jl s) (zl s) (tl s) A1 CX)) in *.
   set (w3 := atan (E (jl x) (zl x) (tl x) A3 CY/E (jl x) (zl x) (tl x) A3 CX)) in *. set (w2 := atan (E (jl x) (zl x) (tl x) A2 CY/E (jl x) (zl x) (tl x) A2 CX)) in *. set (w1 := atan (E (jl x) (zl x) (tl x) A1 CY/E (jl x) (zl x) (tl x) A1 CX)) in *.
   assert (P2': Rabs (I'-I0)<e1) by (eapply Rlt_le_trans; [exact P2|exact q1]). apply Rabs_def2 in P2',v3,v2,v1. assert (e4: 4*e1 = e*PI) by (unfold e1; field).
   replace ((I'-(u3+u2+u1))/PI-(I0-(w3+w2+w1))/PI) with (((I'-I0)-(u3-w3)-(u2-w2)-(u1-w1))/PI) by (field; lra). unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/PI)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra).
   apply Rmult_lt_reg_r with PI; auto. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. rewrite <- e4. apply Rabs_def1; lra. }
 pose proof (cst_entier h HK HI 1) as Q. assert (o1: zl 0 = o) by (apply functional_extensionality; intro k; unfold zl,o; rewrite cl0; ring). assert (z1: zl 1 = z) by (apply functional_extensionality; intro k; unfold zl; rewrite cl1; ring).
 unfold h in Q. rewrite o1,z1 in Q. replace (jl 0) with 0 in Q by (unfold jl; rewrite cl0; ring). replace (tl 0) with 0 in Q by (unfold tl; rewrite cl0; ring). replace (jl 1) with j in Q by (unfold jl; rewrite cl1; ring). replace (tl 1) with t in Q by (unfold tl; rewrite cl1; ring).
 rewrite (Ib_ok j z t f Ht V),(Ib_ok 0 o 0 f0 z00 V0),Hn in Q. apply Rmult_eq_reg_r with (/PI). 2:{ apply Rinv_neq_0_compat. lra. } unfold Rdiv in Q. rewrite Rmult_plus_distr_r. set (I := RInt (fun s => Wt (f s)) 0 (TT t)) in *.
 replace ((satan (E 0 o 0)+IZR n*PI-satan (E 0 o 0))*/PI) with (IZR n*PI*/PI) in Q by ring. assert (Q': I*/PI = satan (E j z t)*/PI+IZR n*PI*/PI) by (rewrite <- Q; ring). exact Q'. Qed.
End Cst.
