(* Le reseau a moment j : les memes cinq blocs, avec des tours de manege intercales, et l'angle total au choix. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 Boucle10 Reseau10 Tour10 Reduit10 Infini10 Reduit11 Tour11 Figures11 EtatJ VolsJ GlobJ ReseauJ AngleJ TourJ VolJ MaillonJ ChaineJ BoucleJ OrientJ ContJ RempliJ. Require Import Reduit10 Reduit11.
Import ListNotations. Open Scope R_scope.
Section R.
Variables (kP kF kY kZ kK:nat->nat) (nP nF nY nZ nK:nat) (cP cF cY cZ cK:nat->v4->v4) (NP NF NY NZ NK:nat->R->v4->v4->R->i5->R) (NB:R->v4->v4->R->i5->R) (TP TF TY TZ TK:nat->R->R) (TB:R->R) (hP hF hY hZ hK:nat->R->v4->v4->R->R) (hB:R->v4->v4->R->R) (mP mF mY mZ mK:nat->Z) (mB:Z) (tm j0:R).
Hypothesis t0m : 0<tm.
Hypothesis MP : forall i, (i<nP)%nat -> mlJ tm j0 (kP i) (cP i) (cP (S i)) (NP i) (TP i) (hP i) (mP i).
Hypothesis MF : forall i, (i<nF)%nat -> mlJ tm j0 (kF i) (cF i) (cF (S i)) (NF i) (TF i) (hF i) (mF i).
Hypothesis ML : mlJ tm j0 3 (cF nF) (rC (cF nF)) NB TB hB mB.
Hypothesis MY : forall i, (i<nY)%nat -> mlJ tm j0 (kY i) (cY i) (cY (S i)) (NY i) (TY i) (hY i) (mY i).
Hypothesis MZ : forall i, (i<nZ)%nat -> mlJ tm j0 (kZ i) (cZ i) (cZ (S i)) (NZ i) (TZ i) (hZ i) (mZ i).
Hypothesis MK : forall i, (i<nK)%nat -> mlJ tm j0 (kK i) (cK i) (cK (S i)) (NK i) (TK i) (hK i) (mK i).
Hypotheses (BF:cF O = cP O)(BY:cY O = cP O)(BZ:cZ O = cP O)(SB:rC (cP O) = cP O)(SA:rC (cP nP) = cP nP)(SY:mC (cY nY) = cY nY)(SZ:mC (cZ nZ) = cZ nZ)(BK:cK O = cP O)(SK:rC (cK nK) = cK nK).
Definition suite (k:nat->nat) (c:nat->v4->v4) (N:nat->R->v4->v4->R->i5->R) (T:nat->R->R) (h:nat->R->v4->v4->R->R) (m:nat->Z) (n:nat) : list lienj := map (fun i => Lj (k i) (c i) (c (S i)) (N i) (T i) (h i) (m i)) (seq 0 n).
Lemma chem_suite k c N T h m n : (forall i, (i<n)%nat -> mlJ tm j0 (k i) (c i) (c (S i)) (N i) (T i) (h i) (m i)) -> chemj tm j0 (c O) (suite k c N T h m n) (c n).
Proof. induction n as [|n IH]; intro H. reflexivity. unfold suite. rewrite seq_S,map_app. apply (chemj_app tm j0 _ _ (c n)). apply IH. intros; apply H; lia. cbn [map chemj jg jd]. split. unfold bonlj. cbn [jk jg jd jN jT jth jn]. apply H. lia. split; reflexivity. Qed.
Lemma lk_suite k c N T h m n : map jk (suite k c N T h m n) = map k (seq 0 n). Proof. unfold suite. rewrite map_map. reflexivity. Qed.
Definition LP := suite kP cP NP TP hP mP nP. Definition LF := suite kF cF NF TF hF mF nF. Definition LY := suite kY cY NY TY hY mY nY. Definition LZ := suite kZ cZ NZ TZ hZ mZ nZ. Definition LK := suite kK cK NK TK hK mK nK.
Definition LB := Lj 3 (cF nF) (rC (cF nF)) NB TB hB mB.
Definition lb (b:bloc) : list lienj := match b with Tm => LP++List.rev (map rvj LP) | Fr => LF++LB::List.rev (map rvj LF) | FY => LY++List.rev (map mvj LY) | FZ => LZ++List.rev (map mvj LZ) | FK => LK++List.rev (map rvj LK) end.
Definition c0 := cP O.
Definition base (m:bool) := if m then mC c0 else c0.
Lemma lb_ok b : chemj tm j0 c0 (lb b) (base (retourne_miroir b)).
Proof. destruct b; cbn [lb retourne_miroir base]; unfold c0.
 - pose proof (chem_suite kP cP NP TP hP mP nP MP) as H. fold LP in H. apply (chemj_app tm j0 _ _ (cP nP)). exact H. pose proof (chemj_rvj tm j0 _ _ _ H) as E. rewrite SA,SB in E. exact E.
 - pose proof (chem_suite kF cF NF TF hF mF nF MF) as H. fold LF in H. pose proof (chemj_rvj tm j0 _ _ _ H) as E. rewrite BF in H,E. rewrite SB in E. apply (chemj_app tm j0 _ _ (cF nF)). exact H. cbn [chemj jg jd LB]. split. exact ML. split. reflexivity. exact E.
 - pose proof (chem_suite kY cY NY TY hY mY nY MY) as H. fold LY in H. pose proof (chemj_mvj tm j0 _ _ _ H) as E. rewrite BY in H,E. rewrite SY in E. apply (chemj_app tm j0 _ _ (cY nY)). exact H. exact E.
 - pose proof (chem_suite kZ cZ NZ TZ hZ mZ nZ MZ) as H. fold LZ in H. pose proof (chemj_mvj tm j0 _ _ _ H) as E. rewrite BZ in H,E. rewrite SZ in E. apply (chemj_app tm j0 _ _ (cZ nZ)). exact H. exact E.
 - pose proof (chem_suite kK cK NK TK hK mK nK MK) as H. fold LK in H. pose proof (chemj_rvj tm j0 _ _ _ H) as E. rewrite BK in H,E. rewrite SK,SB in E. apply (chemj_app tm j0 _ _ (cK nK)). exact H. exact E. Qed.
Lemma base_m : rC (mC c0) = mC c0. Proof. rewrite <- mC_rC. unfold c0. now rewrite SB. Qed.
Lemma lb_mir b : chemj tm j0 (mC c0) (map avj (lb b)) (base (negb (retourne_miroir b))).
Proof. pose proof (chemj_avj tm j0 _ _ _ (lb_ok b)) as H. rewrite base_m in H. destruct (retourne_miroir b); cbn [base negb] in *. rewrite mC_mC in H. unfold c0 in *. now rewrite SB in H. now rewrite base_m in H. Qed.
Fixpoint mot (m:bool) (bs:list bloc) : list lienj := match bs with [] => [] | b::r => (if m then map avj (lb b) else lb b)++mot (xorb m (retourne_miroir b)) r end.
Lemma mot_ok bs : forall m, chemj tm j0 (base m) (mot m bs) (base (fin_m m bs)).
Proof. induction bs as [|b r IH]; intro m; cbn [mot fin_m]. reflexivity. apply (chemj_app tm j0 _ _ (base (xorb m (retourne_miroir b)))); [|apply IH]. destruct m; cbn [xorb]. pose proof (lb_mir b) as H. destruct (retourne_miroir b); exact H. pose proof (lb_ok b) as H. destruct (retourne_miroir b); exact H. Qed.
Notation lkP := (map kP (seq 0 nP)). Notation lkF := (map kF (seq 0 nF)). Notation lkY := (map kY (seq 0 nY)). Notation lkZ := (map kZ (seq 0 nZ)). Notation lkK := (map kK (seq 0 nK)).
Lemma lk_rvl L : map jk (List.rev (map rvj L)) = List.rev (map rk (map jk L)). Proof. rewrite map_rev,!map_map. reflexivity. Qed.
Lemma lk_mvl L : map jk (List.rev (map mvj L)) = List.rev (map jk L). Proof. rewrite map_rev,!map_map. reflexivity. Qed.
Lemma lk_lb b : map jk (lb b) = kb lkP lkF lkY lkZ lkK b.
Proof. destruct b; cbn [lb kb]; rewrite map_app; cbn [map]; rewrite ?lk_rvl,?lk_mvl; unfold LP,LF,LY,LZ,LK; rewrite !lk_suite; reflexivity. Qed.
Lemma lk_mot bs : forall m, map jk (mot m bs) = motk lkP lkF lkY lkZ lkK m bs.
Proof. induction bs as [|b r IH]; intro m; cbn [mot motk]; auto. rewrite map_app,IH. f_equal. destruct m; rewrite <- lk_lb; auto. rewrite !map_map. reflexivity. Qed.
(* ---- demi-tours entiers d'une liste ---- *)
Definition totn (L:list lienj) : Z := fold_right (fun a s => (jn a+s)%Z) 0%Z L.
Lemma totn_app a b : totn (a++b) = (totn a+totn b)%Z. Proof. induction a as [|x a IH]; cbn [app totn fold_right]. reflexivity. fold (totn (a++b)) (totn a). rewrite IH. lia. Qed.
Lemma totn_rep m T : totn (rep m T) = (Z.of_nat m*totn T)%Z. Proof. induction m as [|m IH]. reflexivity. unfold rep in *. cbn [repeat concat]. rewrite totn_app,IH. lia. Qed.
Lemma totn_rvj L : totn (List.rev (map rvj L)) = (-totn L)%Z. Proof. induction L as [|a r IH]. reflexivity. cbn [map List.rev]. rewrite totn_app,IH. cbn [totn fold_right rvj jn]. fold (totn r). lia. Qed.
Lemma totn_firstn L d : forall i, (i<length L)%nat -> totn (firstn (S i) L) = (totn (firstn i L)+jn (nth i L d))%Z.
Proof. induction L as [|a r IH]; intros i Hi. simpl in Hi. lia. destruct i as [|i]. cbn. lia. change (firstn (S (S i)) (a::r)) with (a::firstn (S i) r). change (firstn (S i) (a::r)) with (a::firstn i r). change (nth (S i) (a::r) d) with (nth i r d).
 assert (T: forall x l, totn (x::l) = (jn x+totn l)%Z) by reflexivity. rewrite !T,IH by (simpl in Hi; lia). lia. Qed.
Lemma Demis_totn L c : L<>[] -> Demis L c = totn L.
Proof. intro N. unfold Demis,Nm. assert (K: forall i, (i<=length L)%nat -> sommeZ (fun i => Nz L c (Z.of_nat i)) i = totn (firstn i L)). { induction i as [|i IH]; intro Hi. reflexivity. rewrite sommeZ_S,IH by lia. rewrite (totn_firstn L (d0 c)) by lia. f_equal. unfold Nz,BoucleJ.at_. rewrite rg_nat by (unfold BoucleJ.n; lia). reflexivity. }
 unfold BoucleJ.n. rewrite K by lia. now rewrite firstn_all. Qed.
Lemma tour_nul : totn (lb Tm) = 0%Z. Proof. cbn [lb]. rewrite totn_app,totn_rvj. lia. Qed.
Lemma tour_pal : List.rev (map rvj (lb Tm)) = lb Tm. Proof. cbn [lb]. apply palin. Qed.
(* ---- le chemin de liaison, m tours, arret, m tours, arret : il ne change ni le mot reduit ni les noms ---- *)
Lemma mot_app a : forall m b, mot m (a++b) = mot m a++mot (fin_m m a) b. Proof. induction a as [|x a IH]; intros m b; cbn [app mot fin_m]. reflexivity. now rewrite IH,app_assoc. Qed.
Lemma mot_tours m : mot false (repeat Tm m) = rep m (lb Tm) /\ fin_m false (repeat Tm m) = false.
Proof. induction m as [|m [I1 I2]]. split; reflexivity. cbn [repeat mot fin_m retourne_miroir xorb]. rewrite I1. split; [reflexivity|exact I2]. Qed.
Definition remplir (m:nat) (bs:list bloc) : list bloc := repeat Tm m++[Fr]++repeat Tm m++[Fr]++bs.
Lemma mot_remplir m bs : mot false (remplir m bs) = Lm (lb Tm) (lb Fr) (lb Fr++mot false bs) m.
Proof. unfold remplir,Lm. destruct (mot_tours m) as [a b]. assert (F: forall l, mot false (Fr::l) = lb Fr++mot false l) by reflexivity.
 rewrite mot_app,a,b. cbn [app]. rewrite F,mot_app,a,b,F. reflexivity. Qed.
Notation mk := (motk lkP lkF lkY lkZ lkK).
Variables (bl:nat->list bloc)(f:list nat)(ex:et3->list bloc).
Hypothesis H1 : forall a, lettre a -> rl (V kP kF kY kZ kK nP nF nY nZ nK bl a) (f++[a]++List.rev f).
Hypothesis H2 : forall a, lettre a -> fs (1,2,3)%nat (mk false (bl a)) = (2,1,3)%nat.
Hypothesis H3 : forall a, lettre a -> fin_m false (bl a) = true.
Hypothesis H4 : forall p, six p -> rl (lets (1,2,3)%nat (mk false (ex p))) (f++map (sg3 p) (List.rev f)).
Hypothesis H5 : forall p, six p -> fs (1,2,3)%nat (mk false (ex p)) = if paire p then p else ech p.
Hypothesis H6 : forall p, six p -> fin_m false (ex p) = negb (paire p).
Hypothesis H7 : forall m, rl (lets (1,2,3)%nat (mk false (remplir m []))) [] /\ fs (1,2,3)%nat (mk false (remplir m [])) = (1,2,3)%nat.
Hypothesis nP0 : (0<nP)%nat.
Hypothesis LAP : exists j1 z1 s1, 0<j1<=j0 /\ solch Z nx (fun l => jN (BoucleJ.at_ (lb Tm) c0 l) j1) z1 s1 /\ Theta (lb Tm) c0 j1 z1 s1<>0.
Theorem reseau_angle : forall u p, six p -> Nat.even (length u) = paire p -> (forall a, In a u -> lettre a) -> exists D:Z, forall y:R, exists (j:R) (q:mouvement) (P:R) (v:list nat) (tau:Z->R) (e:Z->nat), Rabs j<=j0 /\ mouvj j q /\ 0<P /\ releve q P y (sg3 p) /\ is_RInt (vang q) 0 P (3*y+IZR D*PI) /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (length v))%Z = tau l+P) /\ (forall l, type (e l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ e l = k) /\ (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\ (forall t, tau (-1)%Z<t<tau 0%Z -> sens q t<0) /\
 (forall l, e (l+Z.of_nat (length v))%Z = sg3 p (e l)) /\ (forall i, (i<length v)%nat -> e (Z.of_nat i) = nth i v 0%nat) /\ rl v (f++u++map (sg3 p) (List.rev f)).
Proof. intros u p S E H. destruct (tous kP kF kY kZ kK nP nF nY nZ nK bl H2 H3 u H false) as [e1 [e2 e3]]. cbn [s0 negb] in e1,e2,e3. rewrite E in e2,e3. set (mm := negb (paire p)) in *. assert (M: (if paire p then false else true) = mm) by (unfold mm; destruct (paire p); reflexivity). rewrite M in e2,e3.
 destruct (un_ex kP kF kY kZ kK nP nF nY nZ nK ex H5 H6 p mm S ltac:(unfold mm; apply negb_involutive)) as [x1 [x2 x3]].
 set (bs := flat_map bl u++ex p). assert (Fb: fin_m false bs = false) by (unfold bs; now rewrite fin_app,e3,x3).
 set (T0 := lb Tm). set (M0 := lb Fr). set (N1 := lb Fr++mot false bs).
 assert (cT: chemj tm j0 c0 T0 c0) by exact (lb_ok Tm). assert (cM: chemj tm j0 c0 M0 c0) by exact (lb_ok Fr). assert (cN: chemj tm j0 c0 N1 c0). { apply (chemj_app tm j0 _ _ c0). exact cM. pose proof (mot_ok bs false) as q. rewrite Fb in q. exact q. }
 assert (T00: T0<>[]). { unfold T0. cbn [lb]. intro z. apply app_eq_nil in z. destruct z as [z _]. unfold LP,suite in z. apply map_eq_nil in z. destruct nP; [lia|discriminate]. }
 assert (M00: M0<>[]). { unfold M0. cbn [lb]. intro z. apply app_eq_nil in z. destruct z as [_ z]. discriminate. }
 exists (totn M0+totn N1)%Z. intro y. destruct LAP as [j1 [z1 [s1 [Hj1 [HS1 Nz1]]]]]. fold T0 in HS1,Nz1. assert (a1: Rabs j1<=j0) by (rewrite Rabs_right; lra).
 destruct (renverse tm j0 T0 c0 cT T00 tour_pal j1 z1 s1 a1 HS1) as [z2 [s2 [HS2 An]]].
 destruct (tout_angle tm j0 T0 c0 cT T00 M0 N1 cM cN M00 j1 z1 s1 z2 s2 Hj1 HS1 HS2 An Nz1 y) as [m [j [z [s [Hj [HS HT]]]]]].
 set (L := Lm T0 M0 N1 m) in *. assert (CL: chemj tm j0 c0 L c0) by exact (Lm_chem tm j0 T0 c0 cT M0 N1 cM cN m). assert (L0: L<>[]) by exact (Lm_0 T0 M0 N1 M00 m). assert (Hj': Rabs j<=j0) by lra.
 assert (EL: L = mot false (remplir m bs)) by (symmetry; apply mot_remplir).
 assert (LKE: map jk L = mk false (remplir m bs)) by (rewrite EL; apply lk_mot).
 assert (RP: remplir m bs = remplir m []++bs) by (unfold remplir; rewrite <- !app_assoc; reflexivity).
 assert (FR: fin_m false (remplir m []) = false) by (unfold remplir; rewrite !fin_app; destruct (mot_tours m) as [_ q]; rewrite q; change (fin_m false [Fr]) with false; rewrite q; reflexivity).
 destruct (H7 m) as [h7 h7'].
 set (w0' := lets (1,2,3)%nat (mk false (remplir m []))) in *.
 assert (V1: lets (1,2,3)%nat (map jk L) = w0'++concat (map (V kP kF kY kZ kK nP nF nY nZ nK bl) u)++VE kP kF kY kZ kK nP nF nY nZ nK ex p). { rewrite LKE,RP,motk_app,lets_app,FR,h7'. fold w0'. f_equal. unfold bs. rewrite motk_app,lets_app,e1,e2,e3. now rewrite x1. }
 assert (V2: Sg L = p). { unfold Sg. rewrite LKE,RP,motk_app,fs_app,FR,h7'. unfold bs. rewrite motk_app,fs_app,e2,e3. exact x2. }
 destruct (fini_sens tm j0 t0m L c0 CL L0 j Hj' z s HS) as [q [P [tau [e [G1 [G2 [G3 [G3' [G4 [G5 [G6 [G7 [G8 [G8' [G9 G10]]]]]]]]]]]]]]]. rewrite HT in G3,G3'. rewrite V2 in G3,G9. rewrite V1 in G10.
 assert (LV: length L = length (w0'++concat (map (V kP kF kY kZ kK nP nF nY nZ nK bl) u)++VE kP kF kY kZ kK nP nF nY nZ nK ex p)) by (rewrite <- V1,lets_len,map_length; reflexivity). rewrite LV in G5,G9,G10.
 assert (DL: Demis L c0 = (totn M0+totn N1)%Z). { rewrite Demis_totn by exact L0. unfold L,Lm. rewrite !totn_app,totn_rep. assert (z0: totn T0 = 0%Z) by exact tour_nul. rewrite z0. lia. } rewrite DL in G3'.
 exists j,q,P,(w0'++concat (map (V kP kF kY kZ kK nP nF nY nZ nK bl) u)++VE kP kF kY kZ kK nP nF nY nZ nK ex p),tau,e. repeat (split; [assumption|]).
 assert (W0: rl (concat (map (V kP kF kY kZ kK nP nF nY nZ nK bl) u)++VE kP kF kY kZ kK nP nF nY nZ nK ex p) (f++u++map (sg3 p) (List.rev f))).
 { destruct u as [|b r]. cbn [map concat app]. exact (H4 p S). eapply rl_trans. exact (rl_app _ _ _ _ (rl_concat (V kP kF kY kZ kK nP nF nY nZ nK bl) f lettre H1 (b::r) ltac:(discriminate) H) (H4 p S)).
   rewrite <- !app_assoc. apply (rl_app f f _ _ (rl_fin f)). apply (rl_app (b::r) (b::r) _ _ (rl_fin _)). rewrite app_assoc. exact (rl_app _ _ _ _ (rl_revf f) (rl_fin _)). }
 exact (rl_app _ _ _ _ h7 W0). Qed.
End R.
