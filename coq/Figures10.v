(* Le reseau : quatre blocs de vols (un tour de manege, le passage par l'arret, deux figures en miroir), et leurs enchainements. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 Boucle10 Reseau10 Tour10 Reduit10 Infini10.
Import ListNotations. Open Scope R_scope.
Lemma rk2 k : rk (rk k) = k. Proof. destruct k as [|[|[|k]]]; reflexivity. Qed.
Inductive bloc := Tm | Fr | FY | FZ.
Definition retourne_miroir (b:bloc) : bool := match b with Tm|Fr => false | _ => true end.
Fixpoint fin_m (m:bool) (bs:list bloc) : bool := match bs with [] => m | b::r => fin_m (xorb m (retourne_miroir b)) r end.
Lemma fin_app a : forall m b, fin_m m (a++b) = fin_m (fin_m m a) b. Proof. induction a; intros; simpl; auto. Qed.
Section K.
Variables lP lF lY lZ : list nat.
Definition kb (b:bloc) : list nat := match b with Tm => lP++List.rev (map rk lP) | Fr => lF++3%nat::List.rev (map rk lF) | FY => lY++List.rev lY | FZ => lZ++List.rev lZ end.
Fixpoint motk (m:bool) (bs:list bloc) : list nat := match bs with [] => [] | b::r => (if m then map rk (kb b) else kb b)++motk (xorb m (retourne_miroir b)) r end.
Lemma motk_app a : forall m b, motk m (a++b) = motk m a++motk (fin_m m a) b. Proof. induction a as [|x a IH]; intros; simpl; auto. now rewrite IH,app_assoc. Qed.
Lemma motk_neg bs : forall m, motk (negb m) bs = map rk (motk m bs).
Proof. induction bs as [|b r IH]; intro m; cbn [motk]; auto. rewrite map_app. f_equal. destruct m; cbn [negb]; auto. rewrite map_map. symmetry. rewrite <- (map_id (kb b)) at 2. apply map_ext. apply rk2.
 rewrite <- IH. f_equal. destruct m,(retourne_miroir b); reflexivity. Qed.
End K.
Definition ech (s:et3) : et3 := let '(a,b,c) := s in (b,a,c).
Lemma pas6_rk s k : pas6 (ech s) (rk k) = ech (pas6 s k). Proof. destruct s as [[a b] c]. destruct k as [|[|[|[|k]]]]; reflexivity. Qed.
Lemma lets_rk ks : forall s, lets (ech s) (map rk ks) = lets s ks /\ fs (ech s) (map rk ks) = ech (fs s ks).
Proof. induction ks as [|k r IH]; intro s; cbn [map lets fs]. auto. rewrite pas6_rk. destruct (IH (pas6 s k)) as [a b]. rewrite a,b. split; auto. f_equal. destruct (pas6 s k) as [[x y] z]. reflexivity. Qed.
Section R.
Variables (kP kF kY kZ:nat->nat) (nP nF nY nZ:nat) (cP cF cY cZ:nat->v4->v4) (NP NF NY NZ:nat->v4->v4->R->i5->R) (NB:v4->v4->R->i5->R) (TP TF TY TZ:nat->R->R) (TB:R->R) (tm:R).
Hypothesis t0m : 0<tm.
Hypothesis MP : forall i, (i<nP)%nat -> maillon tm (kP i) (cP i) (cP (S i)) (NP i) (TP i).
Hypothesis MF : forall i, (i<nF)%nat -> maillon tm (kF i) (cF i) (cF (S i)) (NF i) (TF i).
Hypothesis ML : maillon tm 3 (cF nF) (rC (cF nF)) NB TB.
Hypothesis MY : forall i, (i<nY)%nat -> maillon tm (kY i) (cY i) (cY (S i)) (NY i) (TY i).
Hypothesis MZ : forall i, (i<nZ)%nat -> maillon tm (kZ i) (cZ i) (cZ (S i)) (NZ i) (TZ i).
Hypotheses (BF:cF O = cP O)(BY:cY O = cP O)(BZ:cZ O = cP O)(SB:rC (cP O) = cP O)(SA:rC (cP nP) = cP nP)(SY:mC (cY nY) = cY nY)(SZ:mC (cZ nZ) = cZ nZ).
Definition suite (k:nat->nat) (c:nat->v4->v4) (N:nat->v4->v4->R->i5->R) (T:nat->R->R) (n:nat) : list lien := map (fun i => Li (k i) (c i) (c (S i)) (N i) (T i)) (seq 0 n).
Lemma chem_suite k c N T n : (forall i, (i<n)%nat -> maillon tm (k i) (c i) (c (S i)) (N i) (T i)) -> chem tm (c O) (suite k c N T n) (c n).
Proof. induction n as [|n IH]; intro H. reflexivity. unfold suite. rewrite seq_S,map_app. apply (chem_app _ _ _ (c n)). apply IH. intros; apply H; lia. cbn [map chem lg ld]. split. unfold bonl. cbn [lk lg ld lN lT]. apply H. lia. split; reflexivity. Qed.
Lemma lk_suite k c N T n : map lk (suite k c N T n) = map k (seq 0 n). Proof. unfold suite. rewrite map_map. reflexivity. Qed.
Definition LP := suite kP cP NP TP nP. Definition LF := suite kF cF NF TF nF. Definition LY := suite kY cY NY TY nY. Definition LZ := suite kZ cZ NZ TZ nZ.
Definition LB := Li 3 (cF nF) (rC (cF nF)) NB TB.
Definition lb (b:bloc) : list lien := match b with Tm => LP++List.rev (map rvl LP) | Fr => LF++LB::List.rev (map rvl LF) | FY => LY++List.rev (map mvl LY) | FZ => LZ++List.rev (map mvl LZ) end.
Definition c0 := cP O.
Definition base (m:bool) := if m then mC c0 else c0.
Lemma lb_ok b : chem tm c0 (lb b) (base (retourne_miroir b)).
Proof. destruct b; cbn [lb retourne_miroir base]; unfold c0.
 - pose proof (chem_suite kP cP NP TP nP MP) as H. fold LP in H. apply (chem_app _ _ _ (cP nP)). exact H. pose proof (chem_rvl _ _ _ _ H) as E. rewrite SA,SB in E. exact E.
 - pose proof (chem_suite kF cF NF TF nF MF) as H. fold LF in H. pose proof (chem_rvl _ _ _ _ H) as E. rewrite BF in H,E. rewrite SB in E. apply (chem_app _ _ _ (cF nF)). exact H. cbn [chem lg ld LB]. split. exact ML. split. reflexivity. exact E.
 - pose proof (chem_suite kY cY NY TY nY MY) as H. fold LY in H. pose proof (chem_mvl _ _ _ _ H) as E. rewrite BY in H,E. rewrite SY in E. apply (chem_app _ _ _ (cY nY)). exact H. exact E.
 - pose proof (chem_suite kZ cZ NZ TZ nZ MZ) as H. fold LZ in H. pose proof (chem_mvl _ _ _ _ H) as E. rewrite BZ in H,E. rewrite SZ in E. apply (chem_app _ _ _ (cZ nZ)). exact H. exact E. Qed.
Lemma base_m : rC (mC c0) = mC c0. Proof. rewrite <- mC_rC. unfold c0. now rewrite SB. Qed.
Lemma lb_mir b : chem tm (mC c0) (map avl (lb b)) (base (negb (retourne_miroir b))).
Proof. pose proof (chem_avl tm _ _ _ (lb_ok b)) as H. rewrite base_m in H. destruct (retourne_miroir b); cbn [base negb] in *. rewrite mC_mC in H. unfold c0 in *. now rewrite SB in H. now rewrite base_m in H. Qed.
Fixpoint mot (m:bool) (bs:list bloc) : list lien := match bs with [] => [] | b::r => (if m then map avl (lb b) else lb b)++mot (xorb m (retourne_miroir b)) r end.
Lemma mot_ok bs : forall m, chem tm (base m) (mot m bs) (base (fin_m m bs)).
Proof. induction bs as [|b r IH]; intro m; cbn [mot fin_m]. reflexivity. apply (chem_app _ _ _ (base (xorb m (retourne_miroir b)))); [|apply IH]. destruct m; cbn [xorb]. pose proof (lb_mir b) as H. destruct (retourne_miroir b); exact H. pose proof (lb_ok b) as H. destruct (retourne_miroir b); exact H. Qed.
Notation lkP := (map kP (seq 0 nP)). Notation lkF := (map kF (seq 0 nF)). Notation lkY := (map kY (seq 0 nY)). Notation lkZ := (map kZ (seq 0 nZ)).
Lemma lk_rvl L : map lk (List.rev (map rvl L)) = List.rev (map rk (map lk L)). Proof. rewrite map_rev,!map_map. reflexivity. Qed.
Lemma lk_mvl L : map lk (List.rev (map mvl L)) = List.rev (map lk L). Proof. rewrite map_rev,!map_map. reflexivity. Qed.
Lemma lk_lb b : map lk (lb b) = kb lkP lkF lkY lkZ b.
Proof. destruct b; cbn [lb kb]; rewrite map_app; cbn [map]; rewrite ?lk_rvl,?lk_mvl; unfold LP,LF,LY,LZ; rewrite !lk_suite; reflexivity. Qed.
Lemma lk_mot bs : forall m, map lk (mot m bs) = motk lkP lkF lkY lkZ m bs.
Proof. induction bs as [|b r IH]; intro m; cbn [mot motk]; auto. rewrite map_app,IH. f_equal. destruct m; rewrite <- lk_lb; auto. rewrite !map_map. reflexivity. Qed.
(* une lettre, un enchainement de blocs qui l'ecrit *)
Variables (bl:nat->list bloc)(f:list nat).
Definition V (a:nat) : list nat := lets (1,2,3)%nat (motk lkP lkF lkY lkZ false (bl a)).
Definition lettre (a:nat) := a = 1%nat \/ a = 2%nat \/ a = 3%nat.
Hypothesis H1 : forall a, lettre a -> rl (V a) (f++[a]++List.rev f).
Hypothesis H2 : forall a, lettre a -> fs (1,2,3)%nat (motk lkP lkF lkY lkZ false (bl a)) = (2,1,3)%nat.
Hypothesis H3 : forall a, lettre a -> fin_m false (bl a) = true.
Definition s0 (m:bool) : et3 := if m then (2,1,3)%nat else (1,2,3)%nat.
Lemma un a m : lettre a -> lets (s0 m) (motk lkP lkF lkY lkZ m (bl a)) = V a /\ fs (s0 m) (motk lkP lkF lkY lkZ m (bl a)) = s0 (negb m) /\ fin_m m (bl a) = negb m.
Proof. intro Ha. destruct m; cbn [negb s0]. - pose proof (motk_neg lkP lkF lkY lkZ (bl a) false) as E. cbn [negb] in E. rewrite E. change (2,1,3)%nat with (ech (1,2,3)%nat) at 1 2. destruct (lets_rk (motk lkP lkF lkY lkZ false (bl a)) (1,2,3)%nat) as [e1 e2]. rewrite e1,e2,H2 by auto. split; [reflexivity|]. split; [reflexivity|].
   pose proof (H3 a Ha) as q. assert (G: forall bs m, fin_m (negb m) bs = negb (fin_m m bs)) by (clear; induction bs as [|b r IH]; intro m; cbn [fin_m]; auto; rewrite <- IH; f_equal; destruct m,(retourne_miroir b); reflexivity). change true with (negb false) at 1. rewrite G,q. reflexivity.
 - split; [reflexivity|]. split; [now apply H2|now apply H3]. Qed.
Lemma tous u : (forall a, In a u -> lettre a) -> forall m, lets (s0 m) (motk lkP lkF lkY lkZ m (flat_map bl u)) = concat (map V u) /\ fs (s0 m) (motk lkP lkF lkY lkZ m (flat_map bl u)) = s0 (if Nat.even (length u) then m else negb m) /\ fin_m m (flat_map bl u) = if Nat.even (length u) then m else negb m.
Proof. induction u as [|a r IH]; intros H m; cbn [flat_map map concat length]. cbn. auto. destruct (un a m (H a ltac:(now left))) as [a1 [a2 a3]]. destruct (IH ltac:(intros x Hx; apply H; now right) (negb m)) as [b1 [b2 b3]].
 rewrite motk_app,lets_app,fs_app,fin_app,a1,a2,a3,b1,b2,b3. rewrite Nat.even_succ,<- Nat.negb_even. rewrite negb_involutive. destruct (Nat.even (length r)); cbn [negb]; auto. Qed.
Theorem reseau : forall u, u<>[] -> Nat.even (length u) = true -> (forall a, In a u -> lettre a) -> exists (q:mouvement) (P a:R) (v:list nat) (tau:Z->R), solution_globale 1 1 1 q /\ 0<P /\ tourne q P a /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (length v))%Z = tau l+P) /\ (forall l, type (sig v l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ sig v l = k) /\ (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\ se_reduit v u.
Proof. intros u N E H. destruct (tous u H false) as [e1 [e2 e3]]. rewrite E in e2,e3. cbn [s0] in e1,e2. set (L := mot false (flat_map bl u)).
 assert (C: chem tm c0 L c0). { pose proof (mot_ok (flat_map bl u) false) as q. rewrite e3 in q. exact q. }
 assert (LK: map lk L = motk lkP lkF lkY lkZ false (flat_map bl u)) by apply lk_mot.
 assert (L0: L<>[]). { intro Z0. rewrite Z0 in LK. cbn [map] in LK. rewrite <- LK in e1. cbn [lets] in e1. destruct u as [|a r]; [congruence|]. cbn [map concat] in e1. symmetry in e1. apply app_eq_nil in e1. destruct e1 as [e1 _]. pose proof (H1 a (H a ltac:(now left))) as q. rewrite e1 in q. apply rl_nil,app_eq_nil in q. destruct q as [_ q]. discriminate. }
 destruct (boucle tm L c0 t0m C L0 ltac:(rewrite LK; exact e2)) as [q [P [a [tau [G1 [G2 [G3 G4]]]]]]]. rewrite LK,e1 in G4. cbv zeta in G4. destruct G4 as [G4 [G5 [G6 [G7 G8]]]].
 exists q,P,a,(concat (map V u)),tau. repeat (split; [assumption|]). apply (se_reduit_concat V f lettre H1); auto. Qed.
(* la meme chose pour une suite infinie dans les deux sens : entre les reperes k i et k (i+n), les alignements se reduisent en f u_i ... u_(i+n-1) f^-1, avec le meme f pour toutes les suites *)
Theorem reseau_infini : forall u:Z->nat, (forall i, lettre (u i)) -> exists (q:mouvement) (tau:Z->R) (e:Z->nat) (k:Z->Z), solution_globale 1 1 1 q /\ (forall l, tau l+tm<=tau (l+1)%Z) /\ (forall l, type (e l) q (tau l)) /\ (forall t j, type j q t -> exists l, tau l = t /\ e l = j) /\
 (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\ (forall i, k i<k (i+1))%Z /\ forall i n, (0<n)%nat -> rl (tranche e (k i) (Z.to_nat (k (i+Z.of_nat n)%Z-k i))) (f++tranche u i n++List.rev f).
Proof. intros u H. set (B := fun i => mot (Z.odd i) (bl (u i))). assert (OD: forall i, Z.odd (i+1) = negb (Z.odd i)) by (intro i; rewrite Z.odd_add; destruct (Z.odd i); reflexivity).
 assert (HB: forall i, chem tm (base (Z.odd i)) (B i) (base (Z.odd (i+1)))). { intro i. unfold B. pose proof (mot_ok (bl (u i)) (Z.odd i)) as q. destruct (un (u i) (Z.odd i) (H i)) as [_ [_ e]]. rewrite e in q. rewrite OD. exact q. }
 assert (Hs: forall i, lets (s0 (Z.odd i)) (map lk (B i)) = V (u i) /\ fs (s0 (Z.odd i)) (map lk (B i)) = s0 (Z.odd (i+1))). { intro i. unfold B. rewrite lk_mot,OD. destruct (un (u i) (Z.odd i) (H i)) as [e1 [e2 _]]. auto. }
 assert (NB_: forall i, B i<>[]). { intros i E. destruct (Hs i) as [e _]. rewrite E in e. cbn [map lets] in e. pose proof (H1 (u i) (H i)) as q. rewrite <- e in q. apply rl_nil,app_eq_nil in q. destruct q as [_ q]. discriminate. }
 destruct (infini tm B (fun i => base (Z.odd i)) (fun i => s0 (Z.odd i)) (fun i => V (u i)) t0m HB NB_ Hs eq_refl) as [q [tau [e [k [G1 [G2 [G3 [G4 [G5 [G6 G7]]]]]]]]]].
 exists q,tau,e,k. repeat (split; [assumption|]). intros i n Hn. rewrite G7. replace (map (fun i => V (u i)) (map (fun j => (i+Z.of_nat j)%Z) (seq 0 n))) with (map V (tranche u i n)) by (unfold tranche; rewrite !map_map; reflexivity). apply (rl_concat V f lettre H1).
 intro E. apply (f_equal (@length _)) in E. unfold tranche in E. rewrite map_length,seq_length in E. cbn in E. lia. intros a Ha. unfold tranche in Ha. apply in_map_iff in Ha. destruct Ha as [j [<- _]]. apply H. Qed.
End R.
