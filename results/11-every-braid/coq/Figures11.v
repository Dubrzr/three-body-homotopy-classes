(* Le reseau, avec un cinquieme bloc : une figure K qui quitte le manege, passe par un alignement symetrique et revient en ayant echange les trois corps. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 Boucle10 Reseau10 Tour10 Reduit10 Infini10 Reduit11 Tour11.
Import ListNotations. Open Scope R_scope.
Lemma rk2 k : rk (rk k) = k. Proof. destruct k as [|[|[|k]]]; reflexivity. Qed.
Inductive bloc := Tm | Fr | FY | FZ | FK.
Definition retourne_miroir (b:bloc) : bool := match b with Tm|Fr|FK => false | _ => true end.
Fixpoint fin_m (m:bool) (bs:list bloc) : bool := match bs with [] => m | b::r => fin_m (xorb m (retourne_miroir b)) r end.
Lemma fin_app a : forall m b, fin_m m (a++b) = fin_m (fin_m m a) b. Proof. induction a; intros; simpl; auto. Qed.
Section K.
Variables lP lF lY lZ lK : list nat.
Definition kb (b:bloc) : list nat := match b with Tm => lP++List.rev (map rk lP) | Fr => lF++3%nat::List.rev (map rk lF) | FY => lY++List.rev lY | FZ => lZ++List.rev lZ | FK => lK++List.rev (map rk lK) end.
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
Variables (kP kF kY kZ kK:nat->nat) (nP nF nY nZ nK:nat) (cP cF cY cZ cK:nat->v4->v4) (NP NF NY NZ NK:nat->v4->v4->R->i5->R) (NB:v4->v4->R->i5->R) (TP TF TY TZ TK:nat->R->R) (TB:R->R) (tm:R).
Hypothesis t0m : 0<tm.
Hypothesis MP : forall i, (i<nP)%nat -> maillon tm (kP i) (cP i) (cP (S i)) (NP i) (TP i).
Hypothesis MF : forall i, (i<nF)%nat -> maillon tm (kF i) (cF i) (cF (S i)) (NF i) (TF i).
Hypothesis ML : maillon tm 3 (cF nF) (rC (cF nF)) NB TB.
Hypothesis MY : forall i, (i<nY)%nat -> maillon tm (kY i) (cY i) (cY (S i)) (NY i) (TY i).
Hypothesis MZ : forall i, (i<nZ)%nat -> maillon tm (kZ i) (cZ i) (cZ (S i)) (NZ i) (TZ i).
Hypothesis MK : forall i, (i<nK)%nat -> maillon tm (kK i) (cK i) (cK (S i)) (NK i) (TK i).
Hypotheses (BF:cF O = cP O)(BY:cY O = cP O)(BZ:cZ O = cP O)(SB:rC (cP O) = cP O)(SA:rC (cP nP) = cP nP)(SY:mC (cY nY) = cY nY)(SZ:mC (cZ nZ) = cZ nZ)(BK:cK O = cP O)(SK:rC (cK nK) = cK nK).
Definition suite (k:nat->nat) (c:nat->v4->v4) (N:nat->v4->v4->R->i5->R) (T:nat->R->R) (n:nat) : list lien := map (fun i => Li (k i) (c i) (c (S i)) (N i) (T i)) (seq 0 n).
Lemma chem_suite k c N T n : (forall i, (i<n)%nat -> maillon tm (k i) (c i) (c (S i)) (N i) (T i)) -> chem tm (c O) (suite k c N T n) (c n).
Proof. induction n as [|n IH]; intro H. reflexivity. unfold suite. rewrite seq_S,map_app. apply (chem_app _ _ _ (c n)). apply IH. intros; apply H; lia. cbn [map chem lg ld]. split. unfold bonl. cbn [lk lg ld lN lT]. apply H. lia. split; reflexivity. Qed.
Lemma lk_suite k c N T n : map lk (suite k c N T n) = map k (seq 0 n). Proof. unfold suite. rewrite map_map. reflexivity. Qed.
Definition LP := suite kP cP NP TP nP. Definition LF := suite kF cF NF TF nF. Definition LY := suite kY cY NY TY nY. Definition LZ := suite kZ cZ NZ TZ nZ. Definition LK := suite kK cK NK TK nK.
Definition LB := Li 3 (cF nF) (rC (cF nF)) NB TB.
Definition lb (b:bloc) : list lien := match b with Tm => LP++List.rev (map rvl LP) | Fr => LF++LB::List.rev (map rvl LF) | FY => LY++List.rev (map mvl LY) | FZ => LZ++List.rev (map mvl LZ) | FK => LK++List.rev (map rvl LK) end.
Definition c0 := cP O.
Definition base (m:bool) := if m then mC c0 else c0.
Lemma lb_ok b : chem tm c0 (lb b) (base (retourne_miroir b)).
Proof. destruct b; cbn [lb retourne_miroir base]; unfold c0.
 - pose proof (chem_suite kP cP NP TP nP MP) as H. fold LP in H. apply (chem_app _ _ _ (cP nP)). exact H. pose proof (chem_rvl _ _ _ _ H) as E. rewrite SA,SB in E. exact E.
 - pose proof (chem_suite kF cF NF TF nF MF) as H. fold LF in H. pose proof (chem_rvl _ _ _ _ H) as E. rewrite BF in H,E. rewrite SB in E. apply (chem_app _ _ _ (cF nF)). exact H. cbn [chem lg ld LB]. split. exact ML. split. reflexivity. exact E.
 - pose proof (chem_suite kY cY NY TY nY MY) as H. fold LY in H. pose proof (chem_mvl _ _ _ _ H) as E. rewrite BY in H,E. rewrite SY in E. apply (chem_app _ _ _ (cY nY)). exact H. exact E.
 - pose proof (chem_suite kZ cZ NZ TZ nZ MZ) as H. fold LZ in H. pose proof (chem_mvl _ _ _ _ H) as E. rewrite BZ in H,E. rewrite SZ in E. apply (chem_app _ _ _ (cZ nZ)). exact H. exact E.
 - pose proof (chem_suite kK cK NK TK nK MK) as H. fold LK in H. pose proof (chem_rvl _ _ _ _ H) as E. rewrite BK in H,E. rewrite SK,SB in E. apply (chem_app _ _ _ (cK nK)). exact H. exact E. Qed.
Lemma base_m : rC (mC c0) = mC c0. Proof. rewrite <- mC_rC. unfold c0. now rewrite SB. Qed.
Lemma lb_mir b : chem tm (mC c0) (map avl (lb b)) (base (negb (retourne_miroir b))).
Proof. pose proof (chem_avl tm _ _ _ (lb_ok b)) as H. rewrite base_m in H. destruct (retourne_miroir b); cbn [base negb] in *. rewrite mC_mC in H. unfold c0 in *. now rewrite SB in H. now rewrite base_m in H. Qed.
Fixpoint mot (m:bool) (bs:list bloc) : list lien := match bs with [] => [] | b::r => (if m then map avl (lb b) else lb b)++mot (xorb m (retourne_miroir b)) r end.
Lemma mot_ok bs : forall m, chem tm (base m) (mot m bs) (base (fin_m m bs)).
Proof. induction bs as [|b r IH]; intro m; cbn [mot fin_m]. reflexivity. apply (chem_app _ _ _ (base (xorb m (retourne_miroir b)))); [|apply IH]. destruct m; cbn [xorb]. pose proof (lb_mir b) as H. destruct (retourne_miroir b); exact H. pose proof (lb_ok b) as H. destruct (retourne_miroir b); exact H. Qed.
Notation lkP := (map kP (seq 0 nP)). Notation lkF := (map kF (seq 0 nF)). Notation lkY := (map kY (seq 0 nY)). Notation lkZ := (map kZ (seq 0 nZ)). Notation lkK := (map kK (seq 0 nK)).
Lemma lk_rvl L : map lk (List.rev (map rvl L)) = List.rev (map rk (map lk L)). Proof. rewrite map_rev,!map_map. reflexivity. Qed.
Lemma lk_mvl L : map lk (List.rev (map mvl L)) = List.rev (map lk L). Proof. rewrite map_rev,!map_map. reflexivity. Qed.
Lemma lk_lb b : map lk (lb b) = kb lkP lkF lkY lkZ lkK b.
Proof. destruct b; cbn [lb kb]; rewrite map_app; cbn [map]; rewrite ?lk_rvl,?lk_mvl; unfold LP,LF,LY,LZ,LK; rewrite !lk_suite; reflexivity. Qed.
Lemma lk_mot bs : forall m, map lk (mot m bs) = motk lkP lkF lkY lkZ lkK m bs.
Proof. induction bs as [|b r IH]; intro m; cbn [mot motk]; auto. rewrite map_app,IH. f_equal. destruct m; rewrite <- lk_lb; auto. rewrite !map_map. reflexivity. Qed.
(* une lettre, un enchainement de blocs qui l'ecrit *)
Variables (bl:nat->list bloc)(f:list nat).
Definition V (a:nat) : list nat := lets (1,2,3)%nat (motk lkP lkF lkY lkZ lkK false (bl a)).
Definition lettre (a:nat) := a = 1%nat \/ a = 2%nat \/ a = 3%nat.
Hypothesis H1 : forall a, lettre a -> rl (V a) (f++[a]++List.rev f).
Hypothesis H2 : forall a, lettre a -> fs (1,2,3)%nat (motk lkP lkF lkY lkZ lkK false (bl a)) = (2,1,3)%nat.
Hypothesis H3 : forall a, lettre a -> fin_m false (bl a) = true.
Definition s0 (m:bool) : et3 := if m then (2,1,3)%nat else (1,2,3)%nat.
Lemma un a m : lettre a -> lets (s0 m) (motk lkP lkF lkY lkZ lkK m (bl a)) = V a /\ fs (s0 m) (motk lkP lkF lkY lkZ lkK m (bl a)) = s0 (negb m) /\ fin_m m (bl a) = negb m.
Proof. intro Ha. destruct m; cbn [negb s0]. - pose proof (motk_neg lkP lkF lkY lkZ lkK (bl a) false) as E. cbn [negb] in E. rewrite E. change (2,1,3)%nat with (ech (1,2,3)%nat) at 1 2. destruct (lets_rk (motk lkP lkF lkY lkZ lkK false (bl a)) (1,2,3)%nat) as [e1 e2]. rewrite e1,e2,H2 by auto. split; [reflexivity|]. split; [reflexivity|].
   pose proof (H3 a Ha) as q. assert (G: forall bs m, fin_m (negb m) bs = negb (fin_m m bs)) by (clear; induction bs as [|b r IH]; intro m; cbn [fin_m]; auto; rewrite <- IH; f_equal; destruct m,(retourne_miroir b); reflexivity). change true with (negb false) at 1. rewrite G,q. reflexivity.
 - split; [reflexivity|]. split; [now apply H2|now apply H3]. Qed.
Lemma tous u : (forall a, In a u -> lettre a) -> forall m, lets (s0 m) (motk lkP lkF lkY lkZ lkK m (flat_map bl u)) = concat (map V u) /\ fs (s0 m) (motk lkP lkF lkY lkZ lkK m (flat_map bl u)) = s0 (if Nat.even (length u) then m else negb m) /\ fin_m m (flat_map bl u) = if Nat.even (length u) then m else negb m.
Proof. induction u as [|a r IH]; intros H m; cbn [flat_map map concat length]. cbn. auto. destruct (un a m (H a ltac:(now left))) as [a1 [a2 a3]]. destruct (IH ltac:(intros x Hx; apply H; now right) (negb m)) as [b1 [b2 b3]].
 rewrite motk_app,lets_app,fs_app,fin_app,a1,a2,a3,b1,b2,b3. rewrite Nat.even_succ,<- Nat.negb_even. rewrite negb_involutive. destruct (Nat.even (length r)); cbn [negb]; auto. Qed.

(* ---- echanges de places ---- *)
(* une permutation des corps : le triplet des images de 1, 2, 3 *)
Definition ident : et3 := (1,2,3)%nat.
Definition paire (p:et3) : bool := match p with (1,2,3)%nat | (2,3,1)%nat | (3,1,2)%nat => true | _ => false end.
Variable ex:et3->list bloc.
Hypothesis H4 : forall p, six p -> rl (lets (1,2,3)%nat (motk lkP lkF lkY lkZ lkK false (ex p))) (f++map (sg3 p) (List.rev f)).
Hypothesis H5 : forall p, six p -> fs (1,2,3)%nat (motk lkP lkF lkY lkZ lkK false (ex p)) = if paire p then p else ech p.
Hypothesis H6 : forall p, six p -> fin_m false (ex p) = negb (paire p).
Definition VE (p:et3) := lets (1,2,3)%nat (motk lkP lkF lkY lkZ lkK false (ex p)).
Lemma ech_ech p : ech (ech p) = p. Proof. destruct p as [[a b] c]. reflexivity. Qed.
Lemma un_ex p m : six p -> negb m = paire p -> lets (s0 m) (motk lkP lkF lkY lkZ lkK m (ex p)) = VE p /\ fs (s0 m) (motk lkP lkF lkY lkZ lkK m (ex p)) = p /\ fin_m m (ex p) = false.
Proof. intros S E. pose proof (H5 p S) as h5. pose proof (H6 p S) as h6. destruct m; cbn [negb s0] in *; rewrite <- E in h5,h6; cbn [negb] in h6.
 - pose proof (motk_neg lkP lkF lkY lkZ lkK (ex p) false) as N. cbn [negb] in N. rewrite N. change (2,1,3)%nat with (ech (1,2,3)%nat). destruct (lets_rk (motk lkP lkF lkY lkZ lkK false (ex p)) (1,2,3)%nat) as [e1 e2]. rewrite e1,e2,h5,ech_ech. split; [reflexivity|]. split; [reflexivity|].
   assert (G: forall bs m, fin_m (negb m) bs = negb (fin_m m bs)) by (clear; induction bs as [|b r IH]; intro m; cbn [fin_m]; auto; rewrite <- IH; f_equal; destruct m,(retourne_miroir b); reflexivity). change true with (negb false) at 1. rewrite G,h6. reflexivity.
 - auto. Qed.
Hypothesis Hf : f<>[].
(* toute suite u, suivie de n'importe quel echange de places p de la bonne parite *)
Theorem reseau_perm : forall u p, six p -> Nat.even (length u) = paire p -> (forall a, In a u -> lettre a) -> exists (q:mouvement) (P a:R) (v:list nat) (tau:Z->R) (e:Z->nat), solution_globale 1 1 1 q /\ 0<P /\ releve q P a (sg3 p) /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (length v))%Z = tau l+P) /\ (forall l, type (e l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ e l = k) /\ (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\
 (forall l, e (l+Z.of_nat (length v))%Z = sg3 p (e l)) /\ (forall i, (i<length v)%nat -> e (Z.of_nat i) = nth i v 0%nat) /\ se_reduit_p (sg3 p) v u.
Proof. intros u p S E H. destruct (tous u H false) as [e1 [e2 e3]]. cbn [s0 negb] in e1,e2,e3. rewrite E in e2,e3. set (m := negb (paire p)) in *. assert (M: (if paire p then false else true) = m) by (unfold m; destruct (paire p); reflexivity). rewrite M in e2,e3.
 destruct (un_ex p m S ltac:(unfold m; apply negb_involutive)) as [x1 [x2 x3]].
 set (bs := flat_map bl u++ex p). set (L := mot false bs).
 assert (C: chem tm c0 L c0). { pose proof (mot_ok bs false) as q. unfold bs in q. rewrite fin_app,e3,x3 in q. exact q. }
 assert (LKE: map lk L = motk lkP lkF lkY lkZ lkK false bs) by apply lk_mot.
 assert (V1: lets (1,2,3)%nat (map lk L) = concat (map V u)++VE p). { rewrite LKE. unfold bs. rewrite motk_app,lets_app,e1,e2,e3. now rewrite x1. }
 assert (V2: fs (1,2,3)%nat (map lk L) = p). { rewrite LKE. unfold bs. rewrite motk_app,fs_app,e2,e3. exact x2. }
 assert (L0: L<>[]). { intro Z0. rewrite Z0 in V1. cbn [map lets] in V1. symmetry in V1. apply app_eq_nil in V1. destruct V1 as [_ V1]. pose proof (H4 p S) as q. fold (VE p) in q. rewrite V1 in q. apply rl_nil,app_eq_nil in q. destruct q as [q _]. exact (Hf q). }
 pose proof (boucle_perm tm L c0 t0m C L0) as BP. cbv zeta in BP. rewrite V1,V2 in BP. destruct BP as [q [P [a [tau [e [G1 [G2 [G3 [G4 [G5 [G6 [G7 [G8 [G9 G10]]]]]]]]]]]]]].
 exists q,P,a,(concat (map V u)++VE p),tau,e. repeat (split; [assumption|]).
 assert (W: rl (concat (map V u)++VE p) (f++u++map (sg3 p) (List.rev f))).
 { destruct u as [|b r]. cbn [map concat app]. exact (H4 p S). eapply rl_trans. exact (rl_app _ _ _ _ (rl_concat V f lettre H1 (b::r) ltac:(discriminate) H) (H4 p S)).
   rewrite <- !app_assoc. apply (rl_app f f _ _ (rl_fin f)). apply (rl_app (b::r) (b::r) _ _ (rl_fin _)). rewrite app_assoc. exact (rl_app _ _ _ _ (rl_revf f) (rl_fin _)). }
 eapply srp_trans. exact (rl_srp _ _ _ W). apply srp_conj. Qed.
End R.
