(* Des tours de manege intercales : l'angle total grandit comme leur nombre. Renverser une boucle change le signe de l'angle. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Bouts Sym Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 Reseau10 EtatJ Proche AngleJ TourJ VolJ MaillonJ ChaineJ BoucleJ ContJ.
Import ListNotations. Open Scope R_scope.
Lemma sommeR_app f a b : sommeR f (a+b) = sommeR f a+sommeR (fun i => f (a+i)%nat) b.
Proof. induction b as [|b IH]. rewrite Nat.add_0_r. unfold sommeR at 3; simpl. ring. rewrite Nat.add_succ_r,!sommeR_S,IH. ring. Qed.
Lemma sommeR_b f K n : (forall i, (i<n)%nat -> Rabs (f i)<=K) -> Rabs (sommeR f n)<=INR n*K.
Proof. intro H. pose proof (somme_proche f (fun _ => 0) K n) as q. replace (sommeR (fun _ => 0) n) with 0 in q. rewrite Rminus_0_r in q. apply q. intros i Hi. rewrite Rminus_0_r. now apply H. clear. induction n as [|n IH]. reflexivity. rewrite sommeR_S,<- IH. ring. Qed.
Lemma sommeR_rev n : forall f, sommeR (fun i => f (n-1-i)%nat) n = sommeR f n.
Proof. induction n as [|n IH]; intro f. reflexivity. rewrite (sommeR_S f n). replace (S n) with (1+n)%nat by lia. rewrite sommeR_app. cbv beta. replace (sommeR (fun i => f (1+n-1-i)%nat) 1) with (f n). 2:{ unfold sommeR; simpl. rewrite Nat.sub_0_r,Nat.sub_0_r. ring. }
 rewrite (sommeR_ext _ (fun i => f (n-1-i)%nat)). 2:{ intros i Hi. f_equal. lia. } rewrite IH. ring. Qed.
Lemma sommeR_opp f n : sommeR (fun i => -f i) n = -sommeR f n. Proof. induction n as [|n IH]. unfold sommeR; simpl; ring. rewrite !sommeR_S,IH. ring. Qed.
(* deux sommes dont les termes sont voisins, sauf pres des deux bouts *)
Lemma bloc_proche f g e K R N : 0<=e -> 0<=K -> (forall i, (i<N)%nat -> Rabs (f i-g i)<=K) -> (forall i, (R<=i)%nat -> (i+R<N)%nat -> Rabs (f i-g i)<=e) -> Rabs (sommeR f N-sommeR g N)<=INR N*e+2*INR R*K.
Proof. intros e0 K0 H1 H2. pose proof (pos_INR N) as pN. pose proof (pos_INR R) as pR. destruct (le_lt_dec (2*R) N) as [L|L].
 - replace N with (R+((N-2*R)+R))%nat at 1 2 by lia. rewrite !sommeR_app. set (M := (N-2*R)%nat). cbv beta.
   pose proof (somme_proche f g K R ltac:(intros; apply H1; lia)) as a. pose proof (somme_proche (fun i => f (R+i)%nat) (fun i => g (R+i)%nat) e M ltac:(intros; cbv beta; apply H2; unfold M in *; lia)) as b. pose proof (somme_proche (fun i => f (R+(M+i))%nat) (fun i => g (R+(M+i))%nat) K R ltac:(intros; cbv beta; apply H1; unfold M in *; lia)) as d.
   assert (MN: INR M*e<=INR N*e) by (apply Rmult_le_compat_r; [exact e0|apply le_INR; unfold M; lia]).
   match goal with |- Rabs (?x1+(?x2+?x3)-(?y1+(?y2+?y3)))<=_ => replace (x1+(x2+x3)-(y1+(y2+y3))) with ((x1-y1)+(x2-y2)+(x3-y3)) by ring; eapply Rle_trans; [apply Rabs_triang|]; pose proof (Rabs_triang (x1-y1) (x2-y2)) end. lra.
 - eapply Rle_trans. apply (somme_proche f g K N H1). assert (INR N*K<=2*INR R*K). { apply Rmult_le_compat_r; auto. replace (2*INR R) with (INR (2*R)) by (rewrite mult_INR; simpl; ring). apply le_INR. lia. } assert (0<=INR N*e) by now apply Rmult_le_pos. lra. Qed.
Definition rep (m:nat) (T:list lienj) : list lienj := concat (repeat T m).
Lemma rep_len m T : length (rep m T) = (m*length T)%nat. Proof. induction m as [|m IH]. reflexivity. unfold rep in *. cbn [repeat concat]. rewrite app_length,IH. lia. Qed.
Lemma rep_nth d T : T<>[] -> forall m p, (p<m*length T)%nat -> nth p (rep m T) d = nth (p mod length T) T d.
Proof. intro N. assert (n1: (0<length T)%nat) by (destruct T; [congruence|simpl; lia]). induction m as [|m IH]; intros p Hp. simpl in Hp. lia. unfold rep in *. cbn [repeat concat]. destruct (lt_dec p (length T)) as [L|L].
 - rewrite app_nth1 by auto. now rewrite Nat.mod_small. - rewrite app_nth2 by lia. rewrite IH by lia. f_equal. replace p with ((p-length T)+1*length T)%nat at 2 by lia. now rewrite Nat.mod_add by lia. Qed.
Lemma rep_chem tm j0 c T m : chemj tm j0 c T c -> chemj tm j0 c (rep m T) c. Proof. intro H. induction m as [|m IH]. reflexivity. unfold rep in *. cbn [repeat concat]. now apply (chemj_app tm j0 _ _ c). Qed.
Section P.
Variables (tm j0:R)(T0:list lienj)(c:v4->v4). Hypotheses (HT:chemj tm j0 c T0 c)(T00:T0<>[]).
Notation nT := (length T0).
Notation SolL L j := (solch Z nx (fun l => jN (BoucleJ.at_ L c l) j)).
Lemma nT0 : (0<nT)%nat. Proof. destruct T0; [congruence|simpl; lia]. Qed.
Lemma sommeR_per (f:nat->R) : (forall i, f (i+nT)%nat = f i) -> forall m, sommeR f (m*nT) = INR m*sommeR f nT.
Proof. intros H m. induction m as [|m IH]. unfold sommeR; simpl. ring. replace (S m*nT)%nat with (m*nT+nT)%nat by lia. rewrite sommeR_app,IH,S_INR. rewrite (sommeR_ext (fun i => f (m*nT+i)%nat) f). ring. intros i _. clear IH. induction m as [|m IH]. reflexivity. replace (S m*nT+i)%nat with (m*nT+i+nT)%nat by lia. now rewrite H. Qed.
(* un bloc de m tours place a l'indice b d'une boucle L *)
Lemma bloc_tours j zT sT : Rabs j<=j0 -> SolL T0 j zT sT -> forall e, 0<e -> exists R, forall L m b z s, chemj tm j0 c L c -> L<>[] -> SolL L j z s -> (b+m*nT<=length L)%nat -> (forall p, (p<m*nT)%nat -> nth (b+p) L (d0 c) = nth p (rep m T0) (d0 c)) ->
 Rabs (sommeR (fun i => Az L c j z s (Z.of_nat (b+i))) (m*nT)-INR m*Theta T0 c j zT sT)<=INR (m*nT)*e+2*INR R*(4*PI).
Proof. intros Hj HS e He. pose proof HS as [hz hs hf]. pose proof PI_RGT_0 as PP.
 destruct (fin_min nT (fun i d => forall u u' t, bx u -> bx u' -> Rabs t<=1 -> (forall k, Rabs (u k-zT (Z.of_nat i) k)<d) -> (forall k, Rabs (u' k-zT (Z.of_nat i+1)%Z k)<d) -> Rabs (t-sT (Z.of_nat i))<d -> Rabs (jth (BoucleJ.at_ T0 c (Z.of_nat i)) j u u' t-jth (BoucleJ.at_ T0 c (Z.of_nat i)) j (zT (Z.of_nat i)) (zT (Z.of_nat i+1)%Z) (sT (Z.of_nat i)))<e)) as [d [d1 Hd]].
 { intros i d d' _ Ld K u u' t Hu Hu' Ht D2 D3 D4. apply K; auto; try lra; intro k; [pose proof (D2 k)|pose proof (D3 k)]; lra. }
 { intros i _. destruct (ml_t _ _ _ _ _ _ _ _ _ (at_bon tm j0 T0 c HT T00 (Z.of_nat i)) j (zT (Z.of_nat i)) (zT (Z.of_nat i+1)%Z) (sT (Z.of_nat i)) Hj (hz _) (hz _) (hs _) e He) as [d [d1 K]]. exists d. split; auto. intros u u' t Hu Hu' Ht D2 D3 D4. apply K; auto. unfold Rminus. rewrite Rplus_opp_r,Rabs_R0. exact d1. }
 destruct (petit (32*d) ltac:(lra)) as [r Hr]. exists (r+2)%nat. intros L m b z s HL L0 HSL Hb EN. pose proof HSL as [kz ks kf]. pose proof nT0 as n1.
 assert (AT: forall p:Z, (0<=p<Z.of_nat (m*nT))%Z -> BoucleJ.at_ L c (p+Z.of_nat b)%Z = BoucleJ.at_ T0 c p).
 { intros p Hp. set (q := Z.to_nat p). assert (Eq: p = Z.of_nat q) by (unfold q; lia). unfold BoucleJ.at_. rewrite Eq. replace (Z.of_nat q+Z.of_nat b)%Z with (Z.of_nat (b+q)) by lia. rewrite (rg_nat L (b+q)) by (unfold BoucleJ.n; lia). rewrite EN by lia. rewrite rep_nth by (auto; lia). f_equal. unfold BoucleJ.rg,BoucleJ.n. rewrite <- Nat2Z.inj_mod. now rewrite Nat2Z.id. }
 assert (TP: INR m*Theta T0 c j zT sT = sommeR (fun i => Az T0 c j zT sT (Z.of_nat i)) (m*nT)).
 { symmetry. unfold Theta,Am,BoucleJ.n. apply (sommeR_per (fun i => Az T0 c j zT sT (Z.of_nat i))). intro i. destruct (solj_per tm j0 T0 c HT T00 j Hj zT sT HS) as [P1 P2]. unfold Az. replace (Z.of_nat (i+nT)) with (Z.of_nat i+Z.of_nat (BoucleJ.n T0))%Z by (unfold BoucleJ.n; lia). rewrite at_per,P1,P2. replace (Z.of_nat i+Z.of_nat (BoucleJ.n T0)+1)%Z with (Z.of_nat i+1+Z.of_nat (BoucleJ.n T0))%Z by lia. now rewrite P1. }
 rewrite TP. apply bloc_proche. lra. lra.
 - intros i Hi. unfold Az. pose proof (ml_b _ _ _ _ _ _ _ _ _ (at_bon tm j0 L c HL L0 (Z.of_nat (b+i))) j (z (Z.of_nat (b+i))) (z (Z.of_nat (b+i)+1)%Z) (s (Z.of_nat (b+i)))) as a1. pose proof (ml_b _ _ _ _ _ _ _ _ _ (at_bon tm j0 T0 c HT T00 (Z.of_nat i)) j (zT (Z.of_nat i)) (zT (Z.of_nat i+1)%Z) (sT (Z.of_nat i))) as a2.
   match goal with |- Rabs (?x-?y)<=_ => pose proof (Rabs_triang x (-y)) as t; rewrite Rabs_Ropp in t; replace (x-y) with (x+-y) by ring end. lra.
 - intros i Hi1 Hi2. set (p := Z.of_nat i). assert (PRO: forall a:Z, (a = p \/ a = p+1)%Z -> forall k, Rabs (co6 Z z s ((a+Z.of_nat b)%Z,k)-co6 Z zT sT (a,k))<d).
   { intros a Ha k. apply Rle_lt_trans with (2*(63/64)^r). 2:{ lra. } apply (ombre r (fun l => jN (BoucleJ.at_ T0 c l) j) (fun l => jN (BoucleJ.at_ L c l) j) zT sT z s (Z.of_nat b) a); auto. intro q. exact (HCj tm j0 T0 c HT T00 j Hj q). intros q Hq. rewrite (AT q). reflexivity. unfold p in *. lia. }
   pose proof (PRO p (or_introl eq_refl)) as q1. pose proof (PRO (p+1)%Z (or_intror eq_refl)) as q2. unfold Az. replace (Z.of_nat (b+i)) with (p+Z.of_nat b)%Z by (unfold p; lia). fold p. rewrite (AT p) by (unfold p; lia).
   (* on se ramene a un indice inferieur a nT *)
   set (i0 := BoucleJ.rg T0 p). assert (Hi0: (i0<nT)%nat) by exact (rl tm j0 T0 c HT T00 p). destruct (sol_rg tm j0 T0 c HT T00 j zT sT p Hj HS) as [e1 [e2 e3]]. fold i0 in e1,e2,e3. pose proof (at_rg tm j0 T0 c HT T00 p) as e4. fold i0 in e4.
   rewrite e1,e2,e3,<- e4. left. apply Hd; auto.
   + intro k. rewrite <- e1. destruct k; [exact (q1 F1)|exact (q1 F2)|exact (q1 F3)|exact (q1 F4)].
   + intro k. rewrite <- e2. replace (p+Z.of_nat b+1)%Z with (p+1+Z.of_nat b)%Z by lia. destruct k; [exact (q2 F1)|exact (q2 F2)|exact (q2 F3)|exact (q2 F4)].
   + rewrite <- e3. exact (q1 F5). Qed.
(* ---- deux blocs de m tours, separes par des morceaux fixes ---- *)
Section M.
Variables M N1:list lienj. Hypotheses (HM:chemj tm j0 c M c)(HN:chemj tm j0 c N1 c).
Definition Lm (m:nat) := rep m T0++M++rep m T0++N1.
Hypothesis M0 : M<>[].
Lemma Lm_chem m : chemj tm j0 c (Lm m) c. Proof. unfold Lm. apply (chemj_app tm j0 _ _ c). now apply rep_chem. apply (chemj_app tm j0 _ _ c); auto. apply (chemj_app tm j0 _ _ c); auto. now apply rep_chem. Qed.
Lemma Lm_0 m : Lm m<>[]. Proof. unfold Lm. intro H. apply app_eq_nil in H. destruct H as [_ H]. apply app_eq_nil in H. now destruct H. Qed.
Lemma Az_b j L z s l : chemj tm j0 c L c -> L<>[] -> Rabs (Az L c j z s l)<=2*PI. Proof. intros H H0. unfold Az. exact (ml_b _ _ _ _ _ _ _ _ _ (at_bon tm j0 L c H H0 l) j _ _ _). Qed.
Theorem grand j zT sT : Rabs j<=j0 -> SolL T0 j zT sT -> forall e, 0<e -> exists C, forall m z s, SolL (Lm m) j z s -> Rabs (Theta (Lm m) c j z s-2*INR m*Theta T0 c j zT sT)<=INR m*e+C.
Proof. intros Hj HS e He. pose proof nT0 as n1. assert (n2: 0<INR nT) by (apply lt_0_INR; exact n1). destruct (bloc_tours j zT sT Hj HS (e/(2*INR nT)) ltac:(apply Rdiv_lt_0_compat; lra)) as [R B]. exists (2*(2*INR R*(4*PI))+INR (length M)*(2*PI)+INR (length N1)*(2*PI)).
 intros m z s H. pose proof (rep_len m T0) as rl0. assert (LL: length (Lm m) = (m*nT+(length M+(m*nT+length N1)))%nat) by (unfold Lm; rewrite !app_length,rl0; reflexivity).
 pose proof (B (Lm m) m 0%nat z s (Lm_chem m) (Lm_0 m) H ltac:(rewrite LL; lia)) as b1. pose proof (B (Lm m) m (m*nT+length M)%nat z s (Lm_chem m) (Lm_0 m) H ltac:(rewrite LL; lia)) as b2. set (f := fun i => Az (Lm m) c j z s (Z.of_nat i)) in *.
 assert (EN: forall x, x*(INR (m*nT)*(e/(2*INR nT))) = x*(INR m*e/2)) by (intro x; rewrite mult_INR; field; lra). pose proof (EN 1) as EN1. rewrite !Rmult_1_l in EN1.
 assert (b1': Rabs (sommeR f (m*nT)-INR m*Theta T0 c j zT sT)<=INR m*e/2+2*INR R*(4*PI)). { rewrite <- EN1. apply b1. intros p Hp. unfold Lm. rewrite app_nth1 by (rewrite rl0; simpl; lia). reflexivity. }
 assert (b2': Rabs (sommeR (fun i => f (m*nT+length M+i)%nat) (m*nT)-INR m*Theta T0 c j zT sT)<=INR m*e/2+2*INR R*(4*PI)). { rewrite <- EN1. apply b2. intros p Hp. unfold Lm. rewrite app_nth2 by (rewrite rl0; lia). rewrite rl0. rewrite app_nth2 by lia. rewrite app_nth1 by (rewrite rl0; lia). f_equal. lia. }
 assert (S: Theta (Lm m) c j z s = sommeR f (m*nT)+(sommeR (fun i => f (m*nT+i)%nat) (length M)+(sommeR (fun i => f (m*nT+length M+i)%nat) (m*nT)+sommeR (fun i => f (m*nT+length M+m*nT+i)%nat) (length N1)))).
 { unfold Theta,Am,BoucleJ.n. rewrite LL. change (sommeR f (m*nT+(length M+(m*nT+length N1)))%nat = sommeR f (m*nT)+(sommeR (fun i => f (m*nT+i)%nat) (length M)+(sommeR (fun i => f (m*nT+length M+i)%nat) (m*nT)+sommeR (fun i => f (m*nT+length M+m*nT+i)%nat) (length N1)))). rewrite !sommeR_app. cbv beta.
   rewrite (sommeR_ext (fun i => f (m*nT+(length M+i))%nat) (fun i => f (m*nT+length M+i)%nat)) by (intros; f_equal; lia). rewrite (sommeR_ext (fun i => f (m*nT+(length M+(m*nT+i)))%nat) (fun i => f (m*nT+length M+m*nT+i)%nat)) by (intros; f_equal; lia). ring. }
 pose proof (sommeR_b (fun i => f (m*nT+i)%nat) (2*PI) (length M) ltac:(intros; cbv beta; unfold f; apply Az_b; [apply Lm_chem|apply Lm_0])) as c1. pose proof (sommeR_b (fun i => f (m*nT+length M+m*nT+i)%nat) (2*PI) (length N1) ltac:(intros; cbv beta; unfold f; apply Az_b; [apply Lm_chem|apply Lm_0])) as c2.
 rewrite S. set (x1 := sommeR f (m*nT)) in *. set (x2 := sommeR (fun i => f (m*nT+i)%nat) (length M)) in *. set (x3 := sommeR (fun i => f (m*nT+length M+i)%nat) (m*nT)) in *. set (x4 := sommeR (fun i => f (m*nT+length M+m*nT+i)%nat) (length N1)) in *. set (th := Theta T0 c j zT sT) in *.
 replace (x1+(x2+(x3+x4))-2*INR m*th) with ((x1-INR m*th)+(x3-INR m*th)+x2+x4) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (Rabs_triang ((x1-INR m*th)+(x3-INR m*th)) x2). pose proof (Rabs_triang (x1-INR m*th) (x3-INR m*th)). lra. Qed.
Theorem tout_angle j1 z1 s1 z2 s2 : 0<j1<=j0 -> SolL T0 j1 z1 s1 -> SolL T0 (-j1) z2 s2 -> Theta T0 c (-j1) z2 s2 = -Theta T0 c j1 z1 s1 -> Theta T0 c j1 z1 s1<>0 -> forall y, exists m j z s, Rabs j<=j1 /\ SolL (Lm m) j z s /\ Theta (Lm m) c j z s = y.
Proof. intros Hj H1 H2 An Nz y. set (th := Theta T0 c j1 z1 s1) in *. assert (a1: Rabs j1<=j0) by (rewrite Rabs_right; lra). assert (a2: Rabs (-j1)<=j0) by (rewrite Rabs_Ropp; exact a1). pose proof (Rabs_pos_lt th Nz) as th0.
 destruct (grand j1 z1 s1 a1 H1 (Rabs th) th0) as [C1 K1']. destruct (grand (-j1) z2 s2 a2 H2 (Rabs th) th0) as [C2 K2']. rewrite An in K2'. fold th in K1'.
 set (B := Rabs y+Rabs C1+Rabs C2). destruct (nfloor_ex (B/Rabs th)) as [m0 [_ Hm]]. { apply Rmult_le_pos. unfold B. pose proof (Rabs_pos y). pose proof (Rabs_pos C1). pose proof (Rabs_pos C2). lra. left. now apply Rinv_0_lt_compat. }
 set (m := S m0). assert (Bm: B<=INR m*Rabs th). { unfold m. rewrite S_INR. apply (Rmult_lt_compat_r (Rabs th)) in Hm; auto. unfold Rdiv in Hm. rewrite Rmult_assoc,Rinv_l,Rmult_1_r in Hm by lra. lra. }
 destruct (exj tm j0 (Lm m) c (Lm_chem m) (Lm_0 m) j1 a1) as [u1 [v1 V1]]. destruct (exj tm j0 (Lm m) c (Lm_chem m) (Lm_0 m) (-j1) a2) as [u2 [v2 V2]]. pose proof (K1' m u1 v1 V1) as k1. pose proof (K2' m u2 v2 V2) as k2.
 pose proof (Rle_abs y). pose proof (Rle_abs (-y)) as y'. rewrite Rabs_Ropp in y'. pose proof (Rle_abs C1). pose proof (Rle_abs C2). apply Rabs_le_between in k1,k2.
 exists m. apply (intermediaire tm j0 (Lm m) c (Lm_chem m) (Lm_0 m) j1 u2 v2 u1 v1 y ltac:(lra) V2 V1). set (X1 := Theta (Lm m) c j1 u1 v1) in *. set (X2 := Theta (Lm m) c (-j1) u2 v2) in *. unfold B in Bm.
 pose proof (Rabs_pos y). pose proof (Rabs_pos C1). pose proof (Rabs_pos C2). destruct (Rle_dec 0 th) as [P|P].
 - rewrite (Rabs_right th) in * by lra. rewrite Rmin_left,Rmax_right by lra. lra.
 - rewrite (Rabs_left th) in * by lra. rewrite Rmin_right,Rmax_left by lra. lra. Qed.
End M.
(* ---- renverser le temps change le signe de j et celui de l'angle ---- *)
Lemma rvj_rvj a : rvj (rvj a) = a.
Proof. destruct a as [k g d N T th n]. unfold rvj. cbn [jk jg jd jN jT jth jn]. f_equal. apply rk_rk. apply rC_rC. apply rC_rC.
 - apply functional_extensionality; intro j. apply functional_extensionality; intro z. apply functional_extensionality; intro z'. apply functional_extensionality; intro t. apply functional_extensionality; intro i. unfold rNJ,rN. rewrite !sw_sw,Ropp_involutive. f_equal. destruct i; reflexivity.
 - apply functional_extensionality; intro j. apply functional_extensionality; intro z. apply functional_extensionality; intro z'. apply functional_extensionality; intro t. unfold rth. rewrite !sw_sw,!Ropp_involutive. reflexivity.
 - lia. Qed.
Lemma palin LP : List.rev (map rvj (LP++List.rev (map rvj LP))) = LP++List.rev (map rvj LP).
Proof. rewrite map_app,rev_app_distr,map_rev,rev_involutive,map_map. f_equal. rewrite <- (map_id LP) at 2. apply map_ext. apply rvj_rvj. Qed.
Hypothesis PAL : List.rev (map rvj T0) = T0.
Lemma at_inv l : BoucleJ.at_ T0 c l = rvj (BoucleJ.at_ T0 c (Z.of_nat nT-1-l)%Z).
Proof. pose proof nT0 as n1. unfold BoucleJ.at_. set (d := d0 c). assert (E: BoucleJ.rg T0 (Z.of_nat nT-1-l) = (nT-1-BoucleJ.rg T0 l)%nat).
 { pose proof (rl tm j0 T0 c HT T00 l) as h1. pose proof (rg_div tm j0 T0 c HT T00 l) as h2. unfold BoucleJ.rg at 1. unfold BoucleJ.n in *. set (r := BoucleJ.rg T0 l) in *. set (q := (l/Z.of_nat nT)%Z) in *.
   replace (Z.of_nat nT-1-l)%Z with (Z.of_nat (nT-1-r)+(-q)*Z.of_nat nT)%Z by lia. rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. apply Nat2Z.id. }
 rewrite E. pose proof (rl tm j0 T0 c HT T00 l) as h1. unfold BoucleJ.n in h1. set (r := BoucleJ.rg T0 l) in *. transitivity (nth r (List.rev (map rvj T0)) d). now rewrite PAL.
 rewrite (nth_indep _ d (rvj d)) by (rewrite rev_length,map_length; exact h1). rewrite rev_nth by (rewrite map_length; exact h1). rewrite map_length,map_nth. f_equal. f_equal. lia. Qed.
Theorem renverse j z s : Rabs j<=j0 -> SolL T0 j z s -> exists z' s', SolL T0 (-j) z' s' /\ Theta T0 c (-j) z' s' = -Theta T0 c j z s.
Proof. intros Hj H. pose proof H as [hz hs hf]. set (N := Z.of_nat nT). exists (fun l => sw (z (N-l)%Z)),(fun l => s (N-1-l)%Z). split.
 - constructor. intro p. apply sw_bx,hz. intro p. apply hs. intros p i. rewrite (at_inv p). fold N. unfold rvj. cbn [jN]. unfold rNJ,rN. rewrite !sw_sw,Ropp_involutive. replace (N-(p+1))%Z with (N-1-p)%Z by lia. pose proof (hf (N-1-p)%Z (io i)) as q. replace (N-1-p+1)%Z with (N-p)%Z in q by lia. rewrite q.
   rewrite <- (own_sw (sw (z (N-p)%Z)) (sw (z (N-1-p)%Z)) (s (N-1-p)%Z) i). now rewrite !sw_sw.
 - unfold Theta,Am,BoucleJ.n. rewrite <- sommeR_opp. rewrite <- (sommeR_rev nT (fun i => -Az T0 c j z s (Z.of_nat i))). apply sommeR_ext. intros i Hi. unfold Az. rewrite (at_inv (Z.of_nat i)). fold N. unfold rvj. cbn [jth]. unfold rth. rewrite !sw_sw,Ropp_involutive.
   replace (Z.of_nat (nT-1-i)) with (N-1-Z.of_nat i)%Z by (unfold N; lia). replace (N-1-Z.of_nat i+1)%Z with (N-Z.of_nat i)%Z by lia. replace (N-(Z.of_nat i+1))%Z with (N-1-Z.of_nat i)%Z by lia. reflexivity. Qed.
End P.
