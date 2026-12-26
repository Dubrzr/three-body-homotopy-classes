(* Question 7 : ce que demontre une case du tube. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Zeros Compte Val Point2 Repere Pasok Pasok2 Pasok3 Coupe Depart Arbre Loc Locok1 Locok2 Locok3 Bloc1 Bloc2 Bloc7 Evt Trans Exist Lien1 Tub Tub7 Tubok. Require Ham. Import ListNotations. Open Scope R_scope.
(* A = dI/dt ; I3 = somme des carres des cotes *)
Definition Ax (x:vec) := x 0%nat*x 1%nat+x 2%nat*x 3%nat+x 4%nat*x 5%nat.
Definition I3 (x:vec) := R1 x*R1 x+R2 x*R2 x+R3 x*R3 x.
Definition fin7 (x:vec) := 0<Ax x /\ 22326*I3 x<=100*Ax x^4.
Definition Ev7 (x:vec) := exists f A B T, depuis x f A B /\ 0<=T<B /\ (forall q u, (q<3)%nat -> 0<=u<=T -> Rabs (f u (2*q)%nat)<=64) /\ fin7 (f T).
Lemma fin7_ext x y : eq9 x y -> fin7 x -> fin7 y.
Proof. intros E [H1 H2]. unfold fin7,Ax,I3,R1,R2,R3 in *. rewrite <- !E by lia. auto. Qed.
Section Uv.
Context {n:nat}. Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation dans := (Poly2.dans (n:=n) X).
Lemma feu7_ok (s:etat n) x : formeE s -> point X s x -> feu7 s = true -> fin7 x /\ forall q, (q<3)%nat -> Rabs (x (2*q)%nat)<=64.
Proof. intros [LP [Lpa [LB [Lr Ln]]]] [c [w [Hc [Hw [Hx Hp]]]]] E. unfold feu7 in E. cbv zeta in E.
 assert (B: forall i, (i<6)%nat -> dans (x i) (nt i (boite 6 s))) by (intros i Hi; unfold nt; apply (boite_ok X HX s c x w LP Lpa LB Lr Hc Hw Hx 6 i Hi)).
 pose proof (B 0%nat ltac:(lia)) as B0. pose proof (B 1%nat ltac:(lia)) as B1. pose proof (B 2%nat ltac:(lia)) as B2. pose proof (B 3%nat ltac:(lia)) as B3. pose proof (B 4%nat ltac:(lia)) as B4. pose proof (B 5%nat ltac:(lia)) as B5.
 pose proof (Locok1.d_dot3 X HX 6 _ _ _ _ _ _ _ _ _ _ _ _ B0 B2 B4 B1 B3 B5) as HA. pose proof (Locok1.d_dot2 X HX 6 _ _ _ _ _ _ _ _ B2 B4 B2 B4) as H1. pose proof (Locok1.d_dot2 X HX 6 _ _ _ _ _ _ _ _ B0 B4 B0 B4) as H2. pose proof (Locok1.d_dot2 X HX 6 _ _ _ _ _ _ _ _ B0 B2 B0 B2) as H3.
 pose proof (Locok1.d_dot3 X HX 6 _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H1 H2 H3) as HJ. pose proof (Depart.d_1 X HX _ _ 6 _ _ HA HA) as HA2. pose proof (Depart.d_1 X HX _ _ 6 _ _ HA2 HA2) as HA4.
 assert (HQ: dans (22326*I3 x-100*Ax x^4) (tsu (tsc 22326 (tdot 6 [tdot 6 [nt 2 (boite 6 s); nt 4 (boite 6 s)] [nt 2 (boite 6 s); nt 4 (boite 6 s)];tdot 6 [nt 0 (boite 6 s); nt 4 (boite 6 s)] [nt 0 (boite 6 s); nt 4 (boite 6 s)];tdot 6 [nt 0 (boite 6 s); nt 2 (boite 6 s)] [nt 0 (boite 6 s); nt 2 (boite 6 s)]] [tdot 6 [nt 2 (boite 6 s); nt 4 (boite 6 s)] [nt 2 (boite 6 s); nt 4 (boite 6 s)];tdot 6 [nt 0 (boite 6 s); nt 4 (boite 6 s)] [nt 0 (boite 6 s); nt 4 (boite 6 s)];tdot 6 [nt 0 (boite 6 s); nt 2 (boite 6 s)] [nt 0 (boite 6 s); nt 2 (boite 6 s)]])) (tsc 100 (tdot 6 [tdot 6 [tdot 6 [nt 0 (boite 6 s);nt 2 (boite 6 s);nt 4 (boite 6 s)] [nt 1 (boite 6 s);nt 3 (boite 6 s);nt 5 (boite 6 s)]] [tdot 6 [nt 0 (boite 6 s);nt 2 (boite 6 s);nt 4 (boite 6 s)] [nt 1 (boite 6 s);nt 3 (boite 6 s);nt 5 (boite 6 s)]]] [tdot 6 [tdot 6 [nt 0 (boite 6 s);nt 2 (boite 6 s);nt 4 (boite 6 s)] [nt 1 (boite 6 s);nt 3 (boite 6 s);nt 5 (boite 6 s)]] [tdot 6 [nt 0 (boite 6 s);nt 2 (boite 6 s);nt 4 (boite 6 s)] [nt 1 (boite 6 s);nt 3 (boite 6 s);nt 5 (boite 6 s)]]])))).
 { apply (Poly2.d_su X (n:=n)). eapply (Locok1.d_sc' X (n:=n)); [exact HJ|]. change (iz 22326%bigZ) with 22326. reflexivity. eapply (Locok1.d_sc' X (n:=n)); [exact HA4|]. change (iz 100%bigZ) with 100. unfold Ax. ring. }
 apply andb_true_iff in E as [E E3]. apply andb_true_iff in E as [E1 E2]. apply zlt in E1. apply zle in E2,E3. rewrite zmul,Un_ok in E3. change (iz 1048576%bigZ) with 1048576 in E3. change (iz 0%bigZ) with 0 in E1,E2.
 pose proof (Locok1.sup_ok X HX _ _ (Locok2.mone X _ _ HA)) as KA. pose proof (Locok1.sup_ok X HX _ _ HJ) as KJ. pose proof (Locok1.sup_ok X HX _ _ HQ) as KQ. pose proof u1p as U.
 assert (EA: Ax x = x 0%nat*x 1%nat+x 2%nat*x 3%nat+x 4%nat*x 5%nat) by reflexivity. rewrite <- EA in KA.
 assert (EJ: I3 x = (x 2%nat*x 2%nat+x 4%nat*x 4%nat)*(x 2%nat*x 2%nat+x 4%nat*x 4%nat)+(x 0%nat*x 0%nat+x 4%nat*x 4%nat)*(x 0%nat*x 0%nat+x 4%nat*x 4%nat)+(x 0%nat*x 0%nat+x 2%nat*x 2%nat)*(x 0%nat*x 0%nat+x 2%nat*x 2%nat)) by reflexivity. rewrite <- EJ in KJ.
 pose proof (Rle_trans _ _ _ KJ E3) as T3. pose proof (Rle_lt_trans _ _ _ KA E1) as T1. pose proof (Rle_trans _ _ _ KQ E2) as T2. clear HA H1 H2 H3 HJ HA2 HA4 HQ KA KJ KQ E1 E2 E3.
 assert (A0: 0<Ax x) by (apply Rmult_lt_reg_r with u1; auto; lra).
 assert (BI: I3 x<=1048576) by (apply Rmult_le_reg_r with u1; auto; lra). split.
 2:{ assert (Rq: forall r, r*r<=1048576 -> r<=1024) by (intros r Hr; apply Rnot_lt_le; intro; nra). unfold I3 in BI. pose proof (Rle_0_sqr (R1 x)). pose proof (Rle_0_sqr (R2 x)). pose proof (Rle_0_sqr (R3 x)). unfold Rsqr in *. pose proof (Rq (R1 x) ltac:(lra)) as K1. pose proof (Rq (R2 x) ltac:(lra)) as K2. unfold R1,R2 in K1,K2.
   assert (As: forall a, a*a<=1024 -> Rabs a<=64) by (intros a Ha; apply Rabs_le; split; nra). pose proof (Rle_0_sqr (x 0%nat)). pose proof (Rle_0_sqr (x 2%nat)). pose proof (Rle_0_sqr (x 4%nat)). unfold Rsqr in *. intros q Hq. apply As. cas q 3%nat; try lia; cbn [Nat.mul Nat.add]; lra. }
 split; auto. apply Rmult_le_reg_r with u1; auto. lra. Qed.
End Uv.
Lemma I3_Sl l x : I3 (Sl l x) = l^4*I3 x. Proof. unfold I3,R1,R2,R3,Sl. ring. Qed.
Lemma Ax_Sl l x : Ax (Sl l x) = l*Ax x. Proof. unfold Ax,Sl. ring. Qed.
Lemma fin7_Sl l x : 0<l -> fin7 (Sl l x) -> fin7 x.
Proof. intros L [H1 H2]. unfold fin7. rewrite I3_Sl,Ax_Sl in *. assert (0<l^4) by (now apply pow_lt). split. nra. apply Rmult_le_reg_l with (l^4); auto. replace (l^4*(100*Ax x^4)) with (100*(l*Ax x)^4) by ring. lra. Qed.
Lemma Ev7_flot x f A B t : depuis x f A B -> 0<=t<B -> (forall q u, (q<3)%nat -> 0<=u<=t -> Rabs (f u (2*q)%nat)<=64) -> Ev7 (f t) -> Ev7 x.
Proof. intros [A0 [B0 [S E]]] Ht M [g [A' [B' [T [D [HT [N G]]]]]]]. destruct (colleT f A B t g A' B' S A0 Ht D) as [h [Sh [H1 H2]]]. exists h,A,(t+B'),(t+T). split. { split; [auto|split; [lra|split; [exact Sh|]]]. intros i Hi. rewrite H1 by lra. now apply E. } split. lra. split.
 - intros q u Hq Hu. destruct (Rle_dec u t). rewrite H1 by auto. apply M; auto; lra. replace u with (t+(u-t)) by ring. rewrite H2 by (try lra; lia). apply N; auto; lra.
 - apply (fin7_ext (g T)); auto. intros i Hi. symmetry. apply H2; auto. Qed.
Lemma Ev7_Sl l x : 1<=l -> Ev7 (Sl l x) -> Ev7 x.
Proof. intros L [f [A [B [T [D [HT [M G]]]]]]]. assert (l0: 0<l) by lra. assert (P: 0</l^3) by (apply Rinv_0_lt_compat,pow_lt; auto).
 assert (c3: 0</(/l^3)) by now apply Rinv_0_lt_compat. pose (k := kS (/l)).
 assert (Dk: depuis (ph k (fun i => i) (Sl l x)) (fun t => ph k (fun i => i) (f (t//(/l)^3))) (/(/l)^3*A) (/(/l)^3*B)).
 { apply (ph_dep k (fun i => i) (/(/l)^3) (Sl l x 6%nat) (Sl l x 7%nat)); auto. apply Rinv_0_lt_compat,pow_lt,Rinv_0_lt_compat; auto. intros y _ _ i Hi. apply Fkap; auto. apply Rgt_not_eq,Rinv_0_lt_compat; auto. }
 assert (Q: 0</(/l)^3) by (apply Rinv_0_lt_compat,pow_lt,Rinv_0_lt_compat; auto).
 assert (V: forall u, 0<=u<=/(/l)^3*T -> 0<=u//(/l)^3<=T). { intros u Hu. split. apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; auto]. apply Rmult_le_reg_r with (/(/l)^3); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 exists (fun t => ph k (fun i => i) (f (t//(/l)^3))),(/(/l)^3*A),(/(/l)^3*B),(/(/l)^3*T). split; [|split; [|split]].
 - destruct Dk as [D1 [D2 [D3 D4]]]. split; [auto|split; [auto|split; [auto|]]]. intros i Hi. rewrite D4 by auto. unfold ph,k,kS,Sl. cas i 9%nat; try lia; field; lra.
 - split. apply Rmult_le_pos; lra. apply Rmult_lt_compat_l; lra.
 - intros q u Hq Hu. specialize (M q _ Hq (V u Hu)). unfold ph,k,kS. assert (I: 0</l<=1). { split. now apply Rinv_0_lt_compat. rewrite <- Rinv_1. apply Rinv_le_contravar; lra. } cas q 3%nat; try lia; cbn [Nat.mul Nat.add] in *; rewrite Rabs_mult,(Rabs_right (/l)) by lra; pose proof (Rabs_pos (f (u//(/l)^3) 0%nat)); pose proof (Rabs_pos (f (u//(/l)^3) 2%nat)); pose proof (Rabs_pos (f (u//(/l)^3) 4%nat)); nra.
 - apply (fin7_Sl l); auto. apply (fin7_ext (f T)); auto. intros i Hi. replace (/(/l)^3*T//(/l)^3) with T by (field; repeat split; try lra; apply Rgt_not_eq; auto; apply pow_lt; auto). unfold ph,k,kS,Sl. cas i 9%nat; try lia; field; lra. Qed.
Lemma Ev7_0 x : (forall q, (q<3)%nat -> Rabs (x (2*q)%nat)<=64) -> fin7 x -> Ev7 x.
Proof. intros M G. destruct (local x) as [h [h0 [f [S E]]]]. exists f,(-h),h,0. split. split; [lra|split; [lra|split; auto]]. split. lra. split.
 - intros q u Hq Hu. replace u with 0 by lra. rewrite E by lia. now apply M. - apply (fin7_ext x); auto. intros i Hi. symmetry. now apply E. Qed.
(* une case du tube *)
Theorem tub7_ok j sg v0 v1 g0 g1 a x : (j=0%nat \/ j=2%nat) -> tub7 j sg v0 v1 g0 g1 a = true -> InN x -> yy x j = sv sg*s16 nRho -> IZR v0<=(-sv sg*yy x (match j with O => 1 | _ => 0 end)%nat)*65536<=IZR v1 -> IZR g0<=zc x 2*65536<=IZR g1 -> Ev7 x.
Proof. intros Hj E I Yj Hv Hz. unfold tub7 in E. destruct (tubdep 6 5 j sg v0 v1 g0 g1) as [s|] eqn:Es; [|discriminate]. destruct (tubdep_ok 6 5 j sg v0 v1 g0 g1 s x Hj I Yj Hv Hz Es) as [X [HX [F [Px [Vt Ns]]]]].
 pose proof (verif_ok (n:=4) 1 1 (fun x _ => Ev7 x) (fun _ => True) feu7 (fun _ => false)) as V. cbv beta in V. apply V with (a := a) (s := s) (X := X); auto.
 - intros f B t y N N' Ht S E0 _ M K. apply (Ev7_flot y f (-B) B t); auto. split; [lra|split; [lra|split; auto]].
 - intros l y N Hl K. now apply (Ev7_Sl l).
 - intros X' s' y HX' F' P' V' _ A. destruct (feu7_ok X' HX' s' y F' P' A) as [G1 G2]. now apply Ev7_0.
 - intros X' s' y HX' F' P' V' _ A. discriminate. Qed.
