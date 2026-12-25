(* Les multiplicateurs du mouvement des trois corps, a partir de ceux du mouvement relatif. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog2 Boule2 Champ2 Flot2 Flot3 Flot4 Geo2 Stab2 Statement15 Iner2 Rel2 Pas2. Import ListNotations. Open Scope R_scope.
Lemma dec_ n (P:nat->Prop) : (forall i, (i<n)%nat -> P i \/ ~P i) -> (forall i, (i<n)%nat -> P i) \/ ~(forall i, (i<n)%nat -> P i).
Proof. induction n as [|n IH]; intro H. left. intros; lia. destruct IH as [K|K]. intros; apply H; lia. destruct (H n ltac:(lia)) as [h|h]. left. intros i Hi. destruct (Nat.eq_dec i n) as [->|]; auto. apply K. lia. right. intro C. apply h,C. lia. right. intro C. apply K. intros; apply C; lia. Qed.
Lemma cst_ (V:R->R) : (forall t, is_derive V t 0) -> forall t s, V t = V s.
Proof. intros H t s. pose proof (Rabs_pos t). pose proof (Rabs_pos s). pose proof (Rle_abs t). pose proof (Rle_abs s). pose proof (Rle_abs (-t)) as K1. pose proof (Rle_abs (-s)) as K2. rewrite Rabs_Ropp in K1,K2. apply (const V (-Rabs t-Rabs s-1) (Rabs t+Rabs s+1)); auto; lra. Qed.
(* deplacement commun aux trois corps : seul le multiplicateur 1 est possible *)
Lemma commun a b T (X Y V W:R->R) : ~(a = 1 /\ b = 0) -> (forall t, is_derive X t (V t)) -> (forall t, is_derive Y t (W t)) -> (forall t, is_derive V t 0) -> (forall t, is_derive W t 0) ->
 (forall t, X (t+T) = a*X t-b*Y t /\ Y (t+T) = b*X t+a*Y t) -> (forall t, V (t+T) = a*V t-b*W t /\ W (t+T) = b*V t+a*W t) -> forall t, X t = 0 /\ Y t = 0 /\ V t = 0 /\ W t = 0.
Proof. intros N DX DY DV DW RX RV. assert (Z: forall t, V t = 0 /\ W t = 0). { intro t. destruct (RV t) as [h k]. rewrite (cst_ V DV (t+T) t) in h. rewrite (cst_ W DW (t+T) t) in k. now apply (nul a b). }
 assert (Z2: forall t, X t = 0 /\ Y t = 0). { intro t. destruct (RX t) as [h k]. rewrite (cst_ X (fun s => dval _ _ _ _ (DX s) (proj1 (Z s))) (t+T) t) in h. rewrite (cst_ Y (fun s => dval _ _ _ _ (DY s) (proj2 (Z s))) (t+T) t) in k. now apply (nul a b). }
 intro t. destruct (Z t). destruct (Z2 t). auto. Qed.
Lemma dacc0 m m' x x' x'' y y' y'' c d e f : dacc m m' x x' x'' y y' y'' c c c d d d e f = 0. Proof. unfold dacc,dtir. unfold Rdiv. ring. Qed.
Section M.
Variables (s0:etat2)(Q:R->vec)(T:R)(p pT:vec). Hypothesis Orb : orbite s0 Q T p pT.
Lemma B0_ : bonG (Q 0). Proof. destruct Orb as [hT hS hP hQ0 hF hR hN hNT hRp hRT hy hpos hal hM]. destruct (full_bon p hN) as [h3 [h2 h1]]. unfold bonG,r3,r2,r1,X1,Y1 in *. rewrite !hQ0 by lia. auto. Qed.
Theorem newton_ : forall t, newton 8 12 15 (mv Q) t. Proof. destruct Orb as [hT hS hP hQ0 hF hR hN hNT hRp hRT hy hpos hal hM]. apply newton_mv; auto. apply B0_. Qed.
Theorem periode_ : forall t, same_state (mv Q) (t+(T+T)) t.
Proof. destruct Orb as [hT hS hP hQ0 hF hR hN hNT hRp hRT hy hpos hal hM]. intro t. unfold same_state. cbn [x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3 mv]. unfold lc. rewrite !hP by lia. repeat split; reflexivity. Qed.
Theorem arret_0 : at_rest (mv Q) 0. Proof. destruct Orb as [hT hS hP hQ0 hF hR hN hNT hRp hRT hy hpos hal hM]. unfold at_rest. cbn [vx1 vy1 vx2 vy2 vx3 vy3 mv]. unfold lc. rewrite !hQ0 by lia. cbn [full]. rewrite !hRp by lia. repeat split; ring. Qed.
Theorem arret_T : at_rest (mv Q) T. Proof. destruct Orb as [hT hS hP hQ0 hF hR hN hNT hRp hRT hy hpos hal hM]. unfold at_rest. cbn [vx1 vy1 vx2 vy2 vx3 vy3 mv]. unfold lc. rewrite !hF by lia. cbn [full]. rewrite !hRT by lia. repeat split; ring. Qed.
Theorem non_alignes : ~aligned (mv Q) 0.
Proof. destruct Orb as [hT hS hP hQ0 hF hR hN hNT hRp hRT hy hpos hal hM]. unfold aligned. cbn [x1 y1 x2 y2 x3 y3 mv]. unfold lc. rewrite !hQ0 by lia. cbn [full]. rewrite hy. intro H. destruct hal as [h1 h2]. assert (p 1%nat*p 2%nat = 0) by lra. assert (0<(-p 1%nat)*(-p 2%nat)) by (apply Rmult_lt_0_compat; lra). lra. Qed.
Theorem mult_ : exists c1 c2, -7327/10000 < c1 < -7326/10000 /\ 4010/10000 < c2 < 4011/10000 /\ forall a b, multiplier 8 12 15 (mv Q) (T+T) a b -> a^2+b^2 = 1 /\ (a = 1 \/ a = c1 \/ a = c2).
Proof. pose proof B0_ as B0. destruct Orb as [hT hS hP hQ0 hF hR hN hNT hRp hRT hy hpos hal hM]. destruct hM as [c1 [c2 [I1 [I2 Mu]]]]. exists c1,c2. split; auto. split; auto. intros a b [u [v [Vu [Vv [Nz [[fx1 [fy1 [fx2 [fy2 [fx3 fy3]]]]] [gx1 [gy1 [gx2 [gy2 [gx3 gy3]]]]]]]]]]].
 cut ((a = 1 /\ b = 0) \/ (a^2+b^2 = 1 /\ (a = c1 \/ a = c2))). { intros [[-> ->]|[h [h1|h1]]]; split; auto. ring. }
 pose proof (sol_dr Q hS B0 u Vu p hN hQ0) as Su. pose proof (sol_dr Q hS B0 v Vv p hN hQ0) as Sv.
 assert (Ru: forall t i, (i<11)%nat -> dr Q u (t+(T+T)) i = a*dr Q u t i-b*dr Q v t i).
 { intros t i Hi. cas i 11%nat; try lia; cbn [dr]; rewrite ?hP by lia; rewrite ?(proj1 (fx1 t)),?(proj1 (fy1 t)),?(proj1 (fx2 t)),?(proj1 (fy2 t)),?(proj1 (fx3 t)),?(proj1 (fy3 t)),?(proj1 (gx1 t)),?(proj1 (gy1 t)),?(proj1 (gx2 t)),?(proj1 (gy2 t)),?(proj1 (gx3 t)),?(proj1 (gy3 t)); ring. }
 assert (Rv: forall t i, (i<11)%nat -> dr Q v (t+(T+T)) i = b*dr Q u t i+a*dr Q v t i).
 { intros t i Hi. cas i 11%nat; try lia; cbn [dr]; rewrite ?hP by lia; rewrite ?(proj2 (fx1 t)),?(proj2 (fy1 t)),?(proj2 (fx2 t)),?(proj2 (fy2 t)),?(proj2 (fx3 t)),?(proj2 (fy3 t)),?(proj2 (gx1 t)),?(proj2 (gy1 t)),?(proj2 (gx2 t)),?(proj2 (gy2 t)),?(proj2 (gx3 t)),?(proj2 (gy3 t)); ring. }
 destruct (dec_ 8 (fun i => dr Q u 0 i = 0 /\ dr Q v 0 i = 0)) as [Z|Z]. { intros i _. destruct (Req_dec (dr Q u 0 i) 0); destruct (Req_dec (dr Q v 0 i) 0); tauto. } 2: { exact (Mu a b (dr Q u) (dr Q v) Su Sv Ru Rv Z). }
 destruct (Req_dec a 1) as [A1|A1]; [destruct (Req_dec b 0) as [B1|B1]; [now left|]|]; exfalso.
 all: assert (N1: ~(a = 1 /\ b = 0)) by tauto.
 all: assert (Ze: forall w, sol_ Q p (dr Q w) -> (forall i, (i<8)%nat -> dr Q w 0 i = 0) -> forall t i, (i<11)%nat -> dr Q w t i = 0) by
  (intros w [Sw Ew] W0 t i Hi; pose proof (Rabs_pos t); pose proof (Rle_abs t); pose proof (Rle_abs (-t)) as K; rewrite Rabs_Ropp in K;
   apply (uniV Q Q (dr Q w) (fun _ _ => 0) (-Rabs t-1) (Rabs t+1) 0 (hS _ _) (hS _ _) (Sw _ _)); auto; try lra;
   [intros s _ j Hj; replace (L (Q s) (Q s) (fun _ => 0) j) with 0; [apply dcst|transitivity (0*L (Q s) (Q s) (fun _ => 0) j); [ring|rewrite <- L_scal; apply L_ext; intros; ring]]
   |intros j Hj; rewrite Ew by auto; rewrite (ext_ext p p _ (fun k => 0*0) j) by (auto; intros; rewrite W0 by auto; ring); cas j 11%nat; try lia; cbn [ext]; unfold pen,X1,Y1; ring]).
 all: pose proof (Ze u Su (fun i Hi => proj1 (Z i Hi))) as Zu; pose proof (Ze v Sv (fun i Hi => proj2 (Z i Hi))) as Zv; clear Ze.
 all: assert (Eg: forall w, (forall t i, (i<11)%nat -> dr Q w t i = 0) -> forall t, (x3 w t = x1 w t /\ x2 w t = x1 w t /\ y3 w t = y1 w t /\ y2 w t = y1 w t) /\ (vx3 w t = vx1 w t /\ vx2 w t = vx1 w t /\ vy3 w t = vy1 w t /\ vy2 w t = vy1 w t)) by
  (intros w H t; pose proof (H t 0%nat ltac:(lia)) as h0; pose proof (H t 1%nat ltac:(lia)) as h1; pose proof (H t 2%nat ltac:(lia)) as h2; pose proof (H t 3%nat ltac:(lia)) as h3; pose proof (H t 4%nat ltac:(lia)) as h4; pose proof (H t 5%nat ltac:(lia)) as h5; pose proof (H t 6%nat ltac:(lia)) as h6; pose proof (H t 7%nat ltac:(lia)) as h7; cbn [dr] in *; repeat split; lra).
 all: pose proof (Eg u Zu) as Eu; pose proof (Eg v Zv) as Ev; clear Eg.
 all: assert (Ax: forall w, (forall t, variation 8 12 15 (mv Q) w t) -> (forall t, (x3 w t = x1 w t /\ x2 w t = x1 w t /\ y3 w t = y1 w t /\ y2 w t = y1 w t) /\ (vx3 w t = vx1 w t /\ vx2 w t = vx1 w t /\ vy3 w t = vy1 w t /\ vy2 w t = vy1 w t)) -> forall t, is_derive (vx1 w) t 0 /\ is_derive (vy1 w) t 0) by
  (intros w Vw E t; destruct (Vw t) as [_ _ _ _ _ _ k1 k2 _ _ _ _]; destruct (E t) as [[e1 [e2 [e3 e4]]] _]; rewrite e1,e2,e3,e4,dacc0 in k1,k2; auto).
 all: pose proof (Ax u Vu Eu) as Au; pose proof (Ax v Vv Ev) as Av; clear Ax.
 all: pose proof (commun a b (T+T) (x1 u) (x1 v) (vx1 u) (vx1 v) N1 (fun t => v1x _ _ _ _ _ _ (Vu t)) (fun t => v1x _ _ _ _ _ _ (Vv t)) (fun t => proj1 (Au t)) (fun t => proj1 (Av t)) fx1 gx1) as Cx.
 all: pose proof (commun a b (T+T) (y1 u) (y1 v) (vy1 u) (vy1 v) N1 (fun t => v1y _ _ _ _ _ _ (Vu t)) (fun t => v1y _ _ _ _ _ _ (Vv t)) (fun t => proj2 (Au t)) (fun t => proj2 (Av t)) fy1 gy1) as Cy.
 all: destruct Nz as [t Nz]; apply Nz; destruct (Cx t) as [i1 [i2 [i3 i4]]]; destruct (Cy t) as [j1 [j2 [j3 j4]]]; destruct (Eu t) as [[e1 [e2 [e3 e4]]] [e5 [e6 [e7 e8]]]]; destruct (Ev t) as [[f1 [f2 [f3 f4]]] [f5 [f6 [f7 f8]]]]; unfold zero_state; repeat split; congruence. Qed.
End M.
