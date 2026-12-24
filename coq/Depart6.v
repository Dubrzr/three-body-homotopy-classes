(* Resultat VI : l'etat au moment d'un alignement (corps 3 au milieu, energie -1, moment nul) dans la carte (g13, g23, s13, s23), et ses pentes. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Code6.
Import ListNotations. Open Scope R_scope.
Definition v4 := i4->R.
Definition dD (r1 r2:R) := r1*r1+(r1*r2+r2*r2).
Definition ra (w:v4) := w K3*w K1. Definition rb (w:v4) := w K4*w K2.
Definition g12 (w:v4) := /(/w K1+/w K2).
Definition nu6 (w:v4) := (w K1+(w K2+g12 w))-(1+(ra w*ra w+(ra w*rb w+rb w*rb w))/3).
Definition gam (w:v4) := nu6 w*/dD (/w K1) (/w K2).
Definition cc (w:v4) := sqrt (gam w).
Definition S6 (w:v4) : etat := fun p o => let r1 := /w K1 in let r2 := /w K2 in match p,o with
 | A3,CX => -r1 | A3,CU => -ra w | A3,CV => cc w*(r1+(r2+r2)) | A3,CG => w K1
 | A2,CX => r1+r2 | A2,CU => rb w+ra w | A2,CV => cc w*(r1+r1+r2)-cc w*(r1+(r2+r2)) | A2,CG => g12 w
 | A1,CX => r2 | A1,CU => rb w | A1,CV => cc w*(r1+r1+r2) | A1,CG => w K2
 | _,CY => 0 end.
Lemma dD0 r1 r2 : 0<r1 -> 0<r2 -> 0<dD r1 r2. Proof. intros. unfold dD. pose proof (Rmult_lt_0_compat _ _ H H). pose proof (Rmult_lt_0_compat _ _ H H0). pose proof (Rmult_lt_0_compat _ _ H0 H0). lra. Qed.
Lemma bon_S6 w : 0<w K1 -> 0<w K2 -> bon (S6 w).
Proof. intros H1 H2. pose proof (Rinv_0_lt_compat _ H1) as r1. pose proof (Rinv_0_lt_compat _ H2) as r2. split.
 - intros [| |]; cbn [S6]; split; auto; try (field; lra). unfold g12. apply Rinv_0_lt_compat. lra. unfold g12. assert (/w K1+/w K2<>0) by lra. field. split; [|split]; lra.
 - cbn [S6]. repeat split; ring. Qed.
Lemma typ_S6 w : 0<w K1 -> 0<w K2 -> typ 3 (S6 w).
Proof. intros H1 H2. pose proof (Rinv_0_lt_compat _ H1) as r1. pose proof (Rinv_0_lt_compat _ H2) as r2. split. unfold aire; cbn. ring. unfold ps; cbn. pose proof (Rmult_lt_0_compat _ _ r1 r2). lra. Qed.
Section B.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation dans := (dans P Sc). Notation un := (un P).
Lemma ex_ok m : inb (IZR (zz m)/un) (ex Sc m).
Proof. pose proof (un0 P HP). unfold ex. apply mk_ok; auto. replace (IZR (zz m)/un*un-IZR (zz m)) with 0 by (field; lra). rewrite Rabs_R0. bz. lra. Qed.
Lemma tiers_ok x B : inb x B -> inb (x/3) (tiers Sc B).
Proof. intro H. unfold tiers. eapply lin0; [exact HS|exact HP|exact H|bz; lia|]. bz. field. Qed.
Lemma deux_ok x y B : inb x B -> inb y B -> inb (x+y) (deux Sc B). Proof. intros. apply plus_ok; auto. Qed.
Lemma racb_ok x B : inb x B -> posb B = true -> inb (sqrt x) (racb P Sc B).
Proof. intros H E. pose proof (e_pos _ _ _ _ H) as e0. pose proof (posb_ok P Sc HP x B H E) as X0. destruct H as [H _]. unfold posb in E. rewrite BigZ.spec_ltb in E. apply Z.ltb_lt in E. pose proof (un0 P HP) as U. unfold racb. cbv zeta. apply mk_ok; auto.
 rewrite BigZ.spec_add,BigZ.spec_div,!BigZ.spec_sqrt,!shl by lia. bz. set (m := zz (bm B)) in *. set (e := zz (be B)) in *. set (r := Z.sqrt (m*2^zz P)). assert (ez: (0<=e)%Z) by (apply le_IZR; exact e0). assert (m0: (0<m)%Z) by lia.
 assert (Q: (0<2^zz P)%Z) by (apply Z.pow_pos_nonneg; lia). assert (mq: (1<=m*2^zz P)%Z) by nia. pose proof (Z.sqrt_spec (m*2^zz P) ltac:(lia)) as [S1 S2]. fold r in S1,S2. assert (r0: (1<=r)%Z). { unfold r. rewrite <- Z.sqrt_1. apply Z.sqrt_le_mono. lia. }
 pose proof (div_bas (e*2^zz P) r ltac:(lia)) as [D1 D2]. set (f := (e*2^zz P/r)%Z) in *. rewrite plus_IZR. rewrite mult_IZR in D2. fold un in D2.
 assert (R1: 1<=IZR r) by (apply IZR_le; exact r0). apply IZR_le in S1. apply IZR_lt in S2. rewrite !mult_IZR in S1. unfold Z.succ in S2. rewrite !mult_IZR,!plus_IZR in S2. fold un in S1,S2.
 set (A := sqrt x*un). assert (A0: 0<=A) by (apply Rmult_le_pos; [apply sqrt_pos|lra]). assert (A2: A*A = x*un*un). { unfold A. replace (sqrt x*un*(sqrt x*un)) with ((sqrt x*sqrt x)*(un*un)) by ring. rewrite sqrt_sqrt by lra. ring. }
 set (M := sqrt (IZR m*un)). assert (mr: 0<IZR m) by now apply IZR_lt. assert (Mp: 0<IZR m*un) by now apply Rmult_lt_0_compat. assert (M2: M*M = IZR m*un) by (apply sqrt_sqrt; lra). assert (M0: 0<M) by now apply sqrt_lt_R0.
 assert (B1: IZR r<=M) by nra. assert (B2: M<IZR r+1) by nra.
 assert (K: Rabs (A-M)<=IZR e*un/IZR r). { apply Rmult_le_reg_r with (IZR r). lra. replace (IZR e*un/IZR r*IZR r) with (IZR e*un) by (field; lra). apply Rle_trans with (Rabs (A-M)*(A+M)). apply Rmult_le_compat_l; [apply Rabs_pos|lra].
   rewrite <- (Rabs_right (A+M)) by lra. rewrite <- Rabs_mult. replace ((A-M)*(A+M)) with ((x*un-IZR m)*un) by (transitivity (A*A-M*M); [rewrite A2,M2; ring|ring]). rewrite Rabs_mult,(Rabs_right un) by lra. apply Rmult_le_compat_r; lra. }
 apply Rabs_le_between in K. apply Rabs_le_between. lra. Qed.
(* l'etat de depart en boules *)
Section Dep.
Variable W : i4->bo.
Notation x := (prep P Sc W).
Hypothesis Hok : prepok P Sc x = true.
Lemma pk : posb (W K1) = true /\ posb (W K2) = true /\ posb (pr3 x) = true /\ posb (pD x) = true /\ posb (pc2 x) = true /\ posb (pc x) = true /\ posb (mul P Sc (pD x) (deux Sc (pc x))) = true.
Proof. unfold prepok in Hok. rewrite !andb_true_iff in Hok. tauto. Qed.
Record bons (w:v4) := { b_w : forall i, inb (w i) (W i); b1 : 0<w K1; b2 : 0<w K2; b_r1 : inb (/w K1) (pr1 x); b_r2 : inb (/w K2) (pr2 x); b_r3 : inb (/w K1+/w K2) (pr3 x); b_g3 : inb (g12 w) (pg3 x); b_a : inb (ra w) (pa' x); b_b : inb (rb w) (pb x);
 b_D : inb (dD (/w K1) (/w K2)) (pD x); b_D0 : 0<dD (/w K1) (/w K2); b_c2 : inb (gam w) (pc2 x); b_c20 : 0<gam w; b_c : inb (cc w) (pc x); b_c0 : 0<cc w; b_e : cc w*cc w = gam w }.
Lemma prep_bons w : (forall i, inb (w i) (W i)) -> bons w.
Proof. intro H. destruct pk as [k1 [k2 [k3 [k4 [k5 [k6 _]]]]]]. pose proof (posb_ok P Sc HP _ _ (H K1) k1) as p1. pose proof (posb_ok P Sc HP _ _ (H K2) k2) as p2.
 assert (r1: inb (/w K1) (pr1 x)) by (apply invb_ok; auto). assert (r2: inb (/w K2) (pr2 x)) by (apply invb_ok; auto). assert (r3: inb (/w K1+/w K2) (pr3 x)) by (apply plus_ok; auto). assert (g3: inb (g12 w) (pg3 x)) by (apply invb_ok; auto).
 assert (a: inb (ra w) (pa' x)) by (apply mul_ok; auto). assert (b: inb (rb w) (pb x)) by (apply mul_ok; auto). assert (D: inb (dD (/w K1) (/w K2)) (pD x)) by (unfold dD; repeat (apply plus_ok; auto); apply mul_ok; auto).
 pose proof (posb_ok P Sc HP _ _ D k4) as D0.
 assert (N: inb (nu6 w) (moins Sc (plus Sc (W K1) (plus Sc (W K2) (pg3 x))) (plus Sc (un1 P Sc) (tiers Sc (plus Sc (mul P Sc (pa' x) (pa' x)) (plus Sc (mul P Sc (pa' x) (pb x)) (mul P Sc (pb x) (pb x)))))))).
 { unfold nu6. apply moins_ok; auto. apply plus_ok; auto. apply plus_ok; auto. apply plus_ok; auto. apply un1_ok; auto. apply tiers_ok. apply plus_ok; auto. apply mul_ok; auto. apply plus_ok; auto; apply mul_ok; auto. }
 assert (c2: inb (gam w) (pc2 x)) by (apply mul_ok; auto; apply invb_ok; auto). pose proof (posb_ok P Sc HP _ _ c2 k5) as c20. assert (c: inb (cc w) (pc x)) by (apply racb_ok; auto).
 constructor; auto. now apply sqrt_lt_R0. apply sqrt_sqrt. lra. Qed.
Theorem dep6_ok w : (forall i, inb (w i) (W i)) -> dans (S6 w) (dep6 P Sc x) /\ bon (S6 w) /\ typ 3 (S6 w).
Proof. intro H. pose proof (prep_bons w H) as [bw p1 p2 r1 r2 r3 g3 a b D D0 c2 c20 c c0 E]. split; [|split; [now apply bon_S6|now apply typ_S6]].
 assert (v13: inb (cc w*(/w K1+(/w K2+/w K2))) (mul P Sc (pc x) (plus Sc (pr1 x) (deux Sc (pr2 x))))) by (apply mul_ok; auto; apply plus_ok; auto; apply deux_ok; auto).
 assert (v23: inb (cc w*(/w K1+/w K1+/w K2)) (mul P Sc (pc x) (plus Sc (deux Sc (pr1 x)) (pr2 x)))) by (apply mul_ok; auto; apply plus_ok; auto; apply deux_ok; auto).
 pose proof (z0_ok P Sc HS HP) as z00. intros p o. unfold dep6. cbv zeta. rewrite tab_ok. destruct p,o; cbn [S6]; auto; try (first [apply moins_ok; auto; fail|apply opp_ok; auto; fail|apply plus_ok; auto; fail]). Qed.
(* pentes *)
Definition pen (w w' d:v4) : etat := let r1 := /w K1 in let r1' := /w' K1 in let r2 := /w K2 in let r2' := /w' K2 in let a := ra w in let a' := ra w' in let b := rb w in let b' := rb w' in let c := cc w in let c' := cc w' in
 let R1 := -(r1*r1'*d K1) in let R2 := -(r2*r2'*d K2) in let R3 := R1+R2 in let G3 := -(g12 w*g12 w'*R3) in let A := w K3*d K1+w' K1*d K3 in let B := w K4*d K2+w' K2*d K4 in
 let dDD := (r1+r1')*R1+(r1*R2+r2'*R1)+(r2+r2')*R2 in let dK := (a+a')*A+(a*B+b'*A)+(b+b')*B in let dN := (d K1+(d K2+G3))-dK/3 in
 let C := (dN-gam w*dDD)*/(dD r1' r2'*(c+c')) in let V13 := C*(r1+(r2+r2))+c'*(R1+(R2+R2)) in let V23 := C*(r1+r1+r2)+c'*(R1+R1+R2) in
 fun p o => match p,o with A3,CX => -R1 | A3,CU => -A | A3,CV => V13 | A3,CG => d K1
  | A2,CX => R3 | A2,CU => B+A | A2,CV => V23-V13 | A2,CG => G3
  | A1,CX => R2 | A1,CU => B | A1,CV => V23 | A1,CG => d K2 | _,CY => 0 end.
Lemma pen6_ok w w' d DB : (forall i, inb (w i) (W i)) -> (forall i, inb (w' i) (W i)) -> (forall i, inb (d i) (DB i)) -> dans (pen w w' d) (pen6 P Sc x (ipen P Sc x) DB).
Proof. intros H H' Hd. pose proof (prep_bons w H) as [bw p1 p2 r1 r2 r3 g3 a b D D0 c2 c20 c c0 E]. pose proof (prep_bons w' H') as [bw' p1' p2' r1' r2' r3' g3' a' b' D' D0' c2' c20' c' c0' E']. destruct pk as [_ [_ [_ [_ [_ [_ k7]]]]]].
 pose proof (z0_ok P Sc HS HP) as z00. unfold pen,pen6. cbv zeta.
 assert (HR1: inb (-(/w K1*/w' K1*d K1)) (opp (mul P Sc (mul P Sc (pr1 x) (pr1 x)) (DB K1)))) by (apply opp_ok; auto; apply mul_ok; auto; apply mul_ok; auto).
 assert (HR2: inb (-(/w K2*/w' K2*d K2)) (opp (mul P Sc (mul P Sc (pr2 x) (pr2 x)) (DB K2)))) by (apply opp_ok; auto; apply mul_ok; auto; apply mul_ok; auto).
 set (R1 := -(/w K1*/w' K1*d K1)) in *. set (R2 := -(/w K2*/w' K2*d K2)) in *. set (BR1 := opp (mul P Sc (mul P Sc (pr1 x) (pr1 x)) (DB K1))) in *. set (BR2 := opp (mul P Sc (mul P Sc (pr2 x) (pr2 x)) (DB K2))) in *.
 assert (HR3: inb (R1+R2) (plus Sc BR1 BR2)) by (apply plus_ok; auto). assert (HG3: inb (-(g12 w*g12 w'*(R1+R2))) (opp (mul P Sc (mul P Sc (pg3 x) (pg3 x)) (plus Sc BR1 BR2)))) by (apply opp_ok; auto; apply mul_ok; auto; apply mul_ok; auto).
 assert (HA: inb (w K3*d K1+w' K1*d K3) (plus Sc (mul P Sc (pw x K3) (DB K1)) (mul P Sc (pw x K1) (DB K3)))) by (apply plus_ok; auto; apply mul_ok; auto; first [apply bw|apply bw']).
 assert (HB: inb (w K4*d K2+w' K2*d K4) (plus Sc (mul P Sc (pw x K4) (DB K2)) (mul P Sc (pw x K2) (DB K4)))) by (apply plus_ok; auto; apply mul_ok; auto; first [apply bw|apply bw']).
 set (A := w K3*d K1+w' K1*d K3) in *. set (B := w K4*d K2+w' K2*d K4) in *. set (BA := plus Sc (mul P Sc (pw x K3) (DB K1)) (mul P Sc (pw x K1) (DB K3))) in *. set (BB := plus Sc (mul P Sc (pw x K4) (DB K2)) (mul P Sc (pw x K2) (DB K4))) in *.
 set (G3 := -(g12 w*g12 w'*(R1+R2))) in *. set (BG3 := opp (mul P Sc (mul P Sc (pg3 x) (pg3 x)) (plus Sc BR1 BR2))) in *.
 assert (d1: inb (/w K1+/w' K1) (deux Sc (pr1 x))) by (apply deux_ok; auto). assert (d2: inb (/w K2+/w' K2) (deux Sc (pr2 x))) by (apply deux_ok; auto). assert (d3: inb (ra w+ra w') (deux Sc (pa' x))) by (apply deux_ok; auto). assert (d4: inb (rb w+rb w') (deux Sc (pb x))) by (apply deux_ok; auto).
 assert (HD: inb ((/w K1+/w' K1)*R1+(/w K1*R2+/w' K2*R1)+(/w K2+/w' K2)*R2) (plus Sc (plus Sc (mul P Sc (deux Sc (pr1 x)) BR1) (plus Sc (mul P Sc (pr1 x) BR2) (mul P Sc (pr2 x) BR1))) (mul P Sc (deux Sc (pr2 x)) BR2))).
 { apply plus_ok; auto; [apply plus_ok; auto; [|apply plus_ok; auto]|]; apply mul_ok; auto. }
 assert (HK: inb ((ra w+ra w')*A+(ra w*B+rb w'*A)+(rb w+rb w')*B) (plus Sc (plus Sc (mul P Sc (deux Sc (pa' x)) BA) (plus Sc (mul P Sc (pa' x) BB) (mul P Sc (pb x) BA))) (mul P Sc (deux Sc (pb x)) BB))).
 { apply plus_ok; auto; [apply plus_ok; auto; [|apply plus_ok; auto]|]; apply mul_ok; auto. }
 assert (IE: inb (/(dD (/w' K1) (/w' K2)*(cc w+cc w'))) (ipen P Sc x)). { unfold ipen. apply invb_ok; auto. apply mul_ok; auto. apply deux_ok; auto. }
 set (dDD := (/w K1+/w' K1)*R1+(/w K1*R2+/w' K2*R1)+(/w K2+/w' K2)*R2) in *. set (dK := (ra w+ra w')*A+(ra w*B+rb w'*A)+(rb w+rb w')*B) in *.
 match goal with |- context [moins Sc (moins Sc (plus Sc (DB K1) (plus Sc (DB K2) BG3)) (tiers Sc ?k)) (mul P Sc (pc2 x) ?dd)] => set (BK := k) in *; set (BDD := dd) in * end.
 assert (HC: inb ((d K1+(d K2+G3)-dK/3-gam w*dDD)*/(dD (/w' K1) (/w' K2)*(cc w+cc w'))) (mul P Sc (moins Sc (moins Sc (plus Sc (DB K1) (plus Sc (DB K2) BG3)) (tiers Sc BK)) (mul P Sc (pc2 x) BDD)) (ipen P Sc x))).
 { apply mul_ok; auto. apply moins_ok; auto. apply moins_ok; auto. apply plus_ok; auto. apply plus_ok; auto. apply tiers_ok; auto. apply mul_ok; auto. }
 set (C := (d K1+(d K2+G3)-dK/3-gam w*dDD)*/(dD (/w' K1) (/w' K2)*(cc w+cc w'))) in *. set (BC := mul P Sc _ (ipen P Sc x)) in *.
 assert (V13: inb (C*(/w K1+(/w K2+/w K2))+cc w'*(R1+(R2+R2))) (plus Sc (mul P Sc BC (plus Sc (pr1 x) (deux Sc (pr2 x)))) (mul P Sc (pc x) (plus Sc BR1 (deux Sc BR2))))).
 { apply plus_ok; auto; apply mul_ok; auto; apply plus_ok; auto; apply deux_ok; auto. }
 assert (V23: inb (C*(/w K1+/w K1+/w K2)+cc w'*(R1+R1+R2)) (plus Sc (mul P Sc BC (plus Sc (deux Sc (pr1 x)) (pr2 x))) (mul P Sc (pc x) (plus Sc (deux Sc BR1) BR2)))).
 { apply plus_ok; auto; apply mul_ok; auto; apply plus_ok; auto; apply deux_ok; auto. }
 intros p o. rewrite tab_ok. destruct p,o; auto; try (first [apply moins_ok; auto; fail|apply opp_ok; auto; fail|apply plus_ok; auto; fail]). Qed.
Lemma pen_lin w w' d1 d2 t1 t2 : forall p o, pen w w' (fun i => d1 i*t1+d2 i*t2) p o = pen w w' d1 p o*t1+pen w w' d2 p o*t2.
Proof. intros p o. unfold pen. cbv zeta. unfold Rdiv. destruct p,o; ring. Qed.
Lemma pen_diff w w' : bons w -> bons w' -> forall p o, S6 w p o-S6 w' p o = pen w w' (fun i => w i-w' i) p o.
Proof. intros [bw p1 p2 _ _ _ _ _ _ _ D0 _ c20 _ c0 E] [bw' p1' p2' _ _ _ _ _ _ _ D0' _ c20' _ c0' E'].
 pose proof (Rinv_0_lt_compat _ p1) as r1. pose proof (Rinv_0_lt_compat _ p2) as r2. pose proof (Rinv_0_lt_compat _ p1') as r1'. pose proof (Rinv_0_lt_compat _ p2') as r2'.
 set (R1 := -(/w K1*/w' K1*(w K1-w' K1))). set (R2 := -(/w K2*/w' K2*(w K2-w' K2))).
 assert (e1: /w K1-/w' K1 = R1) by (unfold R1; field; lra). assert (e2: /w K2-/w' K2 = R2) by (unfold R2; field; lra).
 assert (e3: g12 w-g12 w' = -(g12 w*g12 w'*(R1+R2))). { rewrite <- e1,<- e2. unfold g12. field. lra. }
 set (A := w K3*(w K1-w' K1)+w' K1*(w K3-w' K3)). set (B := w K4*(w K2-w' K2)+w' K2*(w K4-w' K4)).
 assert (e4: ra w-ra w' = A) by (unfold ra,A; ring). assert (e5: rb w-rb w' = B) by (unfold rb,B; ring).
 set (DD := (/w K1+/w' K1)*R1+(/w K1*R2+/w' K2*R1)+(/w K2+/w' K2)*R2). assert (e6: dD (/w K1) (/w K2)-dD (/w' K1) (/w' K2) = DD) by (unfold DD; rewrite <- e1,<- e2; unfold dD; ring).
 set (KK := (ra w+ra w')*A+(ra w*B+rb w'*A)+(rb w+rb w')*B). set (NN := (w K1-w' K1)+((w K2-w' K2)+-(g12 w*g12 w'*(R1+R2)))-KK/3).
 assert (e7: nu6 w-nu6 w' = NN). { unfold NN,KK. rewrite <- e3,<- e4,<- e5. unfold nu6. field. }
 assert (n1: nu6 w = gam w*dD (/w K1) (/w K2)) by (unfold gam; field; lra). assert (n2: nu6 w' = gam w'*dD (/w' K1) (/w' K2)) by (unfold gam; field; lra).
 set (C := (NN-gam w*DD)*/(dD (/w' K1) (/w' K2)*(cc w+cc w'))).
 assert (e8: cc w-cc w' = C). { unfold C. rewrite <- e6,<- e7,n1,n2,<- E,<- E'. field. split; lra. }
 intros p o. unfold pen. cbv zeta. fold R1 R2 A B DD KK NN C. destruct p,o; cbn [S6]; auto; try ring.
 - rewrite <- e1. ring. - rewrite <- e4. ring. - rewrite <- e8,<- e1,<- e2. ring. - rewrite <- e1,<- e2. ring. - rewrite <- e4,<- e5. ring. - rewrite <- e8,<- e1,<- e2. ring. - rewrite <- e8,<- e1,<- e2. ring. Qed.
End Dep.
End B.
