(* L'etat de depart avec rotation, en boules, et ses pentes. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Code6 Depart6 EtatJ CodeJ.
Import ListNotations. Open Scope R_scope.
Definition penJ (w w' d:v4) (j:R) : etat := let r1 := /w K1 in let r1' := /w' K1 in let r2 := /w K2 in let r2' := /w' K2 in let a := ra w in let a' := ra w' in let b := rb w in let b' := rb w' in let c := ccj w j in let c' := ccj w' j in let O' := Omj w' j in
 let R1 := -(r1*r1'*d K1) in let R2 := -(r2*r2'*d K2) in let R3 := R1+R2 in let G3 := -(g12 w*g12 w'*R3) in let A := w K3*d K1+w' K1*d K3 in let B := w K4*d K2+w' K2*d K4 in
 let dDD := (r1+r1')*R1+(r1*R2+r2'*R1)+(r2+r2')*R2 in let dK := (a+a')*A+(a*B+b'*A)+(b+b')*B in let dE := -(Ej w*Ej w'*dDD) in let dO := j*dE/2 in let dN := (d K1+(d K2+G3))-dK/3-j*j*dE/12 in
 let C := (dN-gaj w j*dDD)*/(dD r1' r2'*(c+c')) in let V13 := C*(r1+(r2+r2))+c'*(R1+(R2+R2)) in let V23 := C*(r1+r1+r2)+c'*(R1+R1+R2) in
 fun p o => match p,o with A3,CX => -R1 | A3,CU => -A | A3,CV => V13-(dO*r1+O'*R1) | A3,CG => d K1
  | A2,CX => R3 | A2,CU => B+A | A2,CV => V23-V13+(dO*(r1+r2)+O'*R3) | A2,CG => G3
  | A1,CX => R2 | A1,CU => B | A1,CV => V23+(dO*r2+O'*R2) | A1,CG => d K2 | _,CY => 0 end.
Lemma gaj_gam w j : gaj w j = gam w-(j*Ej w)*(j*Ej w)/12. Proof. unfold gaj,nuj,gam. fold (Ej w). unfold Rdiv. ring. Qed.
Section B.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation dans := (dans P Sc). Notation un := (un P).
Lemma sur_ok k x B : (0<zz k)%Z -> inb x B -> inb (x/IZR (zz k)) (sur Sc k B).
Proof. intros K H. unfold sur. eapply lin0; [exact HS|exact HP|exact H|exact K|]. bz. field. apply not_0_IZR. lia. Qed.
Variables (j:R)(jB:bo). Hypothesis Hj : inb j jB.
Section Dep.
Variable W : i4->bo.
Notation y := (prepj P Sc jB W). Notation x := (prep P Sc W).
Hypothesis Hok : prepokj P Sc y = true.
Lemma pkj : prepok P Sc x = true /\ posb (qc2 y) = true /\ posb (qc y) = true /\ posb (mul P Sc (pD x) (deux Sc (qc y))) = true.
Proof. unfold prepokj in Hok. rewrite !andb_true_iff in Hok. tauto. Qed.
Record bonsj (w:v4) := { bj_b : bons P Sc W w; bj_E : inb (Ej w) (qE y); bj_O : inb (Omj w j) (qO y); bj_c2 : inb (gaj w j) (qc2 y); bj_c20 : 0<gaj w j; bj_c : inb (ccj w j) (qc y); bj_c0 : 0<ccj w j; bj_e : ccj w j*ccj w j = gaj w j }.
Lemma prepj_bons w : (forall i, inb (w i) (W i)) -> bonsj w.
Proof. intro H. destruct pkj as [k0 [k1 [k2 k3]]]. pose proof (prep_bons P Sc HS HP W k0 w H) as Bo. pose proof Bo as [bw p1 p2 r1 r2 r3 g3 a b D D0 c2 c20 c c0 E].
 assert (kD: posb (pD x) = true) by (unfold prepok in k0; rewrite !andb_true_iff in k0; tauto).
 assert (hE: inb (Ej w) (qE y)) by (apply invb_ok; auto). assert (hje: inb (j*Ej w) (mul P Sc jB (qE y))) by (apply mul_ok; auto).
 assert (hO: inb (Omj w j) (qO y)) by (apply (sur_ok 2%bigZ (j*Ej w)); [reflexivity|exact hje]).
 assert (h2: inb (gaj w j) (qc2 y)). { rewrite gaj_gam. apply moins_ok; auto. apply (sur_ok 12%bigZ ((j*Ej w)*(j*Ej w))); [reflexivity|]. apply mul_ok; auto. }
 pose proof (posb_ok P Sc HP _ _ h2 k1) as h20. assert (hc: inb (ccj w j) (qc y)) by (apply racb_ok; auto).
 constructor; auto. now apply sqrt_lt_R0. apply sqrt_sqrt. lra. Qed.
Theorem depj_ok w : (forall i, inb (w i) (W i)) -> dans (SJ w j) (depj P Sc y) /\ bon (SJ w j) /\ typ 3 (SJ w j).
Proof. intro H. pose proof (prepj_bons w H) as [[bw p1 p2 r1 r2 r3 g3 a b D D0 _ _ _ _ _] hE hO _ _ c c0 E]. split; [|split; [now apply bon_SJ|now apply typ_SJ]].
 assert (v13: inb (ccj w j*(/w K1+(/w K2+/w K2))) (mul P Sc (qc y) (plus Sc (pr1 x) (deux Sc (pr2 x))))) by (apply mul_ok; auto; apply plus_ok; auto; apply deux_ok; auto).
 assert (v23: inb (ccj w j*(/w K1+/w K1+/w K2)) (mul P Sc (qc y) (plus Sc (deux Sc (pr1 x)) (pr2 x)))) by (apply mul_ok; auto; apply plus_ok; auto; apply deux_ok; auto).
 assert (o1: inb (Omj w j*/w K1) (mul P Sc (qO y) (pr1 x))) by (apply mul_ok; auto). assert (o2: inb (Omj w j*/w K2) (mul P Sc (qO y) (pr2 x))) by (apply mul_ok; auto). assert (o3: inb (Omj w j*(/w K1+/w K2)) (mul P Sc (qO y) (pr3 x))) by (apply mul_ok; auto).
 pose proof (z0_ok P Sc HS HP) as z00. intros p o. unfold depj. cbv zeta. rewrite tab_ok. destruct p,o; cbn [SJ]; auto; first [apply opp_ok; auto; fail|apply moins_ok; auto; fail|apply plus_ok; auto; fail|apply plus_ok; auto; apply moins_ok; auto; fail]. Qed.
Lemma penj_ok w w' d DB : (forall i, inb (w i) (W i)) -> (forall i, inb (w' i) (W i)) -> (forall i, inb (d i) (DB i)) -> dans (penJ w w' d j) (penj P Sc y (ipenj P Sc y) DB).
Proof. intros H H' Hd. pose proof (prepj_bons w H) as [[bw p1 p2 r1 r2 r3 g3 a b D D0 _ _ _ _ _] hE hO c2 c20 c c0 E]. pose proof (prepj_bons w' H') as [[bw' p1' p2' r1' r2' r3' g3' a' b' D' D0' _ _ _ _ _] hE' hO' c2' c20' c' c0' E']. destruct pkj as [_ [_ [_ k7]]].
 pose proof (z0_ok P Sc HS HP) as z00. unfold penJ,penj. cbv zeta.
 assert (HR1: inb (-(/w K1*/w' K1*d K1)) (opp (mul P Sc (mul P Sc (pr1 x) (pr1 x)) (DB K1)))) by (apply opp_ok; auto; apply mul_ok; auto; apply mul_ok; auto).
 assert (HR2: inb (-(/w K2*/w' K2*d K2)) (opp (mul P Sc (mul P Sc (pr2 x) (pr2 x)) (DB K2)))) by (apply opp_ok; auto; apply mul_ok; auto; apply mul_ok; auto).
 change (q6 y) with x. change (qj y) with jB. set (R1 := -(/w K1*/w' K1*d K1)) in *. set (R2 := -(/w K2*/w' K2*d K2)) in *. set (BR1 := opp (mul P Sc (mul P Sc (pr1 x) (pr1 x)) (DB K1))) in *. set (BR2 := opp (mul P Sc (mul P Sc (pr2 x) (pr2 x)) (DB K2))) in *.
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
 assert (IE: inb (/(dD (/w' K1) (/w' K2)*(ccj w j+ccj w' j))) (ipenj P Sc y)). { unfold ipenj. apply invb_ok; auto. apply mul_ok; auto. apply deux_ok; auto. }
 set (dDD := (/w K1+/w' K1)*R1+(/w K1*R2+/w' K2*R1)+(/w K2+/w' K2)*R2) in *. set (dK := (ra w+ra w')*A+(ra w*B+rb w'*A)+(rb w+rb w')*B) in *.
 match goal with |- context [moins Sc (moins Sc (moins Sc (plus Sc (DB K1) (plus Sc (DB K2) BG3)) (tiers Sc ?k)) (sur Sc 12 (mul P Sc (mul P Sc jB jB) ?de))) (mul P Sc (qc2 y) ?dd)] => set (BK := k) in *; set (BE := de) in *; set (BDD := dd) in * end.
 assert (HE: inb (-(Ej w*Ej w'*dDD)) BE) by (apply opp_ok; auto; apply mul_ok; auto; apply mul_ok; auto). set (dE := -(Ej w*Ej w'*dDD)) in *.
 assert (HO1: inb (j*dE/2) (sur Sc 2 (mul P Sc jB BE))) by (apply (sur_ok 2%bigZ (j*dE)); [reflexivity|apply mul_ok; auto]).
 assert (HC: inb ((d K1+(d K2+G3)-dK/3-j*j*dE/12-gaj w j*dDD)*/(dD (/w' K1) (/w' K2)*(ccj w j+ccj w' j))) (mul P Sc (moins Sc (moins Sc (moins Sc (plus Sc (DB K1) (plus Sc (DB K2) BG3)) (tiers Sc BK)) (sur Sc 12 (mul P Sc (mul P Sc jB jB) BE))) (mul P Sc (qc2 y) BDD)) (ipenj P Sc y))).
 { apply mul_ok; auto. apply moins_ok; auto. apply moins_ok; auto. apply moins_ok; auto. apply plus_ok; auto. apply plus_ok; auto. apply tiers_ok; auto. apply (sur_ok 12%bigZ (j*j*dE)); [reflexivity|]. apply mul_ok; auto. apply mul_ok; auto. apply mul_ok; auto. }
 set (C := (d K1+(d K2+G3)-dK/3-j*j*dE/12-gaj w j*dDD)*/(dD (/w' K1) (/w' K2)*(ccj w j+ccj w' j))) in *. set (BC := mul P Sc _ (ipenj P Sc y)) in *. set (dO := j*dE/2) in *. set (BO := sur Sc 2 (mul P Sc jB BE)) in *.
 assert (V13: inb (C*(/w K1+(/w K2+/w K2))+ccj w' j*(R1+(R2+R2))) (plus Sc (mul P Sc BC (plus Sc (pr1 x) (deux Sc (pr2 x)))) (mul P Sc (qc y) (plus Sc BR1 (deux Sc BR2))))).
 { apply plus_ok; auto; apply mul_ok; auto; apply plus_ok; auto; apply deux_ok; auto. }
 assert (V23: inb (C*(/w K1+/w K1+/w K2)+ccj w' j*(R1+R1+R2)) (plus Sc (mul P Sc BC (plus Sc (deux Sc (pr1 x)) (pr2 x))) (mul P Sc (qc y) (plus Sc (deux Sc BR1) BR2)))).
 { apply plus_ok; auto; apply mul_ok; auto; apply plus_ok; auto; apply deux_ok; auto. }
 assert (T1: inb (dO*/w K1+Omj w' j*R1) (plus Sc (mul P Sc BO (pr1 x)) (mul P Sc (qO y) BR1))) by (apply plus_ok; auto; apply mul_ok; auto).
 assert (T2: inb (dO*/w K2+Omj w' j*R2) (plus Sc (mul P Sc BO (pr2 x)) (mul P Sc (qO y) BR2))) by (apply plus_ok; auto; apply mul_ok; auto).
 assert (T3: inb (dO*(/w K1+/w K2)+Omj w' j*(R1+R2)) (plus Sc (mul P Sc BO (pr3 x)) (mul P Sc (qO y) (plus Sc BR1 BR2)))) by (apply plus_ok; auto; apply mul_ok; auto).
 intros p o. rewrite tab_ok. destruct p,o; auto; first [apply opp_ok; auto; fail|apply moins_ok; auto; fail|apply plus_ok; auto; fail|apply plus_ok; auto; apply moins_ok; auto; fail]. Qed.
Lemma penj_lin w w' d1 d2 t1 t2 : forall p o, penJ w w' (fun i => d1 i*t1+d2 i*t2) j p o = penJ w w' d1 j p o*t1+penJ w w' d2 j p o*t2.
Proof. intros p o. unfold penJ. cbv zeta. unfold Rdiv. destruct p,o; ring. Qed.
Lemma penj_diff w w' : bonsj w -> bonsj w' -> forall p o, SJ w j p o-SJ w' j p o = penJ w w' (fun i => w i-w' i) j p o.
Proof. intros [[bw p1 p2 _ _ _ _ _ _ _ D0 _ _ _ _ _] _ _ _ c20 _ c0 E] [[bw' p1' p2' _ _ _ _ _ _ _ D0' _ _ _ _ _] _ _ _ c20' _ c0' E'].
 pose proof (Rinv_0_lt_compat _ p1) as r1. pose proof (Rinv_0_lt_compat _ p2) as r2. pose proof (Rinv_0_lt_compat _ p1') as r1'. pose proof (Rinv_0_lt_compat _ p2') as r2'.
 set (R1 := -(/w K1*/w' K1*(w K1-w' K1))). set (R2 := -(/w K2*/w' K2*(w K2-w' K2))).
 assert (e1: /w K1-/w' K1 = R1) by (unfold R1; field; lra). assert (e2: /w K2-/w' K2 = R2) by (unfold R2; field; lra).
 assert (e3: g12 w-g12 w' = -(g12 w*g12 w'*(R1+R2))). { rewrite <- e1,<- e2. unfold g12. field. lra. }
 set (A := w K3*(w K1-w' K1)+w' K1*(w K3-w' K3)). set (B := w K4*(w K2-w' K2)+w' K2*(w K4-w' K4)).
 assert (e4: ra w-ra w' = A) by (unfold ra,A; ring). assert (e5: rb w-rb w' = B) by (unfold rb,B; ring).
 set (DD := (/w K1+/w' K1)*R1+(/w K1*R2+/w' K2*R1)+(/w K2+/w' K2)*R2). assert (e6: dD (/w K1) (/w K2)-dD (/w' K1) (/w' K2) = DD) by (unfold DD; rewrite <- e1,<- e2; unfold dD; ring).
 set (EE := -(Ej w*Ej w'*DD)). assert (eE: Ej w-Ej w' = EE) by (unfold EE; rewrite <- e6; unfold Ej; field; lra).
 set (KK := (ra w+ra w')*A+(ra w*B+rb w'*A)+(rb w+rb w')*B). set (NN := (w K1-w' K1)+((w K2-w' K2)+-(g12 w*g12 w'*(R1+R2)))-KK/3-j*j*EE/12).
 assert (e7: nuj w j-nuj w' j = NN). { unfold NN,KK. rewrite <- eE,<- e3,<- e4,<- e5. unfold nuj,nu6. field. }
 assert (n1: nuj w j = gaj w j*dD (/w K1) (/w K2)) by (unfold gaj,Ej; field; lra). assert (n2: nuj w' j = gaj w' j*dD (/w' K1) (/w' K2)) by (unfold gaj,Ej; field; lra).
 set (C := (NN-gaj w j*DD)*/(dD (/w' K1) (/w' K2)*(ccj w j+ccj w' j))).
 assert (e8: ccj w j-ccj w' j = C). { unfold C. rewrite <- e6,<- e7,n1,n2,<- E,<- E'. field. split; lra. }
 assert (e9: Omj w j-Omj w' j = j*EE/2) by (rewrite <- eE; unfold Omj; field).
 intros p o. unfold penJ. cbv zeta. fold R1 R2 A B DD EE KK NN C. rewrite <- e9. destruct p,o; cbn [SJ]; auto; try ring.
 - rewrite <- e1. ring. - rewrite <- e4. ring. - rewrite <- e8,<- e1,<- e2. ring. - rewrite <- e1,<- e2. ring. - rewrite <- e4,<- e5. ring. - rewrite <- e8,<- e1,<- e2. ring. - rewrite <- e8,<- e1,<- e2. ring. Qed.
End Dep.
End B.
