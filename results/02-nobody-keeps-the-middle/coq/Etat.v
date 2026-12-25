(* L'inegalite cle pour un etat (positions, impulsions) quelconque du plan, moment cinetique nul, y compris quand 3 est aligne au milieu. *)
From Coq Require Import Reals Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Moteur Cle Lien Mecanique Forme.
Open Scope R_scope.
Section Prim.
Variables u1 u2 u3 a1 a2 k k3 w c2 cd : R.
Variables r12 r13 r23 a12 a13 b12 b23 c13 c23 n11 n22 n33 n12 n13 n23 : R.
Definition sp := (r12+r13+r23)/2. Definition T1 := sp-r23. Definition T2 := sp-r13. Definition T3 := sp-r12.
Definition dr12 := (u1*a12+u2*b12)/r12. Definition dr13 := (u1*a13+u3*c13)/r13. Definition dr23 := (u2*b23+u3*c23)/r23.
Definition dsp := (dr12+dr13+dr23)/2.
Definition k1 := (r12^2+r13^2-r23^2)/2. Definition k2 := (r12^2+r23^2-r13^2)/2. Definition kk3 := (r13^2+r23^2-r12^2)/2.
Definition da12 := -1/(u1*u2*r12)-k1/(u1*u3*r13^3)+u1*n11-u2*n12.
Definition da13 := -k1/(u1*u2*r12^3)-1/(u1*u3*r13)+u1*n11-u3*n13.
Definition db12 := -1/(u1*u2*r12)-k2/(u2*u3*r23^3)+u2*n22-u1*n12.
Definition db23 := -k2/(u1*u2*r12^3)-1/(u2*u3*r23)+u2*n22-u3*n23.
Definition dc13 := -1/(u1*u3*r13)-kk3/(u2*u3*r23^3)+u3*n33-u1*n13.
Definition dc23 := -kk3/(u1*u3*r13^3)-1/(u2*u3*r23)+u3*n33-u2*n23.
Definition Q1 := Pval r12 r13 a12 a13 sp T1. Definition Q2 := Pval r12 r23 b12 b23 sp T2.
Definition w3 := (r23*c13+r13*c23)/(2*sp).
Definition dQ1 := dPval r12 r13 a12 a13 sp T1 dr12 dr13 da12 da13 dsp (dsp-dr23).
Definition dQ2 := dPval r12 r23 b12 b23 sp T2 dr12 dr23 db12 db23 dsp (dsp-dr13).
Definition dw3 := ((dr23*c13+r23*dc13+dr13*c23+r13*dc23)*sp-(r23*c13+r13*c23)*dsp)/(2*sp^2).
Definition FP := (a1*Q1+a2*Q2)/w+(k*T3*(Q1+Q2)-k3*w3)/(r12*w).
Definition dFP := (a1*dQ1+a2*dQ2)/w+((k*((dsp-dr12)*(Q1+Q2)+T3*(dQ1+dQ2))-k3*dw3)*r12-(k*T3*(Q1+Q2)-k3*w3)*dr12)/(r12^2*w).
Definition UP := 1/(u1*u2*r12)+1/(u1*u3*r13)+1/(u2*u3*r23).
Definition TP := (u1*n11+u2*n22+u3*n33)/2.
Definition bP := -(((a1*r12+k*T3)+(a2*r12+k*T3))/(u1*u2*r12^2)+((a1*r12+k*T3)-k3*T3)/(u1*u3*r13^2)+((a2*r12+k*T3)-k3*T3)/(u2*u3*r23^2))/(r12*w).
Definition be := bP+c2/cd*u3*UP/sp.
Definition JP := UP*(dFP-bP+c2/cd*FP^2/sp)+be*TP.
End Prim.

Section Tri. (* impulsions le long des cotes *)
Variables u1 u2 u3 a1 a2 k k3 w c2 cd t1 t2 t3 S12 S13 S23 : R.
Hypotheses (H1:0<t1) (H2:0<t2) (H3:0<t3) (U1:0<u1) (U2:0<u2) (U3:0<u3) (W:0<w) (CD:0<cd).
Let r12 := t1+t2. Let r13 := t1+t3. Let r23 := t2+t3.
Let C1 := (r12^2+r13^2-r23^2)/(2*r12*r13). Let C2 := (r12^2+r23^2-r13^2)/(2*r12*r23). Let C3 := (r13^2+r23^2-r12^2)/(2*r13*r23).
Let a12 := r12*(S12+S13*C1). Let a13 := r13*(S12*C1+S13).
Let b12 := r12*(S12+S23*C2). Let b23 := r23*(S12*C2+S23).
Let c13 := r13*(S13+S23*C3). Let c23 := r23*(S13*C3+S23).
Let n11 := S12^2+S13^2+2*S12*S13*C1. Let n22 := S12^2+S23^2+2*S12*S23*C2. Let n33 := S13^2+S23^2+2*S13*S23*C3.
Let n12 := -S12^2-S12*S23*C2-S12*S13*C1+S13*S23*C3.
Let n13 := -S13^2-S13*S23*C3-S12*S13*C1+S12*S23*C2.
Let n23 := -S23^2-S13*S23*C3-S12*S23*C2+S12*S13*C1.
Let P1 := S12+S13. Let P2 := S12+S23. Let P3 := S13+S23.
Ltac U := unfold da12,da13,db12,db23,dc13,dc23,dsp; unfold dr12,dr13,dr23,T1,T2,T3,k1,k2,kk3; unfold sp,a12,a13,b12,b23,c13,c23,n11,n12,n13,n22,n23,n33; unfold C1,C2,C3; unfold r12,r13,r23.
Ltac G := U; unfold dt1,dt2,dt3,P1,P2,P3; field; repeat split; lra.
Notation SP := (sp r12 r13 r23).
Lemma e_s : SP = t1+t2+t3. Proof. U; field. Qed.
Lemma e_1 : T1 r12 r13 r23 = t1. Proof. U; field. Qed.
Lemma e_2 : T2 r12 r13 r23 = t2. Proof. U; field. Qed.
Lemma e_3 : T3 r12 r13 r23 = t3. Proof. U; field. Qed.
Lemma e_Q1 : Q1 r12 r13 r23 a12 a13 = P1. Proof. unfold Q1,Pval; G. Qed.
Lemma e_Q2 : Q2 r12 r13 r23 b12 b23 = P2. Proof. unfold Q2,Pval; G. Qed.
Lemma e_w3 : w3 r12 r13 r23 c13 c23 = t3*P3. Proof. unfold w3; G. Qed.
Notation D12 := (dr12 u1 u2 r12 a12 b12). Notation D13 := (dr13 u1 u3 r13 a13 c13). Notation D23 := (dr23 u2 u3 r23 b23 c23).
Notation DS := (dsp u1 u2 u3 r12 r13 r23 a12 a13 b12 b23 c13 c23).
Notation dt f := (f t1 t2 t3 u1 u2 u3 P1 P2 P3).
Lemma e_d1 : DS-D23 = dt dt1. Proof. G. Qed.
Lemma e_d2 : DS-D13 = dt dt2. Proof. G. Qed.
Lemma e_d3 : DS-D12 = dt dt3. Proof. G. Qed.
Lemma e_ds : DS = dt dt1+dt dt2+dt dt3. Proof. G. Qed.
Lemma e_dr : D12 = dt dt1+dt dt2. Proof. G. Qed.
Ltac HP a b c := unfold a,dP1,dP2,dP3,dPval,g1',g2',g3'; G.
Lemma e_dQ1 : dQ1 u1 u2 u3 r12 r13 r23 a12 a13 b12 b23 c13 c23 n11 n12 n13 = dt dP1. Proof. HP dQ1 0 0. Qed.
Lemma e_dQ2 : dQ2 u1 u2 u3 r12 r13 r23 a12 a13 b12 b23 c13 c23 n22 n12 n23 = dt dP2. Proof. HP dQ2 0 0. Qed.
Lemma e_dw3 : dw3 u1 u2 u3 r12 r13 r23 a12 a13 b12 b23 c13 c23 n33 n13 n23 = t3*dt dP3+dt dt3*P3. Proof. HP dw3 0 0. Qed.
Lemma e_T : TP u1 u2 u3 n11 n22 n33 = dt Tt. Proof. unfold TP,Tt,g1',g2',g3'. G. Qed.
Lemma e_J : JP u1 u2 u3 a1 a2 k k3 w c2 cd r12 r13 r23 a12 a13 b12 b23 c13 c23 n11 n22 n33 n12 n13 n23 = J t1 t2 t3 u1 u2 u3 P1 P2 P3 a1 a2 k k3 w c2 cd.
Proof. unfold JP,be,FP,dFP,bP. rewrite e_dQ1,e_dQ2,e_dw3,e_Q1,e_Q2,e_w3,e_T,e_3,e_s,e_d3,e_dr. unfold J.
 assert (Ew: UP u1 u2 u3 r12 r13 r23 = Uu t1 t2 t3 u1 u2 u3) by reflexivity. rewrite Ew.
 assert (Eb: -((a1*r12+k*t3+(a2*r12+k*t3))/(u1*u2*r12^2)+(a1*r12+k*t3-k3*t3)/(u1*u3*r13^2)+(a2*r12+k*t3-k3*t3)/(u2*u3*r23^2))/(r12*w) = bb t1 t2 t3 u1 u2 u3 a1 a2 k k3 w) by reflexivity. rewrite Eb.
 assert (Ef: (a1*P1+a2*P2)/w+(k*t3*(P1+P2)-k3*(t3*P3))/(r12*w) = Ff t1 t2 t3 P1 P2 P3 a1 a2 k k3 w) by (unfold Ff,r12; field; lra). rewrite Ef.
 f_equal. f_equal. f_equal. f_equal. unfold dFf. unfold r12. generalize (dt dP1) (dt dP2) (dt dP3) (dt dt1) (dt dt2) (dt dt3). intros. field. lra. Qed.
End Tri.

(* parametres du cas general ; h=u1+u2 *)
Section Gen.
Variables u1 u2 u3 : R.
Definition Hh := u1+u2.
Definition A1 := (4*Hh+u3)*(Hh+4*u3)*u2. Definition A2 := (4*Hh+u3)*(Hh+4*u3)*u1. Definition Ka := 5*Hh*(Hh+4*u3)*Hh.
Definition K3 := Ka+25*Hh*u3*u3. Definition Ww := 5*Hh*(Hh+4*u3). Definition Cc := u1*u2. Definition Cd := 16*Hh*Hh.
Lemma J_nonpos t1 t2 t3 P1 P2 P3 : 0<t1->0<t2->0<t3->0<u1->0<u2->0<u3->u2<=u1->u3<=u1->
  J t1 t2 t3 u1 u2 u3 P1 P2 P3 A1 A2 Ka K3 Ww Cc Cd <= 0 /\ bb t1 t2 t3 u1 u2 u3 A1 A2 Ka K3 Ww + Cc/Cd*u3*Uu t1 t2 t3 u1 u2 u3/(t1+t2+t3) <= 0.
Proof. intros H1 H2 H3 U1 U2 U3 L2 L3. destruct (cle_gen t1 t2 t3 u1 u2 u3 P1 P2 P3 H1 H2 H3 U1 U2 U3 L2 L3) as [N B].
 assert (W: 0<Ww) by (unfold Ww,Hh; repeat apply Rmult_lt_0_compat; lra). assert (D: 0<Cd) by (unfold Cd,Hh; repeat apply Rmult_lt_0_compat; lra).
 assert (E: forall n, (n<16)%nat -> st t1 t2 t3 u1 u2 u3 P1 P2 P3 gen n = rg t1 t2 t3 u1 u2 u3 P1 P2 P3 A1 A2 Ka K3 Ww Cc Cd n).
 { intros n Hn. do 9 (destruct n as [|n]; [reflexivity|]). do 7 (destruct n as [|n]; [cbv [st rg gen hh Cle.u1 Cle.u2 Cle.u3 re A1 A2 Ka K3 Ww Cc Cd Hh]; ring|]). exfalso; lia. }
 rewrite (re_ext16 _ _ NN bNN E) in N. rewrite (re_ext16 _ _ BB bBB E) in B.
 rewrite NN_eq in N by assumption. rewrite BB_eq in B by assumption. split.
 - match type of N with 0 <= -?j*?d => assert (0<d) by (repeat (assumption || lra || apply pow_lt || apply Rmult_lt_0_compat)) end. nra.
 - match type of B with 0 <= -?j*?d => assert (0<d) by (repeat (assumption || lra || apply pow_lt || apply Rmult_lt_0_compat)) end. nra. Qed.
End Gen.

(* un etat du plan : d12=(ax,ay)=q1-q2, d13=(bx,by_)=q1-q3, impulsions p1,p2 ; p3=-p1-p2 *)
Record etat := E { ax:R; ay:R; bx:R; by_:R; px:R; py:R; qx:R; qy:R }.
Section Vec. Variable e : etat.
Definition gx := bx e-ax e. Definition gy := by_ e-ay e. Definition rx := -px e-qx e. Definition ry := -py e-qy e.
Definition R12 := sqrt (ax e^2+ay e^2). Definition R13 := sqrt (bx e^2+by_ e^2). Definition R23 := sqrt (gx^2+gy^2).
Definition va12 := px e*ax e+py e*ay e. Definition va13 := px e*bx e+py e*by_ e.
Definition vb12 := -(qx e*ax e+qy e*ay e). Definition vb23 := qx e*gx+qy e*gy.
Definition vc13 := -(rx*bx e+ry*by_ e). Definition vc23 := -(rx*gx+ry*gy).
Definition v11 := px e^2+py e^2. Definition v22 := qx e^2+qy e^2. Definition v33 := rx^2+ry^2.
Definition v12 := px e*qx e+py e*qy e. Definition v13 := px e*rx+py e*ry. Definition v23 := qx e*rx+qy e*ry.
Definition cross := ax e*by_ e-ay e*bx e.
Definition Lz := bx e*py e-by_ e*px e+gx*qy e-gy*qx e. (* moment cinetique *)
Definition JV u1 u2 u3 a1 a2 k k3 w c2 cd := JP u1 u2 u3 a1 a2 k k3 w c2 cd R12 R13 R23 va12 va13 vb12 vb23 vc13 vc23 v11 v22 v33 v12 v13 v23.
End Vec.
Lemma tri_strict x y z t : 0 < x^2+y^2 -> 0 < z^2+t^2 -> x*t-y*z <> 0 -> sqrt ((z-x)^2+(t-y)^2) < sqrt (x^2+y^2)+sqrt (z^2+t^2).
Proof. intros H1 H2 H. set (A := sqrt (x^2+y^2)). set (B := sqrt (z^2+t^2)).
 assert (HA: 0<A) by (now apply sqrt_lt_R0). assert (HB: 0<B) by (now apply sqrt_lt_R0).
 assert (EA: A*A=x^2+y^2) by (apply sqrt_sqrt; lra). assert (EB: B*B=z^2+t^2) by (apply sqrt_sqrt; lra).
 rewrite <- (sqrt_square (A+B)) by lra. apply sqrt_lt_1_alt. split. pose proof (pow2_ge_0 (z-x)); pose proof (pow2_ge_0 (t-y)); lra.
 assert (0 < (x*t-y*z)^2) by (apply pow2_gt_0; auto).
 assert ((x*z+y*t)^2 < (A*B)^2) by (replace ((A*B)^2) with ((A*A)*(B*B)) by ring; rewrite EA, EB; nra).
 assert (0<A*B) by nra. assert (-(A*B) < x*z+y*t). { destruct (Rlt_or_le (-(A*B)) (x*z+y*t)); auto. nra. } nra. Qed.
Lemma sqp x y : (x=0 -> y=0 -> False) -> 0 < x^2+y^2.
Proof. intro H. pose proof (pow2_ge_0 x). pose proof (pow2_ge_0 y). destruct (Req_dec x 0) as [h|h].
 - assert (y<>0) by (intro; auto). pose proof (pow2_gt_0 y H2). lra.
 - pose proof (pow2_gt_0 x h). lra. Qed.
Section Noncol.
Variable e : etat. Hypothesis N : cross e <> 0. Hypothesis L0 : Lz e = 0.
Lemma pos12 : 0 < ax e^2+ay e^2. Proof. apply sqp; intros h h'. apply N; unfold cross; rewrite h,h'; ring. Qed.
Lemma pos13 : 0 < bx e^2+by_ e^2. Proof. apply sqp; intros h h'. apply N; unfold cross; rewrite h,h'; ring. Qed.
Lemma pos23 : 0 < gx e^2+gy e^2. Proof. apply sqp; unfold gx,gy; intros h h'. apply N; unfold cross. replace (bx e) with (ax e) by lra; replace (by_ e) with (ay e) by lra; ring. Qed.
Lemma t3p : R12 e < R13 e+R23 e.
Proof. pose proof (tri_strict (bx e) (by_ e) (gx e) (gy e) pos13 pos23) as T. unfold R12,R13,R23. replace (ax e^2+ay e^2) with ((gx e-bx e)^2+(gy e-by_ e)^2) by (unfold gx,gy; ring). apply T. intro Q; apply N; unfold cross; unfold gx,gy in Q; lra. Qed.
Lemma t1p : R23 e < R12 e+R13 e.
Proof. unfold R12,R13,R23,gx,gy. apply tri_strict; auto using pos12,pos13. Qed.
Lemma t2p : R13 e < R12 e+R23 e.
Proof. pose proof (tri_strict (-ax e) (-ay e) (gx e) (gy e)) as T. unfold R12,R13,R23. replace (ax e^2+ay e^2) with ((-ax e)^2+(-ay e)^2) by ring. replace (bx e^2+by_ e^2) with ((gx e- -ax e)^2+(gy e- -ay e)^2) by (unfold gx,gy; ring).
 apply T. pose proof pos12; nra. apply pos23. intro Q; apply N; unfold cross; unfold gx,gy in Q; lra. Qed.
Theorem JV_noncol u1 u2 u3 : 0<u1->0<u2->0<u3->u2<=u1->u3<=u1->
  JV e u1 u2 u3 (A1 u1 u2 u3) (A2 u1 u2 u3) (Ka u1 u2 u3) (K3 u1 u2 u3) (Ww u1 u2 u3) (Cc u1 u2) (Cd u1 u2) <= 0
  /\ be u1 u2 u3 (A1 u1 u2 u3) (A2 u1 u2 u3) (Ka u1 u2 u3) (K3 u1 u2 u3) (Ww u1 u2 u3) (Cc u1 u2) (Cd u1 u2) (R12 e) (R13 e) (R23 e) <= 0.
Proof. intros U1 U2 U3 L2 L3.
 pose proof pos12 as p12. pose proof pos13 as p13. pose proof pos23 as p23.
 assert (Q12: 0<R12 e) by (now apply sqrt_lt_R0). assert (Q13: 0<R13 e) by (now apply sqrt_lt_R0). assert (Q23: 0<R23 e) by (now apply sqrt_lt_R0).
 assert (S12': R12 e^2=ax e^2+ay e^2) by (unfold R12; rewrite pow2_sqrt; lra). assert (S13': R13 e^2=bx e^2+by_ e^2) by (unfold R13; rewrite pow2_sqrt; lra). assert (S23': R23 e^2=gx e^2+gy e^2) by (unfold R23; rewrite pow2_sqrt; lra).
 pose proof t1p as h1. pose proof t2p as h2. pose proof t3p as h3.
 set (t1 := (R12 e+R13 e-R23 e)/2). set (t2 := (R12 e+R23 e-R13 e)/2). set (t3 := (R13 e+R23 e-R12 e)/2).
 assert (z1: 0<t1) by (unfold t1; lra). assert (z2: 0<t2) by (unfold t2; lra). assert (z3: 0<t3) by (unfold t3; lra).
 assert (r1: R12 e = t1+t2) by (unfold t1,t2; field). assert (r2: R13 e = t1+t3) by (unfold t1,t3; field). assert (r3: R23 e = t2+t3) by (unfold t2,t3; field).
 (* p1 = S12 e12 + S13 e13, p2 = -S12 e12 + S23 e23 *)
 set (S12 := (px e*by_ e-py e*bx e)/cross e*R12 e). set (S13 := (ax e*py e-ay e*px e)/cross e*R13 e).
 set (S23 := ((qx e*ay e-qy e*ax e)/ -cross e)*R23 e).
 assert (V1: px e = S12/R12 e*ax e+S13/R13 e*bx e) by (unfold S12,S13,cross in *; field; repeat split; try lra; auto).
 assert (V2: py e = S12/R12 e*ay e+S13/R13 e*by_ e) by (unfold S12,S13,cross in *; field; repeat split; try lra; auto).
 assert (I: forall x y, x*cross e = y*cross e -> x = y) by (intros x y Hxy; apply Rmult_eq_reg_r with (cross e); auto).
 assert (V3: qx e = -(S12/R12 e)*ax e+S23/R23 e*gx e).
 { apply I. replace (S12/R12 e) with ((px e*by_ e-py e*bx e)/cross e) by (unfold S12; field; split; auto; lra). replace (S23/R23 e) with ((qx e*ay e-qy e*ax e)/ -cross e) by (unfold S23; field; split; auto; lra).
   assert (Z0: qx e*cross e+(px e*by_ e-py e*bx e)*ax e+(qx e*ay e-qy e*ax e)*gx e = -ax e*Lz e) by (unfold cross,Lz,gx,gy; ring). rewrite L0 in Z0.
   transitivity (-(px e*by_ e-py e*bx e)*ax e-(qx e*ay e-qy e*ax e)*gx e). lra. field; auto. }
 assert (V4: qy e = -(S12/R12 e)*ay e+S23/R23 e*gy e).
 { apply I. replace (S12/R12 e) with ((px e*by_ e-py e*bx e)/cross e) by (unfold S12; field; split; auto; lra). replace (S23/R23 e) with ((qx e*ay e-qy e*ax e)/ -cross e) by (unfold S23; field; split; auto; lra).
   assert (Z0: qy e*cross e+(px e*by_ e-py e*bx e)*ay e+(qx e*ay e-qy e*ax e)*gy e = -ay e*Lz e) by (unfold cross,Lz,gx,gy; ring). rewrite L0 in Z0.
   transitivity (-(px e*by_ e-py e*bx e)*ay e-(qx e*ay e-qy e*ax e)*gy e). lra. field; auto. }
 clearbody S12 S13 S23.
 assert (K1: ax e*bx e+ay e*by_ e = (R12 e^2+R13 e^2-R23 e^2)/2) by (rewrite S12',S13',S23'; unfold gx,gy; field).
 assert (K2: -(ax e*gx e+ay e*gy e) = (R12 e^2+R23 e^2-R13 e^2)/2) by (rewrite S12',S13',S23'; unfold gx,gy; field).
 assert (K3': bx e*gx e+by_ e*gy e = (R13 e^2+R23 e^2-R12 e^2)/2) by (rewrite S12',S13',S23'; unfold gx,gy; field).
 (* tous les produits scalaires *)
 set (X:=S12/R12 e) in *. set (Y:=S13/R13 e) in *. set (Z:=S23/R23 e) in *.
 assert (V5: rx e = -Y*bx e-Z*gx e) by (unfold rx; rewrite V1,V3; ring). assert (V6: ry e = -Y*by_ e-Z*gy e) by (unfold ry; rewrite V2,V4; ring).
 set (d12 := ax e*bx e+ay e*by_ e) in *. set (d23 := ax e*gx e+ay e*gy e) in *. set (d13 := bx e*gx e+by_ e*gy e) in *.
 assert (B1: va12 e = X*R12 e^2+Y*d12) by (unfold va12; rewrite V1,V2,S12'; unfold d12; ring).
 assert (B2: va13 e = X*d12+Y*R13 e^2) by (unfold va13; rewrite V1,V2,S13'; unfold d12; ring).
 assert (B3: vb12 e = X*R12 e^2-Z*d23) by (unfold vb12; rewrite V3,V4,S12'; unfold d23; ring).
 assert (B4: vb23 e = -X*d23+Z*R23 e^2) by (unfold vb23; rewrite V3,V4,S23'; unfold d23; ring).
 assert (B5: vc13 e = Y*R13 e^2+Z*d13) by (unfold vc13; rewrite V5,V6,S13'; unfold d13; ring).
 assert (B6: vc23 e = Y*d13+Z*R23 e^2) by (unfold vc23; rewrite V5,V6,S23'; unfold d13; ring).
 assert (B7: v11 e = X^2*R12 e^2+Y^2*R13 e^2+2*X*Y*d12) by (unfold v11; rewrite V1,V2,S12',S13'; unfold d12; ring).
 assert (B8: v22 e = X^2*R12 e^2+Z^2*R23 e^2-2*X*Z*d23) by (unfold v22; rewrite V3,V4,S12',S23'; unfold d23; ring).
 assert (B9: v33 e = Y^2*R13 e^2+Z^2*R23 e^2+2*Y*Z*d13) by (unfold v33; rewrite V5,V6,S13',S23'; unfold d13; ring).
 assert (B10: v12 e = -X^2*R12 e^2+X*Z*d23-X*Y*d12+Y*Z*d13) by (unfold v12; rewrite V1,V2,V3,V4,S12'; unfold d12,d23,d13; ring).
 assert (B11: v13 e = -Y^2*R13 e^2-Y*Z*d13-X*Y*d12-X*Z*d23) by (unfold v13; rewrite V1,V2,V5,V6,S13'; unfold d12,d23,d13; ring).
 assert (B12: v23 e = -Z^2*R23 e^2-Y*Z*d13+X*Z*d23+X*Y*d12) by (unfold v23; rewrite V3,V4,V5,V6,S23'; unfold d12,d23,d13; ring).
 assert (K2': d23 = -((R12 e^2+R23 e^2-R13 e^2)/2)) by lra.
 unfold JV. rewrite B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,K1,K2',K3'. unfold X,Y,Z. rewrite r1,r2,r3 in *.
 clear B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 V1 V2 V3 V4 V5 V6 S12' S13' S23' K1 K2 K2' K3'. clearbody t1 t2 t3. clear X Y Z d12 d13 d23 h1 h2 h3 p12 p13 p23 Q12 Q13 Q23.
 assert (W: 0<Ww u1 u2 u3) by (unfold Ww,Hh; repeat apply Rmult_lt_0_compat; lra). assert (Dd: 0<Cd u1 u2) by (unfold Cd,Hh; repeat apply Rmult_lt_0_compat; lra).
 destruct (J_nonpos u1 u2 u3 t1 t2 t3 (S12+S13) (S12+S23) (S13+S23) z1 z2 z3 U1 U2 U3 L2 L3) as [Ja Jb]. split.
 - rewrite <- (e_J u1 u2 u3 _ _ _ _ (Ww u1 u2 u3) (Cc u1 u2) (Cd u1 u2) t1 t2 t3 S12 S13 S23 z1 z2 z3 U1 U2 U3 W) in Ja.
   eapply Rle_trans; [|exact Ja]. apply Req_le. f_equal; field; lra.
 - unfold be,bP. unfold bb,Uu in Jb. unfold UP. rewrite (e_3 t1 t2 t3), (e_s t1 t2 t3). exact Jb. Qed.
End Noncol.
