(* Du triangle aux positions et vitesses dans le plan ; masses egales ; y compris les alignements ou 1 ou 2 est au milieu. *)
From Coq Require Import Reals Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Mecanique Forme2.
Open Scope R_scope.
Section Sym.
Variables t1 t2 t3 P1 P2 P3 : R. Hypotheses (H1:0<t1) (H2:0<t2) (H3:0<t3).
Lemma sT : Tt t2 t1 t3 1 1 1 P2 P1 P3 = Tt t1 t2 t3 1 1 1 P1 P2 P3. Proof. unfold Tt,g1',g2',g3'. field. repeat split; lra. Qed.
Lemma s1 : dt1 t2 t1 t3 1 1 1 P2 P1 P3 = dt2 t1 t2 t3 1 1 1 P1 P2 P3. Proof. unfold dt1,dt2. field. repeat split; lra. Qed.
Lemma s2 : dt2 t2 t1 t3 1 1 1 P2 P1 P3 = dt1 t1 t2 t3 1 1 1 P1 P2 P3. Proof. unfold dt1,dt2. field. repeat split; lra. Qed.
Lemma s3 : dt3 t2 t1 t3 1 1 1 P2 P1 P3 = dt3 t1 t2 t3 1 1 1 P1 P2 P3. Proof. unfold dt3. field. repeat split; lra. Qed.
Lemma sp1 : dP1 t2 t1 t3 1 1 1 P2 P1 P3 = dP2 t1 t2 t3 1 1 1 P1 P2 P3. Proof. unfold dP1,dP2,g1',g2',g3'. field. repeat split; lra. Qed.
Lemma sp2 : dP2 t2 t1 t3 1 1 1 P2 P1 P3 = dP1 t1 t2 t3 1 1 1 P1 P2 P3. Proof. unfold dP1,dP2,g1',g2',g3'. field. repeat split; lra. Qed.
Lemma sp3 : dP3 t2 t1 t3 1 1 1 P2 P1 P3 = dP3 t1 t2 t3 1 1 1 P1 P2 P3. Proof. unfold dP3,g1',g2',g3'. field. repeat split; lra. Qed.
Lemma sF : dF3 t2 t1 t3 P2 P1 P3 = dF3 t1 t2 t3 P1 P2 P3.
Proof. unfold dF3. cbv zeta. rewrite s1,s2,s3,sp1,sp2,sp3. generalize (dt1 t1 t2 t3 1 1 1 P1 P2 P3) (dt2 t1 t2 t3 1 1 1 P1 P2 P3) (dt3 t1 t2 t3 1 1 1 P1 P2 P3) (dP1 t1 t2 t3 1 1 1 P1 P2 P3) (dP2 t1 t2 t3 1 1 1 P1 P2 P3) (dP3 t1 t2 t3 1 1 1 P1 P2 P3). intros. unfold dFw,dNw,Fw. field. lra. Qed.
Lemma cle2a : t2<=t1 -> Tt t1 t2 t3 1 1 1 P1 P2 P3 <= Uu t1 t2 t3 1 1 1 -> dF3 t1 t2 t3 P1 P2 P3 <= -(1/64)*((t1+t2)/(t1+t2+t3)^2)*(Uu t1 t2 t3 1 1 1+P3^2).
Proof. intros L E. pose proof (psi_ge t1 t2 t3 P1 P2 P3 H1 H2 H3 L E) as p. pose proof (lien t1 t2 t3 P1 P2 P3 H1 H2 H3) as l.
 match type of l with _ = ?n/?d => assert (0<=n/d) end. { apply Rmult_le_pos; auto. apply Rlt_le,Rinv_0_lt_compat. repeat apply Rmult_lt_0_compat; try lra; apply pow_lt; repeat apply Rmult_lt_0_compat; lra. } lra. Qed.
End Sym.
Theorem cle2 t1 t2 t3 P1 P2 P3 : 0<t1->0<t2->0<t3-> Tt t1 t2 t3 1 1 1 P1 P2 P3 <= Uu t1 t2 t3 1 1 1 -> dF3 t1 t2 t3 P1 P2 P3 <= -(1/64)*((t1+t2)/(t1+t2+t3)^2)*(Uu t1 t2 t3 1 1 1+P3^2).
Proof. intros H1 H2 H3 E. destruct (Rle_dec t2 t1) as [L|L]. now apply cle2a. rewrite <- sF by auto. rewrite <- (swap_U t1 t2 t3), (Rplus_comm t1 t2). apply cle2a; auto; try lra. rewrite sT,swap_U; auto. Qed.

Section Prim.
Variables u1 u2 u3 : R.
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
Definition wA := (r13*a12+r12*a13)/(2*sp). Definition wB := (r23*b12+r12*b23)/(2*sp). Definition Q3 := Pval r13 r23 c13 c23 sp T3.
Definition dwA := ((dr13*a12+r13*da12+dr12*a13+r12*da13)*sp-(r13*a12+r12*a13)*dsp)/(2*sp^2).
Definition dwB := ((dr23*b12+r23*db12+dr12*b23+r12*db23)*sp-(r23*b12+r12*b23)*dsp)/(2*sp^2).
Definition dQ3 := dPval r13 r23 c13 c23 sp T3 dr13 dr23 dc13 dc23 dsp (dsp-dr12).
Definition FV := Fw T1 T2 sp wA wB Q3.
Definition dFV := dFw T1 T2 sp wA wB Q3 (dsp-dr23) (dsp-dr13) dsp dwA dwB dQ3.
Definition UP := 1/(u1*u2*r12)+1/(u1*u3*r13)+1/(u2*u3*r23).
Definition TP := (u1*n11+u2*n22+u3*n33)/2.
End Prim.
Section Tri. (* impulsions le long des cotes *)
Variables u1 u2 u3 t1 t2 t3 S12 S13 S23 : R.
Hypotheses (H1:0<t1) (H2:0<t2) (H3:0<t3) (U1:0<u1) (U2:0<u2) (U3:0<u3).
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
Lemma e_wA : wA r12 r13 r23 a12 a13 = t1*P1. Proof. unfold wA; G. Qed.
Lemma e_wB : wB r12 r13 r23 b12 b23 = t2*P2. Proof. unfold wB; G. Qed.
Lemma e_Q3 : Q3 r12 r13 r23 c13 c23 = P3. Proof. unfold Q3,Pval; G. Qed.
Notation D12 := (dr12 u1 u2 r12 a12 b12). Notation D13 := (dr13 u1 u3 r13 a13 c13). Notation D23 := (dr23 u2 u3 r23 b23 c23).
Notation DS := (dsp u1 u2 u3 r12 r13 r23 a12 a13 b12 b23 c13 c23).
Notation dt f := (f t1 t2 t3 u1 u2 u3 P1 P2 P3).
Lemma e_d1 : DS-D23 = dt dt1. Proof. G. Qed.
Lemma e_d2 : DS-D13 = dt dt2. Proof. G. Qed.
Lemma e_ds : DS = dt dt1+dt dt2+dt dt3. Proof. G. Qed.
Ltac HP a := unfold a,dP1,dP2,dP3,dPval,g1',g2',g3'; G.
Lemma e_dwA : dwA u1 u2 u3 r12 r13 r23 a12 a13 b12 b23 c13 c23 n11 n12 n13 = dt dt1*P1+t1*dt dP1. Proof. HP dwA. Qed.
Lemma e_dwB : dwB u1 u2 u3 r12 r13 r23 a12 a13 b12 b23 c13 c23 n22 n12 n23 = dt dt2*P2+t2*dt dP2. Proof. HP dwB. Qed.
Lemma e_dQ3 : dQ3 u1 u2 u3 r12 r13 r23 a12 a13 b12 b23 c13 c23 n33 n13 n23 = dt dP3. Proof. HP dQ3. Qed.
Lemma e_T : TP u1 u2 u3 n11 n22 n33 = dt Tt. Proof. unfold TP,Tt,g1',g2',g3'. G. Qed.
End Tri.
