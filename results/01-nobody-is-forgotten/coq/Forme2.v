(* Niveau « triangle » : la quantite F, sa derivee calculee par les equations du mouvement, et l'inegalite cle pour t1,t2,t3>0. *)
From Coq Require Import Reals ZArith List Bool Lra Lia Psatz Ring_polynom.
Require Import Moteur Psi Donnees Elim Grand Reel Sous. Import ListNotations. Open Scope R_scope.
Section T.
Variables t1 t2 t3 u1 u2 u3 P1 P2 P3 : R.
Definition g1' := t2*t3*(P2-P3)^2+(t1+t2+t3)*t1*P1^2.
Definition g2' := t1*t3*(P1-P3)^2+(t1+t2+t3)*t2*P2^2.
Definition g3' := t1*t2*(P1-P2)^2+(t1+t2+t3)*t3*P3^2.
Definition Uu := 1/(u1*u2*(t1+t2))+1/(u1*u3*(t1+t3))+1/(u2*u3*(t2+t3)).
Definition Tt := (u1*g1'/((t1+t2)*(t1+t3))+u2*g2'/((t1+t2)*(t2+t3))+u3*g3'/((t1+t3)*(t2+t3)))/2.
Definition dt1 := u1*((t1+t2+t3)*t1*P1)/((t1+t2)*(t1+t3))+u2*(t1*t3*(P1-P3))/((t1+t2)*(t2+t3))+u3*(t1*t2*(P1-P2))/((t1+t3)*(t2+t3)).
Definition dt2 := u2*((t1+t2+t3)*t2*P2)/((t1+t2)*(t2+t3))+u1*(t2*t3*(P2-P3))/((t1+t2)*(t1+t3))+u3*(t1*t2*(P2-P1))/((t1+t3)*(t2+t3)).
Definition dt3 := u3*((t1+t2+t3)*t3*P3)/((t1+t3)*(t2+t3))+u1*(t2*t3*(P3-P2))/((t1+t2)*(t1+t3))+u2*(t1*t3*(P3-P1))/((t1+t2)*(t2+t3)).
Definition dP1 := -(1/2)*(u1*((((t1+t2+t3)+t1)*P1^2)*((t1+t2)*(t1+t3))-g1'*((t1+t2)+(t1+t3)))/((t1+t2)*(t1+t3))^2+u2*((t3*(P1-P3)^2+t2*P2^2)*((t1+t2)*(t2+t3))-g2'*(t2+t3))/((t1+t2)*(t2+t3))^2+u3*((t2*(P1-P2)^2+t3*P3^2)*((t1+t3)*(t2+t3))-g3'*(t2+t3))/((t1+t3)*(t2+t3))^2)-1/(u1*u2*(t1+t2)^2)-1/(u1*u3*(t1+t3)^2).
Definition dP2 := -(1/2)*(u2*((((t1+t2+t3)+t2)*P2^2)*((t1+t2)*(t2+t3))-g2'*((t1+t2)+(t2+t3)))/((t1+t2)*(t2+t3))^2+u1*((t3*(P2-P3)^2+t1*P1^2)*((t1+t2)*(t1+t3))-g1'*(t1+t3))/((t1+t2)*(t1+t3))^2+u3*((t1*(P1-P2)^2+t3*P3^2)*((t1+t3)*(t2+t3))-g3'*(t1+t3))/((t1+t3)*(t2+t3))^2)-1/(u1*u2*(t1+t2)^2)-1/(u2*u3*(t2+t3)^2).
Definition dP3 := -(1/2)*(u3*((((t1+t2+t3)+t3)*P3^2)*((t1+t3)*(t2+t3))-g3'*((t1+t3)+(t2+t3)))/((t1+t3)*(t2+t3))^2+u1*((t2*(P2-P3)^2+t1*P1^2)*((t1+t2)*(t1+t3))-g1'*(t1+t2))/((t1+t2)*(t1+t3))^2+u2*((t1*(P1-P3)^2+t2*P2^2)*((t1+t2)*(t2+t3))-g2'*(t1+t2))/((t1+t2)*(t2+t3))^2)-1/(u1*u3*(t1+t3)^2)-1/(u2*u3*(t2+t3)^2).
End T.
(* F en fonction de t, w1=t1P1, w2=t2P2, P3 (reguliere quand t1=0 ou t2=0), et sa derivee *)
Definition Fw (t1 t2 s w1 w2 P3:R) := (s*(8*s^2+35*t1*t2+4*(t1^2+t2^2))*P3-(25*t2*s+48*t1*t2+20*t1^2)*w1-(25*t1*s+48*t1*t2+20*t2^2)*w2+6*(t1+t2)*s*w1*w2*P3)/(8*s^3).
Definition dNw (t1 t2 s w1 w2 P3 d1 d2 ds e1 e2 e3:R) := (ds*(8*s^2+35*t1*t2+4*(t1^2+t2^2))+s*(16*s*ds+35*(d1*t2+t1*d2)+8*(t1*d1+t2*d2)))*P3+s*(8*s^2+35*t1*t2+4*(t1^2+t2^2))*e3
 -(25*(d2*s+t2*ds)+48*(d1*t2+t1*d2)+40*t1*d1)*w1-(25*t2*s+48*t1*t2+20*t1^2)*e1-(25*(d1*s+t1*ds)+48*(d1*t2+t1*d2)+40*t2*d2)*w2-(25*t1*s+48*t1*t2+20*t2^2)*e2
 +6*((d1+d2)*s*w1*w2*P3+(t1+t2)*ds*w1*w2*P3+(t1+t2)*s*e1*w2*P3+(t1+t2)*s*w1*e2*P3+(t1+t2)*s*w1*w2*e3).
Definition dFw (t1 t2 s w1 w2 P3 d1 d2 ds e1 e2 e3:R) := (dNw t1 t2 s w1 w2 P3 d1 d2 ds e1 e2 e3*s-3*ds*(8*s^3*Fw t1 t2 s w1 w2 P3))/(8*s^4).
Section Eq.
Variables t1 t2 t3 P1 P2 P3 : R. Hypotheses (H1:0<t1) (H2:0<t2) (H3:0<t3).
Let r := st6 t1 t2 t3 P1 P2 P3.
Let D := (t1+t2)*(t1+t3)*(t2+t3).
Ltac C l := cbn [re st6 r]; unfold l.
Lemma v_NT : re r NT = 2*Tt t1 t2 t3 1 1 1 P1 P2 P3*D.
Proof. unfold NT,Psi.g1,Psi.g2,Psi.g3,Psi.s,r12,r13,r23,Psi.sq,Psi.t1,Psi.t2,Psi.t3,p1,p2,p3,r. cbn [re st6]. unfold Tt,g1',g2',g3',D. field. repeat split; lra. Qed.
Lemma v_NU : re r NU = Uu t1 t2 t3 1 1 1*D.
Proof. unfold NU,r12,r13,r23,Psi.t1,Psi.t2,Psi.t3,r. cbn [re st6]. unfold Uu,D. field. repeat split; lra. Qed.
Lemma v_d1 : dt1 t1 t2 t3 1 1 1 P1 P2 P3 = re r d1/D.
Proof. unfold d1,Psi.s,r12,r13,r23,Psi.t1,Psi.t2,Psi.t3,p1,p2,p3,r. cbn [re st6]. unfold dt1,D. field. repeat split; lra. Qed.
Lemma v_d2 : dt2 t1 t2 t3 1 1 1 P1 P2 P3 = re r d2/D.
Proof. unfold d2,Psi.s,r12,r13,r23,Psi.t1,Psi.t2,Psi.t3,p1,p2,p3,r. cbn [re st6]. unfold dt2,D. field. repeat split; lra. Qed.
Lemma v_d3 : dt3 t1 t2 t3 1 1 1 P1 P2 P3 = re r d3/D.
Proof. unfold d3,Psi.s,r12,r13,r23,Psi.t1,Psi.t2,Psi.t3,p1,p2,p3,r. cbn [re st6]. unfold dt3,D. field. repeat split; lra. Qed.
Lemma v_P1 : dP1 t1 t2 t3 1 1 1 P1 P2 P3 = -(re r NA1+2*re r NB1)/(2*D^2).
Proof. unfold NA1,NB1,Psi.g1,Psi.g2,Psi.g3,Psi.s,r12,r13,r23,Psi.sq,Psi.t1,Psi.t2,Psi.t3,p1,p2,p3,r. cbn [re st6]. unfold dP1,g1',g2',g3',D. field. repeat split; lra. Qed.
Lemma v_P2 : dP2 t1 t2 t3 1 1 1 P1 P2 P3 = -(re r NA2+2*re r NB2)/(2*D^2).
Proof. unfold NA2,NB2,Psi.g1,Psi.g2,Psi.g3,Psi.s,r12,r13,r23,Psi.sq,Psi.t1,Psi.t2,Psi.t3,p1,p2,p3,r. cbn [re st6]. unfold dP2,g1',g2',g3',D. field. repeat split; lra. Qed.
Lemma v_P3 : dP3 t1 t2 t3 1 1 1 P1 P2 P3 = -(re r NA3+2*re r NB3)/(2*D^2).
Proof. unfold NA3,NB3,Psi.g1,Psi.g2,Psi.g3,Psi.s,r12,r13,r23,Psi.sq,Psi.t1,Psi.t2,Psi.t3,p1,p2,p3,r. cbn [re st6]. unfold dP3,g1',g2',g3',D. field. repeat split; lra. Qed.
Definition dF3 := let d1 := dt1 t1 t2 t3 1 1 1 P1 P2 P3 in let d2 := dt2 t1 t2 t3 1 1 1 P1 P2 P3 in let d3 := dt3 t1 t2 t3 1 1 1 P1 P2 P3 in
 dFw t1 t2 (t1+t2+t3) (t1*P1) (t2*P2) P3 d1 d2 (d1+d2+d3) (d1*P1+t1*dP1 t1 t2 t3 1 1 1 P1 P2 P3) (d2*P2+t2*dP2 t1 t2 t3 1 1 1 P1 P2 P3) (dP3 t1 t2 t3 1 1 1 P1 P2 P3).
Lemma lien : -dF3-(1/64)*((t1+t2)/(t1+t2+t3)^2)*(Uu t1 t2 t3 1 1 1+P3^2) = (re r Psi0+re r Psi2+re r Psi4)/(64*(t1+t2+t3)^4*D^2).
Proof. assert (PD: 0<D) by (unfold D; repeat apply Rmult_lt_0_compat; lra). unfold dF3. cbv zeta. rewrite v_d1,v_d2,v_d3,v_P1,v_P2,v_P3.
 assert (EU: Uu t1 t2 t3 1 1 1 = re r NU/D) by (rewrite v_NU; field; lra). rewrite EU.
 assert (ED: re r DD = D) by reflexivity.
 unfold Psi0,Psi2,Psi4,cub,dcub,lin,dlin,dc,dn1,dn2,dn3,n1,n2,n3,c,ds. cbn [re Psi.sq].
 change (re r Psi.s) with (t1+t2+t3). change (re r r12) with (t1+t2). change (re r Psi.t1) with t1. change (re r Psi.t2) with t2. change (re r p1) with P1. change (re r p2) with P2. change (re r p3) with P3. rewrite ?ED.
 unfold Psi.sq. cbn [re]. change (re r Psi.s) with (t1+t2+t3). change (re r Psi.t1) with t1. change (re r Psi.t2) with t2. change (re r p3) with P3. rewrite ?ED.
 set (x1 := re r d1). set (x2 := re r d2). set (x3 := re r d3). set (a1 := re r NA1). set (a2 := re r NA2). set (a3 := re r NA3). set (b1 := re r NB1). set (b2 := re r NB2). set (b3 := re r NB3). set (nu := re r NU).
 clearbody x1 x2 x3 a1 a2 a3 b1 b2 b3 nu. clear EU ED. clearbody D. unfold dFw,dNw,Fw. field. repeat split; lra. Time Qed.
Lemma eH : re r HH = re r Psi0*(re r NT)^2+2*re r NU*re r NT*re r Psi2+4*(re r NU)^2*re r Psi4.
Proof. unfold HH,Psi.sq. cbn [re]. ring. Qed.
Lemma eM : re r M2 = re r Psi0*re r NT+re r NU*re r Psi2.
Proof. unfold M2. cbn [re]. ring. Qed.
(* passage de T=U a T<=U *)
Lemma psi_ge : t2<=t1 -> Tt t1 t2 t3 1 1 1 P1 P2 P3 <= Uu t1 t2 t3 1 1 1 -> 0 <= re r Psi0+re r Psi2+re r Psi4.
Proof. intros L E. pose proof (HH_pos t1 t2 t3 P1 P2 P3 H2 L H3) as h. pose proof (M2_pos t1 t2 t3 P1 P2 P3 H2 L H3) as m. pose proof (Psi0_pos t1 t2 t3 P1 P2 P3 H2 L H3) as p. fold r in h,m,p. rewrite eH in h. rewrite eM in m.
 assert (PD: 0<D) by (unfold D; repeat apply Rmult_lt_0_compat; lra).
 assert (I: re r NT<=2*re r NU) by (rewrite v_NT,v_NU; nra).
 assert (PU: 0<re r NU). { unfold NU,r12,r13,r23,Psi.t1,Psi.t2,Psi.t3,r. cbn [re st6]. repeat apply Rplus_lt_0_compat; apply Rmult_lt_0_compat; lra. }
 set (a := re r Psi0) in *. set (b := re r Psi2) in *. set (d := re r Psi4) in *. set (nt := re r NT) in *. set (nu := re r NU) in *. clearbody a b d nt nu.
 assert (J: 0<=4*nu^2*(a+b+d)). { replace (4*nu^2*(a+b+d)) with ((a*nt^2+2*nu*nt*b+4*nu^2*d)+(2*nu-nt)*(2*(a*nt+nu*b)+a*(2*nu-nt))) by ring. apply Rplus_le_le_0_compat; auto. apply Rmult_le_pos; [lra|]. apply Rplus_le_le_0_compat; [lra|]. apply Rmult_le_pos; lra. }
 destruct (Rle_or_lt 0 (a+b+d)); auto. exfalso. assert (0<4*nu^2) by (apply Rmult_lt_0_compat; [lra|apply pow_lt; auto]). nra. Qed.
End Eq.
Lemma swap_U t1 t2 t3 : Uu t2 t1 t3 1 1 1 = Uu t1 t2 t3 1 1 1. Proof. unfold Uu,Rdiv. rewrite !Rmult_1_l. rewrite (Rplus_comm t2 t1). ring. Qed.
