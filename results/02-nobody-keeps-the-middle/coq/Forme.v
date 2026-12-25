(* Lien entre dF/dt (formules de Mecanique) et la forme polynomiale NN. *)
From Coq Require Import Reals Lra Lia Psatz. Require Import Moteur Cle Mecanique.
Open Scope R_scope.
Section S.
Variables t1 t2 t3 u1 u2 u3 P1 P2 P3 a1 a2 k k3 w c2 cd : R.
Hypotheses (H1:0<t1) (H2:0<t2) (H3:0<t3) (U1:0<u1) (U2:0<u2) (U3:0<u3) (W:0<w) (CD:0<cd).
Definition rg (n:nat) : R := match n with 0=>t1|1=>t2|2=>t3|3=>u1|4=>u2|5=>u3|6=>P1|7=>P2|8=>P3|9=>a1|10=>a2|11=>k|12=>k3|13=>w|14=>c2|15=>cd|_=>0%R end%nat.
Let r12 := t1+t2. Let r13 := t1+t3. Let r23 := t2+t3. Let s := t1+t2+t3.
Definition g1' := t2*t3*(P2-P3)^2+s*t1*P1^2.
Definition g2' := t1*t3*(P1-P3)^2+s*t2*P2^2.
Definition g3' := t1*t2*(P1-P2)^2+s*t3*P3^2.
Definition Uu := 1/(u1*u2*r12)+1/(u1*u3*r13)+1/(u2*u3*r23).
Definition Tt := (u1*g1'/(r12*r13)+u2*g2'/(r12*r23)+u3*g3'/(r13*r23))/2.
Definition dt1 := u1*(s*t1*P1)/(r12*r13)+u2*(t1*t3*(P1-P3))/(r12*r23)+u3*(t1*t2*(P1-P2))/(r13*r23).
Definition dt2 := u2*(s*t2*P2)/(r12*r23)+u1*(t2*t3*(P2-P3))/(r12*r13)+u3*(t1*t2*(P2-P1))/(r13*r23).
Definition dt3 := u3*(s*t3*P3)/(r13*r23)+u1*(t2*t3*(P3-P2))/(r12*r13)+u2*(t1*t3*(P3-P1))/(r12*r23).
Definition dP1 := -(1/2)*(u1*(((s+t1)*P1^2)*(r12*r13)-g1'*(r12+r13))/(r12*r13)^2+u2*((t3*(P1-P3)^2+t2*P2^2)*(r12*r23)-g2'*r23)/(r12*r23)^2+u3*((t2*(P1-P2)^2+t3*P3^2)*(r13*r23)-g3'*r23)/(r13*r23)^2)-1/(u1*u2*r12^2)-1/(u1*u3*r13^2).
Definition dP2 := -(1/2)*(u2*(((s+t2)*P2^2)*(r12*r23)-g2'*(r12+r23))/(r12*r23)^2+u1*((t3*(P2-P3)^2+t1*P1^2)*(r12*r13)-g1'*r13)/(r12*r13)^2+u3*((t1*(P1-P2)^2+t3*P3^2)*(r13*r23)-g3'*r13)/(r13*r23)^2)-1/(u1*u2*r12^2)-1/(u2*u3*r23^2).
Definition dP3 := -(1/2)*(u3*(((s+t3)*P3^2)*(r13*r23)-g3'*(r13+r23))/(r13*r23)^2+u1*((t2*(P2-P3)^2+t1*P1^2)*(r12*r13)-g1'*r12)/(r12*r13)^2+u2*((t1*(P1-P3)^2+t2*P2^2)*(r12*r23)-g2'*r12)/(r12*r23)^2)-1/(u1*u3*r13^2)-1/(u2*u3*r23^2).
Definition Ff := (a1*P1+a2*P2)/w + t3/r12*(k*(P1+P2)-k3*P3)/w.
Definition dFf := (a1*dP1+a2*dP2)/w + (dt3*r12-t3*(dt1+dt2))/r12^2*(k*(P1+P2)-k3*P3)/w + t3/r12*(k*(dP1+dP2)-k3*dP3)/w.
Definition bb := -(((a1*r12+k*t3)+(a2*r12+k*t3))/(u1*u2*r12^2)+((a1*r12+k*t3)-k3*t3)/(u1*u3*r13^2)+((a2*r12+k*t3)-k3*t3)/(u2*u3*r23^2))/(r12*w).
Definition J := Uu*(dFf-bb+c2/cd*Ff^2/s)+(bb+c2/cd*u3*Uu/s)*Tt.
Ltac C := repeat (progress cbv [re rg NN BB NT NS NB NU nP x1 x2 x3 y1 y2 y3 lin n1 n2 n3 g1p1 g1p2 g1p3 g2p1 g2p2 g2p3 g3p1 g3p2 g3p3 g1t1 g1t2 g1t3 g2t1 g2t2 g2t3 g3t1 g3t2 g3t3 g1 g2 g3 d12 d13 d23 sq two Cle.s Cle.r12 Cle.r13 Cle.r23 Cle.t1 Cle.t2 Cle.t3 Cle.u1 Cle.u2 Cle.u3 p1 p2 p3 Cle.a1 Cle.a2 Cle.k Cle.k3 Cle.w Cle.c2 Cle.cd]).
Lemma BB_eq : re rg BB = -(bb+c2/cd*u3*Uu/s)*(r12^3*r13^2*r23^2*(u1*u2*u3)*w*cd*s).
Proof. C. unfold bb,Uu,s,r12,r13,r23. field. repeat split; lra. Qed.
Lemma NN_eq : re rg NN = -J*(2*r12*r13*r23*(u1*u2*u3)*(r12^3*r13^2*r23^2)*w^2*cd*s).
Proof. C. unfold J,bb,Uu,Tt,Ff,dFf,dt1,dt2,dt3,dP1,dP2,dP3,g1',g2',g3',s,r12,r13,r23. Time field. repeat split; lra. Time Qed.
End S.
