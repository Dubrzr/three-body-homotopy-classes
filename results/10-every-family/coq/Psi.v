(* Deuxieme horloge, masses egales. F = (n1 P1+n2 P2+n3 P3+c P1 P2 P3)/(8 s^3). Numerateurs de -dF/dt - (1/64)(r12/s^2)(U+P3^2), en t1,t2,t3,P1,P2,P3. *)
From Coq Require Import Reals ZArith List Bool Lra Lia Psatz Ring_polynom.
Require Import Moteur. Import ListNotations. Open Scope R_scope.
Declare Scope e_scope. Delimit Scope e_scope with e. Bind Scope e_scope with ex.
Infix "+" := Ad : e_scope. Infix "-" := Su : e_scope. Infix "*" := Mu : e_scope.
Section Def. Open Scope e_scope.
Definition t1:=V 0. Definition t2:=V 1. Definition t3:=V 2. Definition p1:=V 3. Definition p2:=V 4. Definition p3:=V 5.
Definition k (z:Z) := C z.
Definition r12:=t1+t2. Definition r13:=t1+t3. Definition r23:=t2+t3. Definition s:=t1+t2+t3. Definition sq x := x*x.
Definition DD := r12*r13*r23.
Definition g1:=t2*t3*sq (p2-p3)+s*t1*sq p1. Definition g2:=t1*t3*sq (p1-p3)+s*t2*sq p2. Definition g3:=t1*t2*sq (p1-p2)+s*t3*sq p3.
Definition NT:=r23*g1+r13*g2+r12*g3. (* 2 T DD *)
Definition NU:=r13*r23+r12*r23+r12*r13. (* U DD *)
(* DD * derivee de t_i *)
Definition d1:=s*t1*p1*r23+t1*t3*(p1-p3)*r13+t1*t2*(p1-p2)*r12.
Definition d2:=s*t2*p2*r13+t2*t3*(p2-p3)*r23+t1*t2*(p2-p1)*r12.
Definition d3:=s*t3*p3*r12+t2*t3*(p3-p2)*r23+t1*t3*(p3-p1)*r13.
(* dP_i/dt = -(NAi + 2 NBi)/(2 DD^2) *)
Definition NA1:=((s+t1)*sq p1*r12*r13-g1*(r12+r13))*sq r23+((t3*sq (p1-p3)+t2*sq p2)*r12*r23-g2*r23)*sq r13+((t2*sq (p1-p2)+t3*sq p3)*r13*r23-g3*r23)*sq r12.
Definition NA2:=((s+t2)*sq p2*r12*r23-g2*(r12+r23))*sq r13+((t3*sq (p2-p3)+t1*sq p1)*r12*r13-g1*r13)*sq r23+((t1*sq (p1-p2)+t3*sq p3)*r13*r23-g3*r13)*sq r12.
Definition NA3:=((s+t3)*sq p3*r13*r23-g3*(r13+r23))*sq r12+((t2*sq (p2-p3)+t1*sq p1)*r12*r13-g1*r12)*sq r23+((t1*sq (p1-p3)+t2*sq p2)*r12*r23-g2*r12)*sq r13.
Definition NB1:=sq r23*(sq r13+sq r12). Definition NB2:=sq r13*(sq r23+sq r12). Definition NB3:=sq r12*(sq r23+sq r13).
(* coefficients de l'horloge *)
Definition n1:=C 0-t1*(C 25*t2*s+C 48*t1*t2+C 20*sq t1). Definition n2:=C 0-t2*(C 25*t1*s+C 48*t1*t2+C 20*sq t2).
Definition n3:=s*(C 8*sq s+C 35*t1*t2+C 4*(sq t1+sq t2)). Definition c:=C 6*r12*t1*t2*s.
(* derivees partielles, contractees avec (d1,d2,d3) *)
Definition ds:=d1+d2+d3.
Definition dn1:=C 0-d1*(C 25*t2*s+C 48*t1*t2+C 20*sq t1)-t1*(C 25*(d2*s+t2*ds)+C 48*(d1*t2+t1*d2)+C 40*t1*d1).
Definition dn2:=C 0-d2*(C 25*t1*s+C 48*t1*t2+C 20*sq t2)-t2*(C 25*(d1*s+t1*ds)+C 48*(d1*t2+t1*d2)+C 40*t2*d2).
Definition dn3:=ds*(C 8*sq s+C 35*t1*t2+C 4*(sq t1+sq t2))+s*(C 16*s*ds+C 35*(d1*t2+t1*d2)+C 8*(t1*d1+t2*d2)).
Definition dc:=C 6*((d1+d2)*t1*t2*s+r12*d1*t2*s+r12*t1*d2*s+r12*t1*t2*ds).
Definition lin:=n1*p1+n2*p2+n3*p3. Definition dlin:=dn1*p1+dn2*p2+dn3*p3.
Definition cub:=c*p1*p2*p3. Definition dcub:=dc*p1*p2*p3.
Definition Psi0:=C 8*s*(n1*NB1+n2*NB2+n3*NB3)-r12*sq s*DD*NU.
Definition Psi2:=C 24*DD*ds*lin-C 8*s*DD*dlin+C 4*s*(n1*NA1+n2*NA2+n3*NA3)+C 8*s*c*(NB1*p2*p3+NB2*p1*p3+NB3*p1*p2)-r12*sq s*sq DD*sq p3.
Definition Psi4:=C 24*DD*ds*cub-C 8*s*DD*dcub+C 4*s*c*(NA1*p2*p3+NA2*p1*p3+NA3*p1*p2).
Definition HH:=Psi0*sq NT+C 2*NU*NT*Psi2+C 4*sq NU*Psi4.
Definition M2:=Psi0*NT+NU*Psi2.
End Def.
Definition X i := pvar i.
Definition v6 (n:nat) : Po := pvar (Pos.of_succ_nat n).
Definition pHH := Eval vm_compute in co v6 HH.
Lemma eHH : pHH = co v6 HH. Proof. vm_cast_no_check (eq_refl pHH). Qed.
Definition pM2 := Eval vm_compute in co v6 M2.
Lemma eM2 : pM2 = co v6 M2. Proof. vm_cast_no_check (eq_refl pM2). Qed.
Definition pP0 := Eval vm_compute in co v6 Psi0.
Lemma eP0 : pP0 = co v6 Psi0. Proof. vm_cast_no_check (eq_refl pP0). Qed.
Fixpoint taille (p:Po) : nat := match p with Pc _ => 1 | Pinj _ q => taille q | PX q _ r => taille q + taille r end.
Eval vm_compute in (taille pHH, taille pM2, taille pP0).
