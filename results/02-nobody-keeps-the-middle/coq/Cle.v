(* L'inegalite cle sous forme polynomiale : une forme quadratique NN en (P1,P2,P3) est positive et un coefficient BB est positif. *)
From Coq Require Import Reals ZArith List Bool Lra Lia Psatz Ring_polynom.
Require Import Moteur Certificat. Import ListNotations. Open Scope R_scope.
Declare Scope e_scope. Delimit Scope e_scope with e. Bind Scope e_scope with ex.
Infix "+" := Ad : e_scope. Infix "-" := Su : e_scope. Infix "*" := Mu : e_scope.
Section Def. Open Scope e_scope.
Definition t1:=V 0. Definition t2:=V 1. Definition t3:=V 2. Definition u1:=V 3. Definition u2:=V 4. Definition u3:=V 5.
Definition p1:=V 6. Definition p2:=V 7. Definition p3:=V 8.
(* F = [ (a1 r12+k t3) P1 + (a2 r12+k t3) P2 - k3 t3 P3 ] / (r12 w), constante c = c2/cd *)
Definition a1:=V 9. Definition a2:=V 10. Definition k:=V 11. Definition k3:=V 12. Definition w:=V 13. Definition c2:=V 14. Definition cd:=V 15.
Definition r12:=t1+t2. Definition r13:=t1+t3. Definition r23:=t2+t3. Definition s:=t1+t2+t3.
Definition sq x := x*x.
Definition d23:=sq (p2-p3). Definition d13:=sq (p1-p3). Definition d12:=sq (p1-p2).
Definition g1:=t2*t3*d23+s*t1*sq p1. Definition g2:=t1*t3*d13+s*t2*sq p2. Definition g3:=t1*t2*d12+s*t3*sq p3.
Definition two:=C 2.
(* derivees de g_k en P_j, puis en t_i *)
Definition g1p1:=two*(s*t1*p1). Definition g1p2:=two*(t2*t3*(p2-p3)). Definition g1p3:=two*(t2*t3*(p3-p2)).
Definition g2p1:=two*(t1*t3*(p1-p3)). Definition g2p2:=two*(s*t2*p2). Definition g2p3:=two*(t1*t3*(p3-p1)).
Definition g3p1:=two*(t1*t2*(p1-p2)). Definition g3p2:=two*(t1*t2*(p2-p1)). Definition g3p3:=two*(s*t3*p3).
Definition g1t1:=(s+t1)*sq p1. Definition g1t2:=t3*d23+t1*sq p1. Definition g1t3:=t2*d23+t1*sq p1.
Definition g2t1:=t3*d13+t2*sq p2. Definition g2t2:=(s+t2)*sq p2. Definition g2t3:=t1*d13+t2*sq p2.
Definition g3t1:=t2*d12+t3*sq p3. Definition g3t2:=t1*d12+t3*sq p3. Definition g3t3:=(s+t3)*sq p3.
Definition n1:=a1*r12+k*t3. Definition n2:=a2*r12+k*t3. Definition n3:=C 0-k3*t3.
Definition lin:=k*(p1+p2)-k3*p3.
Definition x1:=lin*(r12*g1p3-t3*(g1p1+g1p2)). Definition x2:=lin*(r12*g2p3-t3*(g2p1+g2p2)). Definition x3:=lin*(r12*g3p3-t3*(g3p1+g3p2)).
Definition y1:=n1*(g1t1*r12*r13-g1*(r12+r13))+n2*(g1t2*r12*r13-g1*r13)+n3*(g1t3*r12*r13-g1*r12).
Definition y2:=n1*(g2t1*r12*r23-g2*r23)+n2*(g2t2*r12*r23-g2*(r12+r23))+n3*(g2t3*r12*r23-g2*r12).
Definition y3:=n1*(g3t1*r13*r23-g3*r23)+n2*(g3t2*r13*r23-g3*r13)+n3*(g3t3*r13*r23-g3*(r13+r23)).
Definition NS:=u1*sq r23*(x1*r13-y1)+u2*sq r13*(x2*r23-y2)+u3*(x3*r13*r23*r12-y3*sq r12).
Definition NB:=u3*(n1+n2)*sq r13*sq r23+(u2*(n1+n3)*sq r23+u1*(n2+n3)*sq r13)*sq r12.
Definition NT:=u1*r23*g1+u2*r13*g2+u3*r12*g3.
Definition NU:=u3*r13*r23+u2*r12*r23+u1*r12*r13.
Definition nP:=n1*p1+n2*p2+n3*p3.
Definition BB:=NB*(cd*s)-c2*u3*w*NU*sq r12*r13*r23.
Definition NN:=NT*w*BB-NS*NU*w*cd*s-two*c2*NU*r12*sq r13*sq r23*sq nP.
End Def.

(* valeurs des parametres : masses egales, puis cas general *)
Section Par. Open Scope e_scope.
Definition hh:=u1+u2.
Definition gen (n:nat) : ex := match n with
 | 9 => (C 4*hh+u3)*(hh+C 4*u3)*u2 | 10 => (C 4*hh+u3)*(hh+C 4*u3)*u1 | 11 => C 5*hh*(hh+C 4*u3)*hh
 | 12 => C 5*hh*(hh+C 4*u3)*hh+C 25*hh*u3*u3 | 13 => C 5*hh*(hh+C 4*u3) | 14 => u1*u2 | 15 => C 16*hh*hh | _ => V n end.
Definition ega (n:nat) : ex := match n with 9 => C 1 | 10 => C 1 | 11 => C 2 | 12 => C 3 | 13 => C 1 | 14 => C 1 | 15 => C 8 | _ => V n end.
End Par.
Definition X i := pvar i.
Definition sum3 := padd (padd (X 4) (X 5)) (X 6).
(* u en fonction de a,b,c >= 0 *)
Definition uC1 n := match n with 3 => sum3 | 4 => padd (X 5) (X 6) | _ => X 6 end%nat.
Definition uC2 n := match n with 3 => sum3 | 4 => X 6 | _ => padd (X 5) (X 6) end%nat.
Definition uE (n:nat) : Po := Pc 1%Z.
Definition env (u:nat->Po) (par:nat->ex) (P1 P2 P3:Z) (n:nat) : Po :=
  let e0 := fun n => match n with 0 => X 1 | 1 => X 2 | 2 => X 3 | 3 => u 3 | 4 => u 4 | 5 => u 5 | 6 => Pc P1 | 7 => Pc P2 | 8 => Pc P3 | _ => Pc 0%Z end%nat in
  match n with 9|10|11|12|13|14|15 => co e0 (par n) | _ => e0 n end%nat.
Record mat := M { maa:Po; mbb:Po; mcc:Po; mab:Po; mac:Po; mbc:Po }.
Definition matr (u:nat->Po) (par:nat->ex) : mat := let f := fun a b c => co (env u par a b c) NN in
  let a := f 1%Z 0%Z 0%Z in let b := f 0%Z 1%Z 0%Z in let c := f 0%Z 0%Z 1%Z in
  M (pmul (Pc 2%Z) a) (pmul (Pc 2%Z) b) (pmul (Pc 2%Z) c) (psub (psub (f 1%Z 1%Z 0%Z) a) b) (psub (psub (f 1%Z 0%Z 1%Z) a) c) (psub (psub (f 0%Z 1%Z 1%Z) b) c).
Definition mi2 m := psub (pmul (maa m) (mcc m)) (pmul (mac m) (mac m)).
Definition det m := let '(M a b c d e f) := m in padd (psub (pmul a (psub (pmul b c) (pmul f f))) (pmul d (psub (pmul d c) (pmul f e)))) (pmul e (psub (pmul d f) (pmul b e))).
Definition bl := [true;true;true;false;false;true].
Definition mC1 := Eval vm_compute in matr uC1 gen.
Definition mC2 := Eval vm_compute in matr uC2 gen.
Definition mE := Eval vm_compute in matr uE ega.
Lemma eC1 : mC1 = matr uC1 gen. Proof. vm_cast_no_check (eq_refl mC1). Qed.
Lemma eC2 : mC2 = matr uC2 gen. Proof. vm_cast_no_check (eq_refl mC2). Qed.
Lemma eE : mE = matr uE ega. Proof. vm_cast_no_check (eq_refl mE). Qed.
Lemma tE : (strict bl (maa mE) && strict bl (mi2 mE) && nonneg (det mE) && nonneg (co (env uE ega 0 0 0) BB))%bool = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tC1 : (strict bl (maa mC1) && strict bl (mi2 mC1) && nonneg (co (env uC1 gen 0 0 0) BB))%bool = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tC2 : (strict bl (maa mC2) && strict bl (mi2 mC2) && amgm_test cert_b_d cert_b_n cert_b (co (env uC2 gen 0 0 0) BB))%bool = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
