(* L'inegalite cle pour un etat (positions, vitesses) quelconque du plan, masses egales, moment cinetique nul, 3 non aligne au milieu. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot.
Require Import Mecanique Forme2 Etats2.
Open Scope R_scope.
Record etat := E { ax:R; ay:R; bx:R; by_:R; px:R; py:R; qx:R; qy:R }. (* q1-q2, q1-q3, impulsions p1, p2 ; p3=-p1-p2 *)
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
Definition vdF := dFV 1 1 1 R12 R13 R23 va12 va13 vb12 vb23 vc13 vc23 v11 v22 v33 v12 v13 v23.
Definition vQ3 := Q3 R12 R13 R23 vc13 vc23.
Definition vU := UP 1 1 1 R12 R13 R23. Definition vT := TP 1 1 1 v11 v22 v33.
Definition vJ := vdF+(1/64)*(R12/(sp R12 R13 R23)^2)*(vU+vQ3^2).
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
Theorem vJ_noncol : vT e <= vU e -> vJ e <= 0.
Proof. intro HT.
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
 assert (one: 0<1) by lra.
 (* on remplace chaque produit scalaire par sa valeur en S12,S13,S23 *)
 set (C1 := ((t1+t2)^2+(t1+t3)^2-(t2+t3)^2)/(2*(t1+t2)*(t1+t3))). set (C2 := ((t1+t2)^2+(t2+t3)^2-(t1+t3)^2)/(2*(t1+t2)*(t2+t3))). set (C3 := ((t1+t3)^2+(t2+t3)^2-(t1+t2)^2)/(2*(t1+t3)*(t2+t3))).
 assert (W1: va12 e = (t1+t2)*(S12+S13*C1)) by (rewrite B1,K1; unfold X,Y,C1; rewrite r1,r2,r3; field; repeat split; lra).
 assert (W2: va13 e = (t1+t3)*(S12*C1+S13)) by (rewrite B2,K1; unfold X,Y,C1; rewrite r1,r2,r3; field; repeat split; lra).
 assert (W3: vb12 e = (t1+t2)*(S12+S23*C2)) by (rewrite B3,K2'; unfold X,Z,C2; rewrite r1,r2,r3; field; repeat split; lra).
 assert (W4: vb23 e = (t2+t3)*(S12*C2+S23)) by (rewrite B4,K2'; unfold X,Z,C2; rewrite r1,r2,r3; field; repeat split; lra).
 assert (W5: vc13 e = (t1+t3)*(S13+S23*C3)) by (rewrite B5,K3'; unfold Y,Z,C3; rewrite r1,r2,r3; field; repeat split; lra).
 assert (W6: vc23 e = (t2+t3)*(S13*C3+S23)) by (rewrite B6,K3'; unfold Y,Z,C3; rewrite r1,r2,r3; field; repeat split; lra).
 assert (W7: v11 e = S12^2+S13^2+2*S12*S13*C1) by (rewrite B7,K1; unfold X,Y,C1; rewrite r1,r2,r3; field; repeat split; lra).
 assert (W8: v22 e = S12^2+S23^2+2*S12*S23*C2) by (rewrite B8,K2'; unfold X,Z,C2; rewrite r1,r2,r3; field; repeat split; lra).
 assert (W9: v33 e = S13^2+S23^2+2*S13*S23*C3) by (rewrite B9,K3'; unfold Y,Z,C3; rewrite r1,r2,r3; field; repeat split; lra).
 assert (W10: v12 e = -S12^2-S12*S23*C2-S12*S13*C1+S13*S23*C3) by (rewrite B10,K1,K2',K3'; unfold X,Y,Z,C1,C2,C3; rewrite r1,r2,r3; field; repeat split; lra).
 assert (W11: v13 e = -S13^2-S13*S23*C3-S12*S13*C1+S12*S23*C2) by (rewrite B11,K1,K2',K3'; unfold X,Y,Z,C1,C2,C3; rewrite r1,r2,r3; field; repeat split; lra).
 assert (W12: v23 e = -S23^2-S13*S23*C3-S12*S23*C2+S12*S13*C1) by (rewrite B12,K1,K2',K3'; unfold X,Y,Z,C1,C2,C3; rewrite r1,r2,r3; field; repeat split; lra).
 unfold vJ,vT,vU,vdF,vQ3 in *. rewrite W1,W2,W3,W4,W5,W6,W7,W8,W9,W10,W11,W12,r1,r2,r3 in *. clear W1 W2 W3 W4 W5 W6 W7 W8 W9 W10 W11 W12 B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 V1 V2 V3 V4 V5 V6 S12' S13' S23' K1 K2 K2' K3' I.
 clearbody t1 t2 t3. clear X Y Z d12 d13 d23 h1 h2 h3 p12 p13 p23 Q12 Q13 Q23 r1 r2 r3 N L0.
 unfold C1,C2,C3 in *. clear C1 C2 C3. rewrite (e_T 1 1 1 t1 t2 t3 S12 S13 S23 z1 z2 z3) in HT. change (UP 1 1 1 (t1+t2) (t1+t3) (t2+t3)) with (Uu t1 t2 t3 1 1 1) in *.
 pose proof (cle2 t1 t2 t3 (S12+S13) (S12+S23) (S13+S23) z1 z2 z3 HT) as K.
 rewrite (e_Q3 t1 t2 t3 S13 S23 z1 z2 z3), (e_s t1 t2 t3).
 unfold dFV. rewrite (e_Q3 t1 t2 t3 S13 S23 z1 z2 z3), (e_wA t1 t2 t3 S12 S13 z1 z2 z3), (e_wB t1 t2 t3 S12 S23 z1 z2 z3), (e_dwA 1 1 1 t1 t2 t3 S12 S13 S23 z1 z2 z3 one one one), (e_dwB 1 1 1 t1 t2 t3 S12 S13 S23 z1 z2 z3 one one one), (e_dQ3 1 1 1 t1 t2 t3 S12 S13 S23 z1 z2 z3 one one one), (e_d1 1 1 1 t1 t2 t3 S12 S13 S23 z1 z2 z3), (e_d2 1 1 1 t1 t2 t3 S12 S13 S23 z1 z2 z3), (e_ds 1 1 1 t1 t2 t3 S12 S13 S23 z1 z2 z3), (e_1 t1 t2 t3), (e_2 t1 t2 t3), (e_s t1 t2 t3).
 unfold dF3 in K. cbv zeta in K. lra. Qed.
End Noncol.
