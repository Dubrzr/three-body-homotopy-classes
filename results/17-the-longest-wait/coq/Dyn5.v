(* Ce que la geometrie impose a chaque instant : les bornes de forme et la contrainte sur z *)
From Coq Require Import Reals ZArith Lra Lia Psatz. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot. Require Import Champ Flot Bloc4 Lien2 Aire Mono Ricc Croit Dyn1. Require Import Aff Reel Forme4 Forme5. Open Scope R_scope.
Definition polA (a b c d vp vq vr vs:R) := (2*(a*a+b*b)+2*(a*c+b*d)-(c*c+d*d))*(vp*c+a*vr+vq*d+b*vs+c*vr+d*vs)-(a*c+b*d+(c*c+d*d)/2)*(4*(a*vp+b*vq)+2*(vp*c+a*vr+vq*d+b*vs)-2*(c*vr+d*vs)).
Lemma id8 (a b c d vp vq vr vs:R) : let W := a*a+b*b+(c*c+d*d)+((a+c)*(a+c)+(b+d)*(b+d)) in let W1 := 2*(a*vp+b*vq+(c*vr+d*vs)+((a+c)*(vp+vr)+(b+d)*(vq+vs))) in let D := a*d-b*c in let D1 := vp*d-vq*c+(a*vs-b*vr) in
 let T := vp*vp+vq*vq+(vr*vr+vs*vs)+((vp+vr)*(vp+vr)+(vq+vs)*(vq+vs)) in let J := a*vq-b*vp+(c*vs-d*vr)+((a+c)*(vq+vs)-(b+d)*(vp+vr)) in
 (W*W-12*(D*D))*(4*(W*T)-4*(J*J)-W1*W1) = 12*((W*D1-W1*D)*(W*D1-W1*D))+12*(polA a b c d vp vq vr vs*polA a b c d vp vq vr vs).
Proof. cbv zeta. unfold polA. field. Qed.
Lemma formeY (y:nat->R) : cotes y -> let r := ry y in let V := Vy y in let S := Sy y in hs (V-3) (S-V) /\ 1/2*(1-4/3*(Dy y*Dy y)/(r*r*(r*r)))<=V-3 /\ 0<=V-3.
Proof. intros C. cbv zeta. pose proof (ry_p y C) as r0. pose proof (ry2 y C) as r2. destruct C as [p1 [p2 [p3 [c1 [c2 c3]]]]]. set (r := ry y) in *.
 set (m1 := y 0%nat*y 0%nat+y 1%nat*y 1%nat) in *. set (m2 := y 2%nat*y 2%nat+y 3%nat*y 3%nat) in *. set (m3 := (y 0%nat+y 2%nat)*(y 0%nat+y 2%nat)+(y 1%nat+y 3%nat)*(y 1%nat+y 3%nat)) in *.
 assert (EW: Wy y = m1+m2+m3) by reflexivity. assert (ED: m1*m1+m2*m2+m3*m3 = (Wy y*Wy y-4*(Dy y*Dy y))/2) by (unfold m1,m2,m3,Wy,Dy; field).
 assert (V3: Vy y = r*y 8%nat+r*y 9%nat+r*y 10%nat) by (unfold Vy,Uy; fold r; ring). assert (S3: Sy y = cube (r*y 8%nat)+cube (r*y 9%nat)+cube (r*y 10%nat)) by (unfold Sy,S3y,cube; fold r; ring).
 set (e1 := y 8%nat) in *. set (e2 := y 9%nat) in *. set (e3 := y 10%nat) in *. assert (rr: 0<r*r) by now apply Rmult_lt_0_compat.
 assert (K: forall m e, 0<e -> m*(e*e) = 1 -> 0</(r*e) /\ /(/(r*e)) = r*e /\ /(r*e)*/(r*e) = m/(r*r)). { intros m e He Hm. assert (re: 0<r*e) by now apply Rmult_lt_0_compat. split. now apply Rinv_0_lt_compat. split. rewrite Rinv_inv. reflexivity. apply (Rmult_eq_reg_r ((e*e)*(r*r))); [|assert (0<e*e*(r*r)) by (apply Rmult_lt_0_compat; auto; now apply Rmult_lt_0_compat); lra]. replace (m/(r*r)*(e*e*(r*r))) with (m*(e*e)) by (field; lra). rewrite Hm. field. split; lra. }
 destruct (K _ _ p1 c1) as [a1 [b1 d1]]. destruct (K _ _ p2 c2) as [a2 [b2 d2]]. destruct (K _ _ p3 c3) as [a3 [b3 d3]]. clear K.
 assert (r4: 0<r*r*(r*r)) by now apply Rmult_lt_0_compat. assert (Q: m1/(r*r)*(m1/(r*r))+m2/(r*r)*(m2/(r*r))+m3/(r*r)*(m3/(r*r)) = 9/2-2*(Dy y*Dy y)/(r*r*(r*r))). { replace (m1/(r*r)*(m1/(r*r))+m2/(r*r)*(m2/(r*r))+m3/(r*r)*(m3/(r*r))) with ((m1*m1+m2*m2+m3*m3)/(r*r*(r*r))) by (field; lra). rewrite ED,<- r2. field. lra. }
 assert (Dn: 0<=2*(Dy y*Dy y)/(r*r*(r*r))). { unfold Rdiv. apply Rmult_le_pos; [pose proof (Rle_0_sqr (Dy y)) as X; unfold Rsqr in X; lra|now apply Rlt_le,Rinv_0_lt_compat]. }
 assert (Sm: m1/(r*r)+m2/(r*r)+m3/(r*r) = 3). { replace (m1/(r*r)+m2/(r*r)+m3/(r*r)) with ((m1+m2+m3)/(r*r)) by (field; lra). rewrite <- EW,<- r2. field. lra. }
 pose proof (forme (/(r*e1)) (/(r*e2)) (/(r*e3)) a1 a2 a3) as F. rewrite d1,d2,d3 in F. specialize (F Sm ltac:(lra)). unfold But in F. rewrite b1,b2,b3,d1,d2,d3,<- V3,<- S3 in F. unfold Concl in F. destruct F as [F1 [F2 [F3 F4]]].
 set (V := Vy y) in *. set (S := Sy y) in *. set (n1 := m1/(r*r)) in *. set (n2 := m2/(r*r)) in *. set (n3 := m3/(r*r)) in *. set (G := Dy y*Dy y/(r*r*(r*r))). assert (EG: 2*(Dy y*Dy y)/(r*r*(r*r)) = 2*G) by (unfold G; field; lra). rewrite EG in Q. assert (EG2: 4/3*(Dy y*Dy y)/(r*r*(r*r)) = 4/3*G) by (unfold G; field; lra). rewrite EG2. clearbody V S n1 n2 n3 G.
 split; [|split]. - unfold hs. split; [lra|split; [lra|]]. replace (V-3+5/4) with (V-7/4) by lra. lra. - lra. - assert (0<=(n1-1)*(n1-1)+(n2-1)*(n2-1)+(n3-1)*(n3-1)); [|lra]. pose proof (Rle_0_sqr (n1-1)). pose proof (Rle_0_sqr (n2-1)). pose proof (Rle_0_sqr (n3-1)). unfold Rsqr in *. lra. Qed.
Section D.
Variables (y:R->nat->R)(h a0 b0:R). Hypotheses (h0:0<h)(M:Mv7 y h a0 b0).
Variable t:R. Hypothesis Ht : a0<=t<=b0. Hypothesis D0 : Dy (y t)<>0.
Notation r := (rT y t). Notation b := (bT y t). Notation z := (zT y t). Notation k := (kT y h t). Notation V := (VT y t). Notation S := (ST y t).
Lemma kpos : 0<=k.
Proof. pose proof (cauchy (y t)) as Q. rewrite (EW y h a0 b0 M t Ht),(EW1 y h a0 b0 M t Ht),(ET y h a0 b0 M t Ht) in Q. pose proof (rT0 y h a0 b0 M t Ht) as r0. unfold kT,BT. set (r1 := r) in *. set (b1 := b) in *. set (V1 := V) in *. clearbody r1 b1 V1.
 apply (Rmult_le_reg_l (72*r1)). lra. rewrite Rmult_0_r. replace (72*r1*(V1-2*(r1*(b1*b1+h/2)))) with (4*(3*(r1*r1)*(6*(V1/r1-h)))-(12*r1*b1)^2) by (field; lra). lra. Qed.
Lemma contr : r*(z*z)*(1/2-(V-3))<=8*(V-3)*k.
Proof. pose proof (rT0 y h a0 b0 M t Ht) as r0. pose proof kpos as k0. destruct (formeY (y t) (M_c y h a0 b0 t M Ht)) as [_ [F F0]]. fold (VT y t) in F,F0. fold (rT y t) in F.
 pose proof (id8 (y t 0%nat) (y t 1%nat) (y t 2%nat) (y t 3%nat) (vp (y t)) (vq (y t)) (vr (y t)) (vs (y t))) as I. cbv zeta in I. fold (Wy (y t)) in I. fold (W1y (y t)) in I. fold (Dy (y t)) in I. fold (D1y (y t)) in I. fold (T6y (y t)) in I. fold (J3y (y t)) in I. rewrite (M_J y h a0 b0 t M Ht) in I.
 set (P := polA _ _ _ _ _ _ _ _) in I. rewrite (EW y h a0 b0 M t Ht),(EW1 y h a0 b0 M t Ht),(ET y h a0 b0 M t Ht),(ED1 y h a0 b0 M t Ht D0) in I. pose proof (Rle_0_sqr P) as P0. unfold Rsqr in P0.
 assert (Ek: V = k+2*(r*(b*b+h/2))) by (unfold kT,BT; ring). set (r1 := r) in *. set (b1 := b) in *. set (z1 := z) in *. set (V1 := V) in *. set (k1 := k) in *. set (D := Dy (y t)) in *. clearbody r1 b1 z1 V1 k1 D P.
 assert (I2: (9*(r1*r1*(r1*r1))-12*(D*D))*(72*(r1*k1)) = 108*(r1*r1*(z1*z1)*(D*D))+12*(P*P)). { transitivity ((3*(r1*r1)*(3*(r1*r1))-12*(D*D))*(4*(3*(r1*r1)*(6*(V1/r1-h)))-4*(0*0)-12*r1*b1*(12*r1*b1))). rewrite Ek. field. lra. rewrite I. field. lra. }
 assert (r4: 0<r1*r1*(r1*r1)) by (apply Rmult_lt_0_compat; now apply Rmult_lt_0_compat). set (g := 1-4/3*(D*D)/(r1*r1*(r1*r1))) in *. assert (Eg: D*D = 3/4*(1-g)*(r1*r1*(r1*r1))) by (unfold g; field; lra).
 assert (I3: r1*(z1*z1)*(1-g)<=8*g*k1). { rewrite Eg in I2. assert (E: 81*(r1*(r1*r1*(r1*r1)))*(r1*(z1*z1)*(1-g))+12*(P*P) = 81*(r1*(r1*r1*(r1*r1)))*(8*g*k1)) by lra. apply (Rmult_le_reg_l (81*(r1*(r1*r1*(r1*r1))))). assert (0<r1*(r1*r1*(r1*r1))) by now apply Rmult_lt_0_compat. lra. lra. }
 set (d := V1-3) in *. assert (zz: 0<=r1*(z1*z1)) by (apply Rmult_le_pos; [lra|apply Rle_0_sqr]). destruct (Rle_dec (1/2) d) as [H|H].
 - assert (r1*(z1*z1)*(1/2-d)<=0) by nra. assert (0<=8*d*k1) by (apply Rmult_le_pos; lra). lra.
 - assert (g<=2*d) by lra. assert (8*g*k1<=8*(2*d)*k1) by (apply Rmult_le_compat_r; lra). assert (r1*(z1*z1)*(1-2*d)<=r1*(z1*z1)*(1-g)) by (apply Rmult_le_compat_l; lra). lra. Qed.
End D.
