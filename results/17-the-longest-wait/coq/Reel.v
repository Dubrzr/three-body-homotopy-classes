(* Les criteres, en nombres reels *)
From Coq Require Import Reals Lra Psatz. Open Scope R_scope.
Definition hs (d s:R) := 388/100*d<=s /\ 508/100*d-285/1000<=s /\ (d+5/4)*(d+5/4)*(d+5/4)-(d+3)<=s.
Definition GL (C E1 E0 w d s:R) := C*(2*s+15/2*(3*w+d))+(3*w+d)*E1+E0.
Lemma ligne_g C E1 E0 w d s k t d0 : 0<C -> k*d-t<=2*s -> 0<=(k+15/2)*C+E1 -> d0<=d -> 0<=d0*((k+15/2)*C+E1)+(45/2*w*C+3*w*E1+E0)-t*C -> 0<=GL C E1 E0 w d s.
Proof. intros C0 H1 H2 H3 H4. unfold GL. assert (0<=C*(2*s-(k*d-t))) by (apply Rmult_le_pos; lra). assert (0<=(d-d0)*((k+15/2)*C+E1)) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma cone p r x k Z e M q : 0<=x -> 0<=k -> 0<p -> 0<r -> 0<q -> Z*Z*q<=8*x*k -> Rabs e<=M -> 2*M*M<=p*r*q -> 0<=p*x+r*k+Z*e.
Proof. intros x0 k0 p0 r0 q0 H1 H2 H3. assert (A: (Z*e)*(Z*e)*q<=4*(p*x)*(r*k)*q).
 { assert (E: e*e<=M*M). { pose proof (Rabs_pos e). replace (e*e) with (Rabs e*Rabs e) by (rewrite <- Rabs_mult; apply Rabs_right,Rle_ge,Rle_0_sqr). apply Rmult_le_compat; auto. }
   assert (B: 0<=x*k) by now apply Rmult_le_pos. pose proof (Rle_0_sqr Z) as z0. pose proof (Rle_0_sqr e) as e0. unfold Rsqr in *.
   apply Rle_trans with (8*(x*k)*(e*e)). replace (Z*e*(Z*e)*q) with (Z*Z*q*(e*e)) by ring. replace (8*(x*k)) with (8*x*k) by ring. apply Rmult_le_compat_r; auto.
   apply Rle_trans with (8*(x*k)*(M*M)). apply Rmult_le_compat_l; lra. replace (4*(p*x)*(r*k)*q) with (4*(x*k)*(p*r*q)) by ring. replace (8*(x*k)*(M*M)) with (4*(x*k)*(2*M*M)) by ring. apply Rmult_le_compat_l; lra. }
 apply Rmult_le_reg_r in A; auto. assert (u0: 0<=p*x) by (apply Rmult_le_pos; lra). assert (v0: 0<=r*k) by (apply Rmult_le_pos; lra).
 assert (D: (Z*e)*(Z*e)<=(p*x+r*k)*(p*x+r*k)) by (pose proof (Rle_0_sqr (p*x-r*k)) as S; unfold Rsqr in S; lra).
 assert (F: Rabs (Z*e)<=p*x+r*k). { apply Rsqr_incr_0_var; [|lra]. rewrite <- Rsqr_abs. exact D. } pose proof (Rle_abs (-(Z*e))) as G. rewrite Rabs_Ropp in G. lra. Qed.
Lemma cone_g C E1 w eu Z ez d s d1 M : 0<C -> hs d s -> 0<=d -> 0<=w -> Z*Z*(1/2-d)<=8*d*(3*w+d) -> d<=d1 -> d1<1/2 -> 0<776/100*C-1/3*eu -> 0<15/2*C+E1+1/3*eu -> Rabs ez<=M -> 2*M*M<=(776/100*C-1/3*eu)*(15/2*C+E1+1/3*eu)*(1/2-d1) ->
 0<=GL C E1 (w*eu+Z*ez) w d s.
Proof. intros C0 [H _] d0 w0 K d2 d3 p0 r0 M0 Q. assert (T: 0<=(776/100*C-1/3*eu)*d+(15/2*C+E1+1/3*eu)*(3*w+d)+Z*ez).
 { apply cone with (M := M) (q := 1/2-d1); try lra; auto. pose proof (Rle_0_sqr Z) as z0. unfold Rsqr in z0. assert (Z*Z*(1/2-d1)<=Z*Z*(1/2-d)) by (apply Rmult_le_compat_l; lra). lra. }
 unfold GL. assert (0<=C*(2*s-776/100*d)) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma loin_g C E1 E0 w d s Y : 0<C -> 0<=d -> hs d s -> 0<=Y -> let c0 := E0+3*w*Y*E1+C*(Y*Y)*(45/2*w-21/10) in let l := E1+148/10*C*Y in 0<c0 -> (0<=l \/ l*l<=30*C*c0) -> 0<=C*(2*s+15/2*(3*w+d))*(Y*Y)+(3*w+d)*Y*E1+E0 /\ (0<=l \/ l*l<30*C*c0 -> 0<C*(2*s+15/2*(3*w+d))*(Y*Y)+(3*w+d)*Y*E1+E0).
Proof. intros C0 d0 [_ [_ H]] Y0 c0 l c1 L. set (h := d*Y). assert (h0: 0<=h) by now apply Rmult_le_pos.
 assert (B: 15/2*d*d+148/10*d-21/10<=2*s+15/2*d). { assert (0<=d*d*d) by (repeat apply Rmult_le_pos; auto). lra. }
 assert (A: C*(2*s+15/2*(3*w+d))*(Y*Y)+(3*w+d)*Y*E1+E0>=15/2*C*(h*h)+l*h+c0).
 { assert (P: 0<=C*(Y*Y)*((2*s+15/2*d)-(15/2*d*d+148/10*d-21/10))). { apply Rmult_le_pos; [|lra]. apply Rmult_le_pos; [lra|]. now apply Rmult_le_pos. } unfold h,l,c0. lra. }
 assert (sq: forall x, 0<=x*x) by (intro x; apply Rle_0_sqr). destruct L as [L|L].
 - assert (0<=l*h) by now apply Rmult_le_pos. assert (0<=C*(h*h)) by (apply Rmult_le_pos; [lra|apply sq]). split; lra.
 - assert (I: 30*C*(15/2*C*(h*h)+l*h+c0) = (15*C*h+l)*(15*C*h+l)+(30*C*c0-l*l)) by field. pose proof (sq (15*C*h+l)) as S. split.
   + assert (0<=15/2*C*(h*h)+l*h+c0) by (apply (Rmult_le_reg_l (30*C)); lra). lra.
   + intros [M|M]. assert (0<=l*h) by now apply Rmult_le_pos. assert (0<=C*(h*h)) by (apply Rmult_le_pos; [lra|apply sq]). lra.
     assert (0<15/2*C*(h*h)+l*h+c0) by (apply (Rmult_lt_reg_l (30*C)); lra). lra. Qed.
(* a droite : m = mu, k = mu K, D = 1-m+k, s = mu^3 sigma *)
Definition hd (m D s:R) := 388/100*(m*m)*D<=s /\ 508/100*(m*m)*D-285/1000*(m*m*m)<=s /\ (D+5/4*m)*(D+5/4*m)*(D+5/4*m)-m*m*(D+3*m)<=s.
Definition GR (C E1 E0 m k s:R) := C*(2*s+15/2*(m*m)*k)+m*k*E1+E0.
Lemma ligne_d C E1 E0 m k s S t k0 : 0<C -> S*(1-m+k)-t<=s -> 0<=(2*S+15/2*(m*m))*C+m*E1 -> k0<=k -> 0<=k0*((2*S+15/2*(m*m))*C+m*E1)+2*((1-m)*S-t)*C+E0 -> 0<=GR C E1 E0 m k s.
Proof. intros C0 H1 H2 H3 H4. unfold GR. assert (0<=C*(s-(S*(1-m+k)-t))) by (apply Rmult_le_pos; lra). assert (0<=(k-k0)*((2*S+15/2*(m*m))*C+m*E1)) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma tang x v : 0<=x -> 0<=v -> 3*(v*v)*x-2*(v*v*v)<=x*x*x.
Proof. intros H K. assert (0<=(x-v)*(x-v)*(x+2*v)) by (apply Rmult_le_pos; [apply Rle_0_sqr|lra]). lra. Qed.
Lemma cone_d C E1 m eu Z ez k s d1 M : 0<C -> 0<m<=1 -> hd m (1-m+k) s -> 0<=k -> Z*Z*(1/2*m-(1-m+k))<=8*k*(1-m+k)*(m*m) -> 1-m+k<=d1 -> d1<1/2*m -> 0<776/100*(m*m)*C+eu -> 0<15/2*(m*m)*C+m*E1-eu -> Rabs ez<=M ->
 2*(m*m)*(M*M)<=(776/100*(m*m)*C+eu)*(15/2*(m*m)*C+m*E1-eu)*(1/2*m-d1) -> 0<=GR C E1 ((1-m)*eu+Z*ez) m k s.
Proof. intros C0 m0 [H _] k0 K d2 d3 p0 r0 M0 Q. assert (T: 0<=(776/100*(m*m)*C+eu)*(1-m+k)+(15/2*(m*m)*C+m*E1-eu)*k+Z*ez).
 { apply cone with (M := M) (q := (1/2*m-d1)/(m*m)); try lra; auto. assert (0<m*m) by nra. apply Rdiv_lt_0_compat; lra.
   assert (mm: 0<m*m) by nra. pose proof (Rle_0_sqr Z) as z0. unfold Rsqr in z0. assert (Z*Z*(1/2*m-d1)<=Z*Z*(1/2*m-(1-m+k))) by (apply Rmult_le_compat_l; lra). apply (Rmult_le_reg_r (m*m)); auto. replace (Z*Z*((1/2*m-d1)/(m*m))*(m*m)) with (Z*Z*(1/2*m-d1)) by (field; lra). lra.
   assert (mm: 0<m*m) by nra. apply (Rmult_le_reg_r (m*m)); auto. unfold Rdiv. rewrite !Rmult_assoc. rewrite Rinv_l by lra. rewrite !Rmult_1_r. rewrite <- !Rmult_assoc in *. lra. }
 unfold GR. assert (0<=C*(2*s-776/100*(m*m)*(1-m+k))) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma loin_d C E1 E0 m k s Y : 0<C -> 0<m<=1 -> 0<=k -> hd m (1-m+k) s -> 0<=Y -> let c0 := E0-4*C*(Y*Y) in let l := m*E1+6*C*Y in 0<c0 -> (0<=l \/ l*l<=24*C*c0) -> 0<=C*(2*s+15/2*(m*m)*k)*(Y*Y)+m*k*Y*E1+E0 /\ (0<=l \/ l*l<24*C*c0 -> 0<C*(2*s+15/2*(m*m)*k)*(Y*Y)+m*k*Y*E1+E0).
Proof. intros C0 m0 k0 [_ [_ H]] Y0 c0 l c1 L. set (h := k*Y). assert (h0: 0<=h) by now apply Rmult_le_pos.
 assert (B: 6*(k*k)+6*k-4<=2*s+15/2*(m*m)*k).
 { assert (mm: 0<=m*m<=1) by nra. assert (mk: 0<=m*m*k) by (apply Rmult_le_pos; lra). set (x := 1-m+k+5/4*m) in *. assert (x1: 1+k<=x) by (unfold x; lra).
   assert (X: (1+k)*(1+k)*(1+k)<=x*x*x) by (apply Rmult_le_compat; try lra; try nra; apply Rmult_le_compat; lra). assert (0<=k*k*k) by (repeat apply Rmult_le_pos; auto).
   assert (m*m*(1-m+k+3*m)<=3+m*m*k) by nra. lra. }
 assert (A: C*(2*s+15/2*(m*m)*k)*(Y*Y)+m*k*Y*E1+E0>=6*C*(h*h)+l*h+c0).
 { assert (P: 0<=C*(Y*Y)*((2*s+15/2*(m*m)*k)-(6*(k*k)+6*k-4))). { apply Rmult_le_pos; [|lra]. apply Rmult_le_pos; [lra|]. now apply Rmult_le_pos. } unfold h,l,c0. lra. }
 assert (sq: forall x, 0<=x*x) by (intro x; apply Rle_0_sqr). destruct L as [L|L].
 - assert (0<=l*h) by now apply Rmult_le_pos. assert (0<=C*(h*h)) by (apply Rmult_le_pos; [lra|apply sq]). split; lra.
 - assert (I: 24*C*(6*C*(h*h)+l*h+c0) = (12*C*h+l)*(12*C*h+l)+(24*C*c0-l*l)) by ring. pose proof (sq (12*C*h+l)) as S. split.
   + assert (0<=6*C*(h*h)+l*h+c0) by (apply (Rmult_le_reg_l (24*C)); lra). lra.
   + intros [M|M]. assert (0<=l*h) by now apply Rmult_le_pos. assert (0<=C*(h*h)) by (apply Rmult_le_pos; [lra|apply sq]). lra.
     assert (0<6*C*(h*h)+l*h+c0) by (apply (Rmult_lt_reg_l (24*C)); lra). lra. Qed.
