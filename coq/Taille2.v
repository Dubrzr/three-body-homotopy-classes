(* Majorations de l'horloge F et inegalite le long d'une solution (trois masses egales a 1). *)
From Coq Require Import Reals ZArith Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot.
Require Import Mecanique Forme2 Etats2 Limite2 Continu2 Mouvement2 Croissance2 Perm2.
Open Scope R_scope.
Lemma abs_sq a b : 0<=b -> a^2<=b^2 -> Rabs a<=b.
Proof. intros H K. rewrite <- (Rabs_pos_eq b H). apply Rsqr_le_abs_0. unfold Rsqr. lra. Qed.
Lemma abs_le_i a b : Rabs a<=b -> -b<=a<=b. Proof. intro H. unfold Rabs in H. destruct (Rcase_abs a); lra. Qed.
Lemma prod_abs a b x y : Rabs a<=x -> Rabs b<=y -> Rabs (a*b)<=x*y.
Proof. intros. rewrite Rabs_mult. apply Rmult_le_compat; auto using Rabs_pos. Qed.
(* Cauchy-Schwarz sous la forme utile : |p.a| <= |p| |a| *)
Lemma cs2 p1 p2 a b n r : 0<=n -> 0<=r -> n^2 = p1^2+p2^2 -> r^2 = a^2+b^2 -> Rabs (p1*a+p2*b)<=n*r.
Proof. intros Hn Hr En Er. apply abs_sq. now apply Rmult_le_pos. rewrite Rpow_mult_distr,En,Er. pose proof (pow2_ge_0 (p1*b-p2*a)). nra. Qed.
Section Etat.
Variable e:etat.
Notation r12 := (R12 e). Notation r13 := (R13 e). Notation r23 := (R23 e). Notation s := (sp (R12 e) (R13 e) (R23 e)).
Notation wa := (wA r12 r13 r23 (va12 e) (va13 e)). Notation wb := (wB r12 r13 r23 (vb12 e) (vb23 e)). Notation Q := (vQ3 e).
Hypotheses (H12:0<r12)(H13:0<r13)(H23:0<r23) (t12:r12<=r13+r23) (t13:r13<=r12+r23) (t23:r23<=r12+r13).
Lemma r2_12 : r12^2 = ax e^2+ay e^2. Proof. unfold R12 in *. apply pow2_sqrt, Rlt_le, arg, H12. Qed.
Lemma r2_13 : r13^2 = bx e^2+by_ e^2. Proof. unfold R13 in *. apply pow2_sqrt, Rlt_le, arg, H13. Qed.
Lemma r2_23 : r23^2 = gx e^2+gy e^2. Proof. unfold R23 in *. apply pow2_sqrt, Rlt_le, arg, H23. Qed.
Lemma sq_n a b : exists n, 0<=n /\ n^2 = a^2+b^2.
Proof. exists (sqrt (a^2+b^2)). split. apply sqrt_pos. apply pow2_sqrt. pose proof (pow2_ge_0 a). pose proof (pow2_ge_0 b). lra. Qed.
(* wA = A' r12 r13/s, wB = B' r12 r23/s avec |A'|,|B'| <= v, v^2 = 2U *)
Lemma impul v : 0<=v -> v^2 = 2*vU e -> vT e<=vU e -> exists A B, Rabs A<=v /\ Rabs B<=v /\ wa = A*(r12*r13/s) /\ wb = B*(r12*r23/s).
Proof. intros Hv Ev HT. assert (S:0<s) by (unfold sp; lra).
 assert (V: v11 e+v22 e+v33 e<=v^2) by (rewrite Ev; unfold vT,TP in HT; lra).
 assert (V1: 0<=v11 e) by (unfold v11; pose proof (pow2_ge_0 (px e)); pose proof (pow2_ge_0 (py e)); lra). assert (V2: 0<=v22 e) by (unfold v22; pose proof (pow2_ge_0 (qx e)); pose proof (pow2_ge_0 (qy e)); lra). assert (V3: 0<=v33 e) by (unfold v33; pose proof (pow2_ge_0 (rx e)); pose proof (pow2_ge_0 (ry e)); lra).
 destruct (sq_n (px e) (py e)) as [n1 [N1 E1]]. destruct (sq_n (qx e) (qy e)) as [n2 [N2 E2]].
 assert (L1: n1<=v). { apply Rsqr_incr_0; auto. unfold Rsqr. unfold v11 in *. lra. } assert (L2: n2<=v). { apply Rsqr_incr_0; auto. unfold Rsqr. unfold v22 in *. lra. }
 assert (a1: Rabs (va12 e)<=v*r12). { unfold va12. eapply Rle_trans. apply (cs2 _ _ _ _ n1 r12); auto; try lra. apply r2_12. apply Rmult_le_compat_r; lra. }
 assert (a2: Rabs (va13 e)<=v*r13). { unfold va13. eapply Rle_trans. apply (cs2 _ _ _ _ n1 r13); auto; try lra. apply r2_13. apply Rmult_le_compat_r; lra. }
 assert (b1: Rabs (vb12 e)<=v*r12). { unfold vb12. rewrite Rabs_Ropp. eapply Rle_trans. apply (cs2 _ _ _ _ n2 r12); auto; try lra. apply r2_12. apply Rmult_le_compat_r; lra. }
 assert (b2: Rabs (vb23 e)<=v*r23). { unfold vb23. eapply Rle_trans. apply (cs2 _ _ _ _ n2 r23); auto; try lra. apply r2_23. apply Rmult_le_compat_r; lra. }
 exists ((va12 e/r12+va13 e/r13)/2),((vb12 e/r12+vb23 e/r23)/2).
 assert (D: forall x r, 0<r -> Rabs x<=v*r -> -v<=x/r<=v). { intros x r Hr Hx. apply abs_le_i in Hx. split; [apply Rmult_le_reg_r with r|apply Rmult_le_reg_r with r]; auto; replace (x/r*r) with x by (field; lra); lra. }
 pose proof (D _ _ H12 a1). pose proof (D _ _ H13 a2). pose proof (D _ _ H12 b1). pose proof (D _ _ H23 b2).
 repeat split; try (apply Rabs_le; lra). unfold wA. field. repeat split; lra. unfold wB. field. repeat split; lra. Qed.
(* les quatre coefficients de F dans ces variables *)
Definition g3 := (8*s^2+35*T1 r12 r13 r23*T2 r12 r13 r23+4*(T1 r12 r13 r23^2+T2 r12 r13 r23^2))/(8*s^2).
Definition gA := (25*T2 r12 r13 r23*s+48*T1 r12 r13 r23*T2 r12 r13 r23+20*T1 r12 r13 r23^2)*r12*r13/(8*s^4).
Definition gB := (25*T1 r12 r13 r23*s+48*T1 r12 r13 r23*T2 r12 r13 r23+20*T2 r12 r13 r23^2)*r12*r23/(8*s^4).
Definition gC := 6*r12*(r12*r13/s)*(r12*r23/s)/(8*s^2).
Lemma t12s : 0<=T1 r12 r13 r23 /\ 0<=T2 r12 r13 r23 /\ T1 r12 r13 r23+T2 r12 r13 r23 = r12 /\ r12<=s /\ r13<=s /\ r23<=s /\ 0<s.
Proof. unfold T1,T2,sp. repeat split; lra. Qed.
Lemma F_dec A B : wa = A*(r12*r13/s) -> wb = B*(r12*r23/s) -> FV r12 r13 r23 (va12 e) (va13 e) (vb12 e) (vb23 e) (vc13 e) (vc23 e) = (g3+gC*(A*B))*Q-gA*A-gB*B.
Proof. intros Ha Hb. destruct t12s as [_ [_ [E [_ [_ [_ S]]]]]]. unfold FV. rewrite Ha,Hb. change (Etats2.Q3 r12 r13 r23 (vc13 e) (vc23 e)) with Q. unfold Fw. rewrite E. unfold g3,gA,gB,gC. field. lra. Qed.
Lemma g3_b : 1<=g3<=26/10.
Proof. destruct t12s as [a [b [E [L [_ [_ S]]]]]]. unfold g3. set (x := T1 r12 r13 r23) in *. set (y := T2 r12 r13 r23) in *. assert (P: 0<8*s^2) by (apply Rmult_lt_0_compat; [lra|now apply pow_lt]).
 assert (xy: 0<=x*y) by (now apply Rmult_le_pos). assert (Z: (x+y)^2<=s^2) by (apply pow_incr; lra). assert (W: 4*(x*y)<=(x+y)^2) by (pose proof (pow2_ge_0 (x-y)); lra). split.
 - apply Rmult_le_reg_r with (8*s^2); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. pose proof (pow2_ge_0 x). pose proof (pow2_ge_0 y). lra.
 - apply Rmult_le_reg_r with (8*s^2); auto. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l by lra. replace (x^2+y^2) with ((x+y)^2-2*(x*y)) by ring. lra. Qed.
Lemma lin_b x y r : 0<=x -> 0<=y -> x+y<=s -> 0<=r<=s -> 0<=(25*y*s+48*x*y+20*x^2)*(x+y)*r/(8*s^4)<=73/8*((x+y)/s)^2.
Proof. intros Hx Hy Hs Hr. destruct t12s as [_ [_ [_ [_ [_ [_ S]]]]]]. assert (P: 0<s^4) by (now apply pow_lt). assert (P2: 0<s^2) by (now apply pow_lt).
 assert (xy: 0<=x*y) by (now apply Rmult_le_pos). assert (ys: 0<=y*s) by (apply Rmult_le_pos; lra). pose proof (pow2_ge_0 x) as x2.
 assert (B: 0<=25*y*s+48*x*y+20*x^2<=73*((x+y)*s)). { split. lra. assert (x*y<=y*s) by (rewrite (Rmult_comm x y); apply Rmult_le_compat_l; lra). assert (x^2<=x*s) by (simpl; rewrite Rmult_1_r; apply Rmult_le_compat_l; lra). assert (0<=x*s) by (apply Rmult_le_pos; lra). lra. }
 split.
 - apply Rmult_le_pos. repeat apply Rmult_le_pos; lra. apply Rlt_le,Rinv_0_lt_compat; lra.
 - apply Rmult_le_reg_r with (8*s^4); [lra|]. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. replace (73/8*((x+y)/s)^2*(8*s^4)) with (73*((x+y)*s)*((x+y)*s)) by (field; lra).
   rewrite Rmult_assoc. apply Rmult_le_compat; try lra. apply Rmult_le_pos; lra. apply Rmult_le_compat_l; lra. Qed.
Lemma gA_b : 0<=gA<=73/8*(r12/s)^2.
Proof. destruct t12s as [a [b [E [L [L2 [_ S]]]]]]. unfold gA. pose proof (lin_b _ _ r13 a b ltac:(lra) ltac:(lra)) as H. rewrite E in H. exact H. Qed.
Lemma gB_b : 0<=gB<=73/8*(r12/s)^2.
Proof. destruct t12s as [a [b [E [L [L2 [L3 S]]]]]]. unfold gB. pose proof (lin_b _ _ r23 b a ltac:(lra) ltac:(lra)) as H. replace (T2 r12 r13 r23+T1 r12 r13 r23) with r12 in H by lra.
 replace (48*T1 r12 r13 r23*T2 r12 r13 r23) with (48*T2 r12 r13 r23*T1 r12 r13 r23) by ring. exact H. Qed.
Lemma gC_b : 0<=gC /\ gC*(2*vU e)<=9/2*(r12/s)^2.
Proof. destruct t12s as [_ [_ [_ [L [L2 [L3 S]]]]]]. assert (P: 0<s^4) by (now apply pow_lt). unfold gC. split.
 - apply Rmult_le_pos. repeat apply Rmult_le_pos; try lra; apply Rlt_le,Rinv_0_lt_compat; lra. apply Rlt_le,Rinv_0_lt_compat. apply Rmult_lt_0_compat; [lra|now apply pow_lt].
 - replace (6*r12*(r12*r13/s)*(r12*r23/s)/(8*s^2)*(2*vU e)) with (3/2*(r13*r23+r12*r23+r12*r13)/s^2*(r12/s)^2) by (unfold vU,UP; field; repeat split; lra).
   apply Rmult_le_compat_r. apply pow2_ge_0. apply Rmult_le_reg_r with (s^2). now apply pow_lt. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l by (apply pow_nonzero; lra).
   assert (r13*r23<=s^2) by (simpl; rewrite Rmult_1_r; apply Rmult_le_compat; lra). assert (r12*r23<=s^2) by (simpl; rewrite Rmult_1_r; apply Rmult_le_compat; lra). assert (r12*r13<=s^2) by (simpl; rewrite Rmult_1_r; apply Rmult_le_compat; lra). lra. Qed.
Notation F := (FV r12 r13 r23 (va12 e) (va13 e) (vb12 e) (vb23 e) (vc13 e) (vc23 e)).
Lemma U0 : 0<vU e. Proof. unfold vU,UP,Rdiv. rewrite !Rmult_1_l. repeat apply Rplus_lt_0_compat; now apply Rinv_0_lt_compat. Qed.
Lemma rap : 0<=(r12/s)^2<=1. Proof. destruct t12s as [_ [_ [_ [L [_ [_ S]]]]]]. split. apply pow2_ge_0. replace 1 with (1^2) by ring. apply pow_incr. split. apply Rlt_le,Rdiv_lt_0_compat; lra. apply Rmult_le_reg_r with s; auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l; lra. Qed.
Theorem F_sq : vT e<=vU e -> F^2 <= 1352*(vU e+Q^2).
Proof. intro HT. pose proof U0 as PU. set (v := sqrt (2*vU e)). assert (Pv: 0<=v) by apply sqrt_pos. assert (Ev: v^2 = 2*vU e) by (apply pow2_sqrt; lra).
 destruct (impul v Pv Ev HT) as [A [B [HA [HB [Ea Eb]]]]]. rewrite (F_dec A B Ea Eb). pose proof g3_b as b3. pose proof gA_b as [ba0 ba]. pose proof gB_b as [bb0 bb]. pose proof gC_b as [bc0 bc]. pose proof rap as rp.
 assert (KA: Rabs (gA*A)<=73/8*v). { apply prod_abs; auto. rewrite Rabs_pos_eq by auto. lra. } assert (KB: Rabs (gB*B)<=73/8*v). { apply prod_abs; auto. rewrite Rabs_pos_eq by auto. lra. }
 assert (KC: Rabs (gC*(A*B))<=9/2). { apply Rle_trans with (gC*v^2). 2: rewrite Ev; lra. rewrite Rabs_mult,(Rabs_pos_eq gC) by auto. apply Rmult_le_compat_l; auto. replace (v^2) with (v*v) by ring. now apply prod_abs. }
 assert (K1: Rabs ((g3+gC*(A*B))*Q)<=71/10*Rabs Q). { rewrite Rabs_mult. apply Rmult_le_compat_r. apply Rabs_pos. apply abs_le_i in KC. apply Rabs_le. lra. }
 set (z := Rabs Q) in *. assert (z2: z^2 = Q^2) by (unfold z; rewrite pow2_abs; reflexivity). assert (z0: 0<=z) by apply Rabs_pos. rewrite <- z2.
 apply abs_le_i in KA. apply abs_le_i in KB. apply abs_le_i in K1. set (X := (g3+gC*(A*B))*Q-gA*A-gB*B). assert (HX: Rabs X<=71/10*z+73/4*v) by (apply Rabs_le; unfold X; lra).
 rewrite <- (pow2_abs X). apply Rle_trans with ((71/10*z+73/4*v)^2). apply pow_incr. split; auto using Rabs_pos. pose proof (pow2_ge_0 (71/10*z-73/4*v)). pose proof (pow2_ge_0 z). nra. Qed.
End Etat.
