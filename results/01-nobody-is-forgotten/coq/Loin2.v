(* Quand la paire (1,2) est serree et que le corps 3, loin, ne se rapproche pas : F >= -C/R. *)
From Coq Require Import Reals ZArith Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot.
Require Import Mecanique Forme2 Etats2 Limite2 Continu2 Mouvement2 Croissance2 Perm2 Taille2 Borne2 Bornee2.
Open Scope R_scope.
Section L.
Variable t0 ka:R. Variable q:mouvement. Hypothesis KA:0<ka.
Hypothesis N : forall t, t0<t -> newton 1 1 1 q t.
Hypothesis C : forall t, t0<t -> impx 1 1 1 q t = 0 /\ impy 1 1 1 q t = 0 /\ moment 1 1 1 q t = 0 /\ energie 1 1 1 q t = -ka.
Notation d := (d0 1 1 1 ka). Notation cc := (CC 1 1 1 ka).
Definition C1 := 4*(d^2*sqrt cc)+73*(d*sqrt (6*d))+1.
Lemma p0 : 0<d /\ 0<cc. Proof. destruct (pos0 1 1 1 ka) as [h1 [_ [_ [_ h5]]]]; auto; lra. Qed.
Lemma C1_p : 0<C1. Proof. destruct p0 as [h1 h2]. unfold C1. pose proof (sqrt_pos cc). pose proof (sqrt_pos (6*d)). pose proof (pow2_ge_0 d). assert (0<=d^2*sqrt cc) by (apply Rmult_le_pos; lra). assert (0<=d*sqrt (6*d)) by (apply Rmult_le_pos; lra). lra. Qed.
Theorem loin t : t0<t -> D12 q t<=d -> 3*d<=RR 1 1 q t -> 1<=RR 1 1 q t -> 0<=RV 1 1 q t -> -C1/RR 1 1 q t<=F2 q t.
Proof. intros Ht H1 H2 H2' H3. destruct p0 as [Pd Pc]. destruct (faits t0 ka q KA N C t Ht) as [r12 [r13 [r23 [S0 [LZ [EU [ET TU]]]]]]]. rewrite vF_eq. set (e := es 1 1 q t) in *.
 pose proof (N t Ht) as Nt. pose proof (nc12 _ _ _ _ _ Nt) as c12. pose proof (nc13 _ _ _ _ _ Nt) as c13. pose proof (nc23 _ _ _ _ _ Nt) as c23. destruct (tri3 q t) as [u1 [u2 u3]].
 destruct (proche 1 1 q Rlt_0_1 Rlt_0_1 t) as [[_ A1] [_ A2]]. set (R := RR 1 1 q t) in *. assert (PR: 0<R) by lra.
 destruct (C t Ht) as [px0 [py0 _]]. unfold impx in px0. unfold impy in py0.
 pose proof (croix 1 1 1 t0 ka q Rlt_0_1 Rlt_0_1 Rlt_0_1 KA N (fun t H => proj1 (C t H)) (fun t H => proj1 (proj2 (C t H))) (fun t H => proj1 (proj2 (proj2 (C t H)))) (fun t H => proj2 (proj2 (proj2 (C t H)))) t Ht H1 ltac:(fold R; lra)) as Cx.
 pose proof (R2 1 1 q t PR) as E2. fold R in E2.
 set (X := Xx 1 1 q t) in *. set (Y := Xy 1 1 q t) in *. set (a := vx3 q t) in *. set (b := vy3 q t) in *.
 assert (yx: Yx 1 1 q t = 3/2*a) by (unfold Yx; fold a; replace (1+1) with 2 by ring; lra). assert (yy: Yy 1 1 q t = 3/2*b) by (unfold Yy; fold b; replace (1+1) with 2 by ring; lra).
 assert (Sg: 0<=a*X+b*Y). { unfold RV in H3. fold X Y R in H3. rewrite yx,yy in H3. apply Rmult_le_reg_r with (3/2*/R). apply Rmult_lt_0_compat; [lra|now apply Rinv_0_lt_compat]. rewrite Rmult_0_l. replace ((a*X+b*Y)*(3/2*/R)) with ((X*(3/2*a)+Y*(3/2*b))/R) by (unfold Rdiv; ring). exact H3. }
 rewrite yx,yy in Cx. set (sg := a*X+b*Y) in *. set (ch := X*b-Y*a).
 assert (Ch: ch^2<=cc). { apply Rle_trans with ((X*(3/2*b)-Y*(3/2*a))^2); auto. replace ((X*(3/2*b)-Y*(3/2*a))^2) with (9/4*ch^2) by (unfold ch; field). pose proof (pow2_ge_0 ch). lra. }
 pose proof (sqrt_pos cc) as Sc. assert (Sq: sqrt cc^2 = cc) by (apply pow2_sqrt; lra).
 destruct (sq_n a b) as [n [Hn En]].
 assert (Bn: n*R<=sg+sqrt cc). { apply Rsqr_incr_0; try lra. 2: now apply Rmult_le_pos; lra. unfold Rsqr. replace (n*R*(n*R)) with (n^2*R^2) by ring. rewrite En,E2. replace ((a^2+b^2)*(X^2+Y^2)) with (sg^2+ch^2) by (unfold sg,ch; ring). assert (0<=2*(sg*sqrt cc)) by (assert (0<=sg*sqrt cc) by (now apply Rmult_le_pos); lra). replace ((sg+sqrt cc)*(sg+sqrt cc)) with (sg^2+2*(sg*sqrt cc)+sqrt cc^2) by ring. rewrite Sq. lra. }
 pose proof (e_rx 1 1 1 t0 q (Pxx t0 ka q C) t Ht) as ex1. pose proof (e_ry 1 1 1 t0 q (Pyy t0 ka q C) t Ht) as ey1. fold e in ex1,ey1. rewrite Rmult_1_l in ex1,ey1. fold a in ex1. fold b in ey1.
 set (D := a*(x1 q t-x2 q t)+b*(y1 q t-y2 q t)).
 assert (V1: vc13 e = sg-D/2) by (unfold vc13; rewrite ex1,ey1; unfold sg,D,X,Y,Xx,Xy,e; simpl; field). assert (V2: vc23 e = sg+D/2) by (unfold vc23; rewrite ex1,ey1; unfold gx,gy,sg,D,X,Y,Xx,Xy,e; simpl; field).
 assert (BD: Rabs D<=n*D12 q t). { apply cs2; auto; try lra. unfold D12,dist. apply pow2_sqrt, Rlt_le, arg, c12. } apply abs_le_i in BD.
 (* Q3 >= -d^2 sqrt(CC)/R *)
 assert (G1: n*D12 q t<=n*d) by (apply Rmult_le_compat_l; lra). assert (nd: 0<=n*d) by (apply Rmult_le_pos; lra).
 assert (Ps: 0<sp_ q t) by (unfold sp_; lra). assert (s1: R/2<=sp_ q t) by (unfold sp_; lra). assert (s3: R/2<=sp_ q t-D12 q t) by (unfold sp_; lra).
 set (num := D23 q t*vc13 e+D13 q t*vc23 e). assert (Nu: -(d^2*sqrt cc/(2*R))<=num).
 { unfold num. rewrite V1,V2. replace (D23 q t*(sg-D/2)+D13 q t*(sg+D/2)) with ((D13 q t+D23 q t)*sg+(D13 q t-D23 q t)*D/2) by field.
   assert (K1: Rabs ((D13 q t-D23 q t)*D)<=d*(n*d)). { apply prod_abs. apply Rabs_le; lra. apply Rabs_le; lra. } apply abs_le_i in K1.
   assert (K2: d*(n*d)<=d^2*(sg+sqrt cc)/R). { apply Rmult_le_reg_r with R; auto. replace (d^2*(sg+sqrt cc)/R*R) with (d^2*(sg+sqrt cc)) by (field; lra). replace (d*(n*d)*R) with (d^2*(n*R)) by ring. apply Rmult_le_compat_l; auto. apply pow2_ge_0. }
   assert (K3: d^2*sg/R<=d*sg). { apply Rmult_le_reg_r with R; auto. replace (d^2*sg/R*R) with (d*sg*d) by (field; lra). apply Rmult_le_compat_l. apply Rmult_le_pos; lra. lra. }
   assert (K4: 4*d*sg<=(D13 q t+D23 q t)*sg) by (apply Rmult_le_compat_r; lra). assert (0<=d*sg) by (apply Rmult_le_pos; lra).
   replace (d^2*(sg+sqrt cc)/R) with (d^2*sg/R+2*(d^2*sqrt cc/(2*R))) in K2 by (field; lra). lra. }
 assert (Dn: R^2/2<=2*sp_ q t*(sp_ q t-D12 q t)). { assert (R/2*(R/2)<=sp_ q t*(sp_ q t-D12 q t)) by (apply Rmult_le_compat; lra). replace (R^2/2) with (2*(R/2*(R/2))) by field. lra. }
 assert (PR2: 0<R^2/2) by (assert (0<R^2) by (now apply pow_lt); lra). set (z := d^2*sqrt cc). assert (Pz: 0<=z) by (unfold z; apply Rmult_le_pos; auto; apply pow2_ge_0). fold z in Nu.
 assert (BQ: -(z/R)<=vQ3 e). { assert (EQ: vQ3 e = num/(2*sp_ q t*(sp_ q t-D12 q t))) by (unfold vQ3,Q3,Pval,num; rewrite S0; unfold Etats2.T3; rewrite S0,r12,r13,r23; reflexivity). rewrite EQ. set (dn := 2*sp_ q t*(sp_ q t-D12 q t)) in *.
   apply Rmult_le_reg_r with dn. lra. replace (num/dn*dn) with num by (field; lra). apply Rle_trans with (-(z/(2*R))); auto. apply Ropp_le_cancel. replace (- -(z/(2*R))) with (z/(2*R)) by ring. replace (-(-(z/R)*dn)) with (z/R*dn) by ring.
   replace (z/(2*R)) with (z/R*(1/2)) by (field; lra). apply Rmult_le_compat_l. apply Rmult_le_pos; auto; apply Rlt_le,Rinv_0_lt_compat; auto. assert (1<=R^2) by (replace 1 with (1^2) by ring; apply pow_incr; lra). lra. }
 (* termes en p1, p2 *)
 pose proof (U0 e ltac:(rewrite r12; auto) ltac:(rewrite r13; auto) ltac:(rewrite r23; auto)) as PU.
 set (v := sqrt (2*vU e)). assert (Pv: 0<=v) by apply sqrt_pos. assert (Ev: v^2 = 2*vU e) by (apply pow2_sqrt; lra).
 assert (h12: 0<R12 e) by (rewrite r12; auto). assert (h13: 0<R13 e) by (rewrite r13; auto). assert (h23: 0<R23 e) by (rewrite r23; auto).
 assert (t12: R12 e<=R13 e+R23 e) by (rewrite r12,r13,r23; auto). assert (t13: R13 e<=R12 e+R23 e) by (rewrite r12,r13,r23; auto). assert (t23: R23 e<=R12 e+R13 e) by (rewrite r12,r13,r23; auto).
 destruct (impul e h12 h13 h23 v Pv Ev ltac:(lra)) as [A [B [HA [HB [Ea Eb]]]]]. rewrite (F_dec e h12 h13 h23 t12 t13 t23 A B Ea Eb).
 pose proof (g3_b e h12 h13 h23 t12 t13 t23) as b3. pose proof (gA_b e h12 h13 h23 t12 t13 t23) as [ba0 ba]. pose proof (gB_b e h12 h13 h23 t12 t13 t23) as [bb0 bb]. pose proof (gC_b e h12 h13 h23 t12 t13 t23) as [bc0 bc]. rewrite S0,r12 in ba,bb,bc.
 set (rho := D12 q t/sp_ q t) in *. assert (Pr: 0<rho) by (unfold rho; apply Rdiv_lt_0_compat; auto).
 assert (r1: rho<=2/5). { unfold rho. apply Rmult_le_reg_r with (sp_ q t); auto. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l by lra. unfold sp_ in *. lra. }
 assert (r2: rho^2<=4/25) by (replace (4/25) with ((2/5)^2) by field; apply pow_incr; lra).
 assert (KC: Rabs (gC e*(A*B))<=18/25). { apply Rle_trans with (gC e*v^2). 2: rewrite Ev; lra. rewrite Rabs_mult,(Rabs_pos_eq (gC e)) by auto. apply Rmult_le_compat_l; auto. replace (v^2) with (v*v) by ring. now apply prod_abs. } apply abs_le_i in KC.
 set (g := g3 e+gC e*(A*B)) in *. assert (gb: 0<g<=4) by (unfold g; lra).
 assert (zR: 0<=z/R) by (apply Rmult_le_pos; auto; apply Rlt_le,Rinv_0_lt_compat; auto).
 assert (M1: -(4*(z/R))<=g*vQ3 e). { apply Rle_trans with (g*(-(z/R))). 2: apply Rmult_le_compat_l; lra. assert (g*(z/R)<=4*(z/R)) by (apply Rmult_le_compat_r; lra). lra. }
 set (w := sqrt (6*d)). assert (Pw: 0<=w) by apply sqrt_pos. assert (Ew: w^2 = 6*d) by (apply pow2_sqrt; lra).
 assert (rv: D12 q t*v<=w). { apply Rsqr_incr_0; auto. 2: apply Rmult_le_pos; lra. unfold Rsqr. replace (D12 q t*v*(D12 q t*v)) with (D12 q t^2*v^2) by ring. replace (w*w) with (w^2) by ring. rewrite Ev,Ew,EU. unfold potentiel.
   assert (k: forall r, D12 q t<=r -> D12 q t^2*(1*1/r)<=D12 q t). { intros r Hr. apply Rmult_le_reg_r with r. lra. replace (D12 q t^2*(1*1/r)*r) with (D12 q t*D12 q t) by (field; lra). apply Rmult_le_compat_l; lra. }
   pose proof (k (D12 q t) (Rle_refl _)). pose proof (k (D13 q t) ltac:(lra)). pose proof (k (D23 q t) ltac:(lra)). lra. }
 assert (rw: rho^2*v<=4*(d*w)/R). { replace (rho^2*v) with (D12 q t*(D12 q t*v)/sp_ q t^2) by (unfold rho; field; lra). apply Rle_trans with (d*w/(R/2)^2).
   - assert (P1: 0<(R/2)^2) by (apply pow_lt; lra). assert (P2: 0<sp_ q t^2) by (now apply pow_lt). unfold Rdiv at 1 2. apply Rmult_le_compat. apply Rmult_le_pos; [lra|apply Rmult_le_pos; lra]. apply Rlt_le,Rinv_0_lt_compat; auto. apply Rmult_le_compat; try lra. apply Rmult_le_pos; lra. apply Rinv_le_contravar; auto. apply pow_incr; lra.
   - replace (d*w/(R/2)^2) with (4*(d*w)/R*(/R)) by (field; lra). rewrite <- (Rmult_1_r (4*(d*w)/R)) at 2. apply Rmult_le_compat_l. apply Rmult_le_pos; [|apply Rlt_le,Rinv_0_lt_compat; auto]. assert (0<=d*w) by (apply Rmult_le_pos; lra). lra. rewrite <- Rinv_1. apply Rinv_le_contravar; lra. }
 assert (MA: Rabs (gA e*A)<=73/8*(4*(d*w)/R)). { apply Rle_trans with (73/8*rho^2*v). apply prod_abs; auto. rewrite Rabs_pos_eq; auto. rewrite Rmult_assoc. apply Rmult_le_compat_l; lra. }
 assert (MB: Rabs (gB e*B)<=73/8*(4*(d*w)/R)). { apply Rle_trans with (73/8*rho^2*v). apply prod_abs; auto. rewrite Rabs_pos_eq; auto. rewrite Rmult_assoc. apply Rmult_le_compat_l; lra. }
 apply abs_le_i in MA. apply abs_le_i in MB. unfold C1. fold z w. assert (0</R) by (now apply Rinv_0_lt_compat).
 replace (-(4*z+73*(d*w)+1)/R) with (-(4*(z/R))-2*(73/8*(4*(d*w)/R))-/R) by (field; lra). lra. Qed.
End L.
