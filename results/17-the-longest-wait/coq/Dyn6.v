(* L'horloge avance au moins a la vitesse om^3, a gauche (B <= 3/2) comme a droite (B >= 3/2) *)
From Coq Require Import Reals ZArith Lra Lia Psatz. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot. Require Import Champ Flot Bloc4 Lien2 Aire Mono Ricc Croit Dyn1 Dyn2 Dyn3 Dyn4 Dyn5. Require Import Aff Form Reel Ineg. Open Scope R_scope.
Section D.
Variables (y:R->nat->R)(h a0 b0 om:R). Hypotheses (h0:0<h)(o0:0<om)(o2:om*om = h/2)(M:Mv7 y h a0 b0).
Notation r := (rT y). Notation b := (bT y). Notation z := (zT y). Notation k := (kT y h). Notation V := (VT y). Notation S := (ST y). Notation B := (BT y h). Notation N := (NT y h).
Definition PL t := Hor ((z t+b t)/(1*om)) (gamL (B t) (r t) (b t) (z t)) om (r t).
Definition PD t := Hor ((z t+b t)/((2*B t-2)*om)) (gamM (/(2*B t-2)) (r t) (b t) (z t)) om (r t).
Section Pt.
Variable t:R. Hypothesis Ht : a0<=t<=b0. Hypothesis D0 : Dy (y t)<>0.
Let r0 : 0<r t := rT0 y h a0 b0 M t Ht.
Lemma Pq_p l : 0<l -> 0<Pq l om (b t) (z t).
Proof. intro L. unfold Pq. pose proof (Rle_0_sqr (z t+b t)) as X. unfold Rsqr in X. assert (0<l*l*(om*om)) by (repeat apply Rmult_lt_0_compat; auto). lra. Qed.
Lemma Db' : is_derive b t ((k t/2-r t*(b t*b t+om*om))/(r t*r t)). Proof. rewrite o2. exact (Db y h a0 b0 M t Ht). Qed.
Lemma EB : B t = r t*(b t*b t)+r t*(om*om). Proof. unfold BT. rewrite o2. ring. Qed.
Lemma EV : V t = 2*B t+k t. Proof. unfold kT. ring. Qed.
Lemma signe (G P Q:R) : 0<P -> 0<Q -> 0<=P*G*Q -> 0<=G/P. Proof. intros P0 Q0 H. assert (0<=G). { apply (Rmult_le_reg_l (P*Q)). now apply Rmult_lt_0_compat. lra. } unfold Rdiv. apply Rmult_le_pos; auto. now apply Rlt_le,Rinv_0_lt_compat. Qed.
Lemma signs (G P Q:R) : 0<P -> 0<Q -> 0<P*G*Q -> 0<G/P. Proof. intros P0 Q0 H. assert (0<G). { apply (Rmult_lt_reg_l (P*Q)). now apply Rmult_lt_0_compat. lra. } now apply Rdiv_lt_0_compat. Qed.
Lemma dPL : B t<=3/2 -> exists e, is_derive PL t (om*om*om*(1+e)) /\ 0<=e /\ (256<r t*(z t*z t) -> 0<e).
Proof. intro HB. pose proof r0 as R0. pose proof Db' as DB'. pose proof (Dr y h a0 b0 M t Ht) as DR. pose proof (Dz y h a0 b0 M t Ht D0) as DZ. pose proof (DB y h a0 b0 M t Ht) as DBB.
 set (b1 := (k t/2-r t*(b t*b t+om*om))/(r t*r t)) in *. set (z1 := -(r t*(z t*z t)+2*(r t*(b t*z t))+N t+k t/2)/(r t*r t)) in *.
 pose proof (d_gamL B r b z t (b t*k t/r t) (2*b t) b1 z1 R0 DBB DR DB' DZ) as DG. exists (Gq 1 0 (r t) (b t) (z t) om (N t) (gamL (B t) (r t) (b t) (z t)) (gamL1 (B t) (r t) (b t) (z t) (b t*k t/r t) (2*b t) b1 z1)/(r t*Pq 1 om (b t) (z t))).
 split. { exact (dHorloge (fun _ => 1) (fun t => gamL (B t) (r t) (b t) (z t)) r b z om t 0 _ (k t) (N t) Rlt_0_1 o0 R0 (dcst 1 t) DG DR DB' DZ). }
 destruct (formeY (y t) (M_c y h a0 b0 t M Ht)) as [F1 [_ F3]]. fold (VT y t) (ST y t) in F1,F3. pose proof (contr y h a0 b0 M t Ht D0) as Ct. pose proof EB as EB1. pose proof EV as EV1.
 set (p := sqrt (r t)). assert (p0: 0<p) by (now apply sqrt_lt_R0). assert (pp: p*p = r t) by (apply sqrt_sqrt; lra). set (w := 1-2/3*B t).
 assert (Ew: 3/2*(1-w) = B t) by (unfold w; field). assert (Ek: k t = 3*w+(V t-3)) by (unfold w; lra).
 pose proof (idL p (p*b t) (p*z t) w (V t-3) (S t-V t) om p0 o0) as I. rewrite Ew in I. specialize (I ltac:(rewrite pp; replace (p*b t*(p*b t)) with (p*p*(b t*b t)) by ring; rewrite pp; lra)). cbv zeta in I. rewrite <- Ek in I. rewrite pp in I.
 replace (p*b t/p) with (b t) in I by (field; lra). replace (p*z t/p) with (z t) in I by (field; lra). replace (2*(S t-V t)+15/2*k t) with (N t) in I by (unfold NT; ring). fold b1 in I. fold z1 in I.
 assert (aa: p*b t*(p*b t) = r t*(b t*b t)) by (rewrite <- pp; ring). assert (zz: p*z t*(p*z t) = r t*(z t*z t)) by (rewrite <- pp; ring). assert (ro: 0<r t*(om*om)) by (apply Rmult_lt_0_compat; auto; now apply Rmult_lt_0_compat).
 destruct (ineg_g w (p*b t) (p*z t) (V t-3) (S t-V t)) as [J1 J2]; auto. unfold w; lra. rewrite Ew,aa. lra. rewrite <- Ek,zz. exact Ct. rewrite <- I in J1,J2. pose proof (Rmult_lt_0_compat _ _ R0 (Pq_p 1 Rlt_0_1)) as Pp. split.
 - apply (signe _ _ 1); auto; lra. - intro H. apply (signs _ _ 1); auto; try lra. rewrite Rmult_1_r. apply J2. apply Rnot_le_lt. intro L. assert (Rabs (p*z t)*Rabs (p*z t)<=16*16) by (apply Rmult_le_compat; auto using Rabs_pos). rewrite <- Rabs_mult,zz,Rabs_right in H0; [lra|]. apply Rle_ge,Rmult_le_pos; [lra|apply Rle_0_sqr]. Qed.
Lemma dPD : 3/2<=B t -> exists e, is_derive PD t (om*om*om*(1+e)) /\ 0<=e /\ (256*(2*B t-2)^3<r t*(z t*z t) -> 0<e).
Proof. intro HB. pose proof r0 as R0. pose proof Db' as DB'. pose proof (Dr y h a0 b0 M t Ht) as DR. pose proof (Dz y h a0 b0 M t Ht D0) as DZ. pose proof (DB y h a0 b0 M t Ht) as DBB.
 set (b1 := (k t/2-r t*(b t*b t+om*om))/(r t*r t)) in *. set (z1 := -(r t*(z t*z t)+2*(r t*(b t*z t))+N t+k t/2)/(r t*r t)) in *. set (B1 := b t*k t/r t) in *. set (l := 2*B t-2). assert (l1: 1<=l) by (unfold l; lra). set (m := /l). assert (m0: 0<m) by (apply Rinv_0_lt_compat; lra). assert (m1: m<=1) by (unfold m; rewrite <- Rinv_1; apply Rinv_le_contravar; lra). assert (ml: m*l = 1) by (unfold m; field; lra).
 assert (DL: is_derive (fun t => 2*B t-2) t (2*B1)). { eapply dval. apply (dsub (fun t => 2*B t) (fun _ => 2)). apply (dmul (fun _ => 2) B). apply dcst. exact DBB. apply dcst. cbv beta. ring. }
 assert (DM: is_derive (fun t => /(2*B t-2)) t (-(2*B1)*(m*m))). { eapply dval. apply (dinv (fun t => 2*B t-2)). exact DL. fold l. lra. fold l. unfold m. field. lra. }
 pose proof (d_gamM (fun t => /(2*B t-2)) r b z t _ (2*b t) b1 z1 R0 DM DR DB' DZ) as DG. cbv beta in DG. fold l in DG. fold m in DG. exists (Gq l (2*B1) (r t) (b t) (z t) om (N t) (gamM m (r t) (b t) (z t)) (gamM1 m (r t) (b t) (z t) (-(2*B1)*(m*m)) (2*b t) b1 z1)/(r t*Pq l om (b t) (z t))).
 split. { exact (dHorloge (fun t => 2*B t-2) (fun t => gamM (/(2*B t-2)) (r t) (b t) (z t)) r b z om t (2*B1) _ (k t) (N t) ltac:(fold l; lra) o0 R0 DL DG DR DB' DZ). }
 destruct (formeY (y t) (M_c y h a0 b0 t M Ht)) as [F1 [_ F3]]. fold (VT y t) (ST y t) in F1,F3. pose proof (contr y h a0 b0 M t Ht D0) as Ct. pose proof (kpos y h a0 b0 M t Ht) as k0. pose proof EB as EB1. pose proof EV as EV1. clear DG DM DL DBB DR DZ DB'.
 set (p := sqrt (r t)). assert (p0: 0<p) by (now apply sqrt_lt_R0). assert (pp: p*p = r t) by (apply sqrt_sqrt; lra). set (e := sqrt m). assert (e0: 0<e) by (now apply sqrt_lt_R0). assert (ee: e*e = m) by (apply sqrt_sqrt; lra). assert (Bl: B t = 1+l/2) by (unfold l; field).
 assert (ro: 0<r t*(om*om)) by (apply Rmult_lt_0_compat; auto; now apply Rmult_lt_0_compat). assert (rb: r t*(b t*b t)<=1+l/2) by lra.
 pose proof (idD p e (p*b t*e) (p*z t*(e*e*e)) (m*k t) (m*m*m*(S t-V t)) om p0 e0 o0) as I. rewrite ee,pp in I. assert (im: /m = l) by (unfold m; apply Rinv_inv). rewrite im in I.
 replace (p*b t*e*(p*b t*e)/m) with (r t*(b t*b t)) in I by (rewrite <- pp,<- ee; field; lra). specialize (I ltac:(rewrite Bl in EB1; lra)). cbv zeta in I.
 replace (p*b t*e/e/p) with (b t) in I by (field; lra). replace (p*z t*(m*e)/(m*e)/p) with (z t) in I by (field; repeat split; lra). replace (m*k t/m) with (k t) in I by (field; lra). replace (m*m*m*(S t-V t)/(m*m*m)) with (S t-V t) in I by (field; lra). replace (2*(S t-V t)+15/2*k t) with (N t) in I by (unfold NT; ring).
 fold b1 in I. fold z1 in I. fold B1 in I. rewrite ?im in I. assert (E1: 1-m+m*k t = m*(V t-3)) by (rewrite EV1,Bl; replace (m*(2*(1+l/2)+k t-3)) with (m*l-m+m*k t) by field; rewrite ml; ring).
 assert (m2: 0<m*m) by now apply Rmult_lt_0_compat. assert (m3: 0<m*m*m) by now apply Rmult_lt_0_compat. assert (m4: 0<m*m*(m*m)) by now apply Rmult_lt_0_compat.
 assert (yy: p*z t*(m*e)*(p*z t*(m*e)) = r t*(z t*z t)*(m*m*m)) by (replace (p*z t*(m*e)*(p*z t*(m*e))) with (p*p*(z t*z t)*(m*m)*(e*e)) by ring; rewrite pp,ee; ring).
 destruct (ineg_d m (p*b t*e) (p*z t*(m*e)) (m*k t) (m*m*m*(S t-V t))) as [J1 J2]. lra.
 { replace (p*b t*e*(p*b t*e)) with (r t*(b t*b t)*m) by (rewrite <- pp,<- ee; ring). replace (1/2+m) with ((1+l/2)*m) by (replace ((1+l/2)*m) with (m+m*l/2) by field; rewrite ml; field). apply Rmult_le_compat_r; lra. }
 { apply Rmult_le_pos; lra. }
 { rewrite E1. set (d := V t-3) in *. set (s := S t-V t) in *. destruct F1 as [f1 [f2 f3]]. unfold hd. split; [|split].
   - replace (388/100*(m*m)*(m*d)) with (m*m*m*(388/100*d)) by ring. apply Rmult_le_compat_l; lra.
   - replace (508/100*(m*m)*(m*d)-285/1000*(m*m*m)) with (m*m*m*(508/100*d-285/1000)) by ring. apply Rmult_le_compat_l; lra.
   - replace ((m*d+5/4*m)*(m*d+5/4*m)*(m*d+5/4*m)-m*m*(m*d+3*m)) with (m*m*m*((d+5/4)*(d+5/4)*(d+5/4)-(d+3))) by ring. apply Rmult_le_compat_l; lra. }
 { rewrite E1,yy. replace (r t*(z t*z t)*(m*m*m)*(1/2*m-m*(V t-3))) with (m*m*(m*m)*(r t*(z t*z t)*(1/2-(V t-3)))) by ring. replace (8*(m*k t)*(m*(V t-3))*(m*m)) with (m*m*(m*m)*(8*(V t-3)*k t)) by ring. apply Rmult_le_compat_l; lra. }
 rewrite <- I in J1,J2. assert (l0: 0<l) by lra. pose proof (Rmult_lt_0_compat _ _ R0 (Pq_p l l0)) as Pp. assert (m6: 0<m*m*m*(m*m*m)) by now apply Rmult_lt_0_compat. split.
 - exact (signe _ _ _ Pp m6 J1). - intro H. fold l in H. apply (signs _ _ _ Pp m6). apply J2. apply Rnot_le_lt. intro L. assert (H2: Rabs (p*z t*(m*e))*Rabs (p*z t*(m*e))<=16*16) by (apply Rmult_le_compat; auto using Rabs_pos).
   rewrite <- Rabs_mult,yy,Rabs_right in H2; [|apply Rle_ge,Rmult_le_pos; [apply Rmult_le_pos; [lra|apply Rle_0_sqr]|lra]]. apply (Rmult_lt_compat_r (m*m*m)) in H; auto. replace (256*l^3*(m*m*m)) with (256*((m*l)*(m*l)*(m*l))) in H by ring. rewrite ml in H. lra. Qed.
Lemma egaux : B t = 3/2 -> PL t = PD t.
Proof. intro E. unfold PL,PD. rewrite E. replace (2*(3/2)-2) with 1 by field. unfold gamL,gamM. rewrite Rinv_1. replace (1-2/3*(3/2)) with 0 by field. replace (1-1) with 0 by ring. f_equal. ring. Qed.
End Pt.
End D.
