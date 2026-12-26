(* Formes affines : le reel r est represente par (c,x,y,z,e) avec |r 2^22 - (c + x dx + y dy + z dz)| <= e, ou |dx|,|dy|,|dz| <= 1. Entiers exacts, arrondis explicites. *)
From Coq Require Import Reals ZArith Lra Lia Psatz Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Open Scope R_scope.
Notation zz := BigZ.to_Z. Notation big := BigZ.t.
Definition U := IZR (2^22).
Record T := mkT { tc:big; tx:big; ty:big; tz:big; te:big }.
Section Code. Local Open Scope bigZ_scope.
Definition PP := 22. Definition sh x := BigZ.shiftr x PP. Definition ro t := BigZ.abs (tx t)+BigZ.abs (ty t)+BigZ.abs (tz t)+te t.
Definition tlo t := tc t-ro t. Definition thi t := tc t+ro t. Definition tmag t := BigZ.abs (tc t)+ro t.
Definition tent n := mkT (BigZ.shiftl n PP) 0 0 0 0.
Definition trat n d := mkT (BigZ.shiftl n PP/d) 0 0 0 1.
Definition tadd p q := mkT (tc p+tc q) (tx p+tx q) (ty p+ty q) (tz p+tz q) (te p+te q).
Definition tsub p q := mkT (tc p-tc q) (tx p-tx q) (ty p-ty q) (tz p-tz q) (te p+te q).
Definition tsc k p := mkT (k*tc p) (k*tx p) (k*ty p) (k*tz p) (BigZ.abs k*te p).
Definition tmul p q := mkT (sh (tc p*tc q)) (sh (tc p*tx q+tc q*tx p)) (sh (tc p*ty q+tc q*ty p)) (sh (tc p*tz q+tc q*tz p)) (sh (BigZ.abs (tc p)*te q+BigZ.abs (tc q)*te p+ro p*ro q)+5).
Definition tsq p := let m := ro p*ro p in mkT (BigZ.shiftr (2*(tc p*tc p)+m) 23) (sh (2*(tc p*tx p))) (sh (2*(tc p*ty p))) (sh (2*(tc p*tz p))) (BigZ.shiftr (m+4*(BigZ.abs (tc p)*te p)) 23+5).
Definition t01 := mkT 2097152 0 0 0 2097152.
Definition tquo n d := let l := tlo d in if 0<?l then
  let q := BigZ.shiftl (tc n) PP/tc d in let f v w := (BigZ.shiftl v PP-q*w)/tc d in
  let p := mkT q (f (tx n) (tx d)) (f (ty n) (ty d)) (f (tz n) (tz d)) 0 in
  let r := mkT (tc p) (tx p) (ty p) (tz p) (BigZ.shiftl (tmag (tsub n (tmul p d))) PP/l+1) in
  if (0-1000000<?tlo r) && (thi r<?5200000) then r else t01 else t01.
End Code.
Lemma U0 : 0<U. Proof. unfold U. apply IZR_lt. reflexivity. Qed.
Lemma sr a n : (0<=n)%Z -> IZR (Z.shiftr a n) <= IZR a/IZR (2^n) < IZR (Z.shiftr a n)+1.
Proof. intro Hn. rewrite Z.shiftr_div_pow2 by lia. assert (D: (0<2^n)%Z) by (apply Z.pow_pos_nonneg; lia). pose proof (Z.div_mod a (2^n) ltac:(lia)) as E. pose proof (Z.mod_pos_bound a (2^n) D) as [B1 B2].
 assert (D': 0<IZR (2^n)) by now apply IZR_lt. apply IZR_le in B1. apply IZR_lt in B2. rewrite E at 2 3. rewrite plus_IZR,mult_IZR.
 replace ((IZR (2^n)*IZR (a/2^n)+IZR (a mod 2^n))/IZR (2^n)) with (IZR (a/2^n)+IZR (a mod 2^n)/IZR (2^n)) by (field; lra).
 assert (0<=IZR (a mod 2^n)/IZR (2^n)) by (apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; lra]).
 assert (IZR (a mod 2^n)/IZR (2^n)<1) by (apply (Rmult_lt_reg_r (IZR (2^n))); auto; unfold Rdiv; rewrite Rmult_assoc,Rinv_l; lra). lra. Qed.
Lemma sh_ok a : IZR (zz (sh a)) <= IZR (zz a)/U < IZR (zz (sh a))+1.
Proof. unfold sh. rewrite BigZ.spec_shiftr. apply (sr (zz a) 22). lia. Qed.
Lemma sh23 a : IZR (zz (BigZ.shiftr a 23)) <= IZR (zz a)/(2*U) < IZR (zz (BigZ.shiftr a 23))+1.
Proof. rewrite BigZ.spec_shiftr. replace (2*U) with (IZR (2^23)). apply (sr (zz a) 23). lia. unfold U. rewrite <- mult_IZR. f_equal. Qed.
Lemma dv a d : (0<d)%Z -> IZR (a/d) <= IZR a/IZR d < IZR (a/d)+1.
Proof. intro D. pose proof (Z.div_mod a d ltac:(lia)) as E. pose proof (Z.mod_pos_bound a d D) as [B1 B2]. assert (D': 0<IZR d) by now apply IZR_lt. apply IZR_le in B1. apply IZR_lt in B2. rewrite E at 2 3. rewrite plus_IZR,mult_IZR.
 replace ((IZR d*IZR (a/d)+IZR (a mod d))/IZR d) with (IZR (a/d)+IZR (a mod d)/IZR d) by (field; lra).
 assert (0<=IZR (a mod d)/IZR d) by (apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; lra]).
 assert (IZR (a mod d)/IZR d<1) by (apply (Rmult_lt_reg_r (IZR d)); auto; unfold Rdiv; rewrite Rmult_assoc,Rinv_l; lra). lra. Qed.
Lemma shl a : IZR (zz (BigZ.shiftl a PP)) = IZR (zz a)*U.
Proof. rewrite BigZ.spec_shiftl. change (zz PP) with 22%Z. rewrite Z.shiftl_mul_pow2 by lia. rewrite mult_IZR. reflexivity. Qed.
Lemma ez (x:big) : IZR (Z.abs (zz x)) = Rabs (IZR (zz x)). Proof. now rewrite abs_IZR. Qed.
Ltac bz := repeat (rewrite ?BigZ.spec_add,?BigZ.spec_sub,?BigZ.spec_mul,?BigZ.spec_abs,?BigZ.spec_opp,?plus_IZR,?minus_IZR,?mult_IZR,?abs_IZR,?opp_IZR).
Section Sens.
Variables dx dy dz : R. Hypothesis Hx : Rabs dx <= 1. Hypothesis Hy : Rabs dy <= 1. Hypothesis Hz : Rabs dz <= 1.
Definition li t := IZR (zz (tx t))*dx+IZR (zz (ty t))*dy+IZR (zz (tz t))*dz.
Definition lin t := IZR (zz (tc t))+li t.
Definition ok (r:R) (t:T) := Rabs (r*U-lin t) <= IZR (zz (te t)).
Lemma un1 a b d : Rabs d<=1 -> Rabs a<=b -> Rabs (a*d)<=b.
Proof. intros H K. rewrite Rabs_mult. pose proof (Rabs_pos a). pose proof (Rabs_pos d). nra. Qed.
Lemma li_le t : Rabs (li t)<=Rabs (IZR (zz (tx t)))+Rabs (IZR (zz (ty t)))+Rabs (IZR (zz (tz t))).
Proof. unfold li. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; [|now apply un1,Rle_refl]. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; now apply un1,Rle_refl. Qed.
Lemma ro_ok t : IZR (zz (ro t)) = Rabs (IZR (zz (tx t)))+Rabs (IZR (zz (ty t)))+Rabs (IZR (zz (tz t)))+IZR (zz (te t)). Proof. unfold ro. bz. reflexivity. Qed.
Lemma te_p r t : ok r t -> 0<=IZR (zz (te t)). Proof. unfold ok. intro H. pose proof (Rabs_pos (r*U-lin t)). lra. Qed.
Lemma ok_b r t : ok r t -> Rabs (r*U-IZR (zz (tc t)))<=IZR (zz (ro t)).
Proof. intro H. rewrite ro_ok. pose proof (li_le t) as L. replace (r*U-IZR (zz (tc t))) with ((r*U-lin t)+li t) by (unfold lin; ring). eapply Rle_trans; [apply Rabs_triang|]. unfold ok in H. lra. Qed.
Lemma ok_lo r t : ok r t -> IZR (zz (tlo t))<=r*U. Proof. intro H. apply ok_b,Rabs_le_between in H. unfold tlo. bz. lra. Qed.
Lemma ok_hi r t : ok r t -> r*U<=IZR (zz (thi t)). Proof. intro H. apply ok_b,Rabs_le_between in H. unfold thi. bz. lra. Qed.
Lemma ok_mag r t : ok r t -> Rabs (r*U)<=IZR (zz (tmag t)).
Proof. intro H. apply ok_b in H. unfold tmag. bz. replace (r*U) with ((r*U-IZR (zz (tc t)))+IZR (zz (tc t))) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma ent_ok n : ok (IZR (zz n)) (tent n). Proof. unfold ok,lin,li,tent. cbn [tc tx ty tz te]. rewrite shl. change (zz 0%bigZ) with 0%Z. replace (IZR (zz n)*U-(IZR (zz n)*U+(0*dx+0*dy+0*dz))) with 0 by ring. rewrite Rabs_R0. lra. Qed.
Lemma rat_ok n d : (0<zz d)%Z -> ok (IZR (zz n)/IZR (zz d)) (trat n d).
Proof. intro D. unfold ok,lin,li,trat. cbn [tc tx ty tz te]. rewrite BigZ.spec_div. pose proof (dv (zz (BigZ.shiftl n PP)) (zz d) D) as H. rewrite shl in H. change (zz 0%bigZ) with 0%Z. change (zz 1%bigZ) with 1%Z.
 replace (IZR (zz n)*U/IZR (zz d)) with (IZR (zz n)/IZR (zz d)*U) in H by (unfold Rdiv; ring). apply Rabs_le. lra. Qed.
Lemma add_ok r s p q : ok r p -> ok s q -> ok (r+s) (tadd p q).
Proof. unfold ok,lin,li,tadd. cbn [tc tx ty tz te]. intros H K. bz. eapply Rle_trans; [|apply (Rplus_le_compat _ _ _ _ H K)]. eapply Rle_trans; [|apply Rabs_triang]. apply Req_le. f_equal. ring. Qed.
Lemma sub_ok r s p q : ok r p -> ok s q -> ok (r-s) (tsub p q).
Proof. unfold ok,lin,li,tsub. cbn [tc tx ty tz te]. intros H K. bz. rewrite <- (Rabs_Ropp (s*U-_)) in K. eapply Rle_trans; [|apply (Rplus_le_compat _ _ _ _ H K)]. eapply Rle_trans; [|apply Rabs_triang]. apply Req_le. f_equal. ring. Qed.
Lemma sc_ok k r p : ok r p -> ok (IZR (zz k)*r) (tsc k p).
Proof. unfold ok,lin,li,tsc. cbn [tc tx ty tz te]. intro H. bz. eapply Rle_trans; [|apply Rmult_le_compat_l; [apply Rabs_pos|exact H]]. rewrite <- Rabs_mult. apply Req_le. f_equal. ring. Qed.
Lemma mul_ok r s p q : ok r p -> ok s q -> ok (r*s) (tmul p q).
Proof. intros H K. pose proof (te_p _ _ H) as e1. pose proof (te_p _ _ K) as e2. pose proof (li_le p) as l1. pose proof (li_le q) as l2. pose proof (ro_ok p) as R1. pose proof (ro_ok q) as R2. pose proof U0 as u0.
 pose proof (ok_b _ _ H) as B1. pose proof (ok_b _ _ K) as B2.
 unfold ok in *. unfold lin in H,K. unfold tmul,lin,li. cbn [tc tx ty tz te].
 set (c1 := IZR (zz (tc p))) in *. set (c2 := IZR (zz (tc q))) in *. set (d1 := r*U-(c1+li p)) in *. set (d2 := s*U-(c2+li q)) in *.
 pose proof (sh_ok (tc p*tc q)) as S0. pose proof (sh_ok (tc p*tx q+tc q*tx p)) as S1. pose proof (sh_ok (tc p*ty q+tc q*ty p)) as S2. pose proof (sh_ok (tc p*tz q+tc q*tz p)) as S3.
 pose proof (sh_ok (BigZ.abs (tc p)*te q+BigZ.abs (tc q)*te p+ro p*ro q)) as S4.
 rewrite BigZ.spec_add,plus_IZR. change (IZR (zz 5%bigZ)) with 5. revert S0 S1 S2 S3 S4. bz. fold c1 c2.
 set (k0 := IZR (zz (sh (tc p*tc q)))). set (k1 := IZR (zz (sh (tc p*tx q+tc q*tx p)))). set (k2 := IZR (zz (sh (tc p*ty q+tc q*ty p)))). set (k3 := IZR (zz (sh (tc p*tz q+tc q*tz p)))).
 set (k4 := IZR (zz (sh (BigZ.abs (tc p)*te q+BigZ.abs (tc q)*te p+ro p*ro q)))). intros S0 S1 S2 S3 S4.
 set (E := Rabs c1*IZR (zz (te q))+Rabs c2*IZR (zz (te p))+IZR (zz (ro p))*IZR (zz (ro q))) in *.
 assert (M: Rabs (r*s*U-(c1*c2+c1*li q+c2*li p)/U)<=E/U).
 { replace (r*s*U-(c1*c2+c1*li q+c2*li p)/U) with ((c1*d2+c2*d1+(r*U-c1)*(s*U-c2))/U) by (unfold d1,d2; field; lra). unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/U)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto).
   apply Rmult_le_compat_r. apply Rlt_le,Rinv_0_lt_compat; auto. eapply Rle_trans; [apply Rabs_triang|]. unfold E. apply Rplus_le_compat.
   eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; rewrite Rabs_mult; apply Rmult_le_compat_l; auto using Rabs_pos. rewrite Rabs_mult. apply Rmult_le_compat; auto using Rabs_pos. }
 set (f0 := c1*c2/U-k0). set (f1 := (c1*IZR (zz (tx q))+c2*IZR (zz (tx p)))/U-k1). set (f2 := (c1*IZR (zz (ty q))+c2*IZR (zz (ty p)))/U-k2). set (f3 := (c1*IZR (zz (tz q))+c2*IZR (zz (tz p)))/U-k3).
 replace (r*s*U-(k0+(k1*dx+k2*dy+k3*dz))) with ((r*s*U-(c1*c2+c1*li q+c2*li p)/U)+(f0+f1*dx+f2*dy+f3*dz)) by (unfold f0,f1,f2,f3,li; field; lra).
 assert (F: Rabs (f0+f1*dx+f2*dy+f3*dz)<=4). { assert (g: forall f d, 0<=f<1 -> Rabs d<=1 -> Rabs (f*d)<=1). { intros f d h1 h2. rewrite Rabs_mult,(Rabs_right f) by lra. pose proof (Rabs_pos d). nra. }
   assert (G1: Rabs (f1*dx)<=1) by (apply g; auto; unfold f1; lra). assert (G2: Rabs (f2*dy)<=1) by (apply g; auto; unfold f2; lra). assert (G3: Rabs (f3*dz)<=1) by (apply g; auto; unfold f3; lra).
   apply Rabs_le_between in G1,G2,G3. apply Rabs_le. unfold f0 in *. lra. }
 eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma sq_ok r p : ok r p -> ok (r*r) (tsq p).
Proof. intro H. pose proof (te_p _ _ H) as e1. pose proof (li_le p) as l1. pose proof (ro_ok p) as R1. pose proof U0 as u0. pose proof (ok_b _ _ H) as B1.
 unfold ok in *. unfold lin in H. unfold tsq,lin,li. cbn [tc tx ty tz te].
 set (c1 := IZR (zz (tc p))) in *. set (d1 := r*U-(c1+li p)) in *. set (m := (ro p*ro p)%bigZ).
 pose proof (sh23 (2*(tc p*tc p)+m)) as S0. pose proof (sh_ok (2*(tc p*tx p))) as S1. pose proof (sh_ok (2*(tc p*ty p))) as S2. pose proof (sh_ok (2*(tc p*tz p))) as S3. pose proof (sh23 (m+4*(BigZ.abs (tc p)*te p))) as S4.
 rewrite BigZ.spec_add,plus_IZR. change (IZR (zz 5%bigZ)) with 5. revert S0 S1 S2 S3 S4. bz. change (IZR (zz 2%bigZ)) with 2. change (IZR (zz 4%bigZ)) with 4. fold c1.
 set (k0 := IZR (zz (BigZ.shiftr (2*(tc p*tc p)+m) 23))). set (k1 := IZR (zz (sh (2*(tc p*tx p))))). set (k2 := IZR (zz (sh (2*(tc p*ty p))))). set (k3 := IZR (zz (sh (2*(tc p*tz p))))). set (k4 := IZR (zz (BigZ.shiftr (m+4*(BigZ.abs (tc p)*te p)) 23))).
 assert (Mm: IZR (zz m) = IZR (zz (ro p))*IZR (zz (ro p))) by (unfold m; bz; reflexivity). rewrite Mm. set (a := IZR (zz (ro p))) in *. intros S0 S1 S2 S3 S4.
 set (w := r*U-c1). assert (W: 0<=w*w<=a*a). { split. apply Rle_0_sqr. pose proof (Rabs_pos w) as wp. fold w in B1. assert (Q: Rabs w*Rabs w<=a*a) by (apply Rmult_le_compat; lra). rewrite <- Rabs_mult in Q. rewrite Rabs_right in Q; auto. apply Rle_ge,Rle_0_sqr. }
 assert (D: Rabs (c1*d1)<=Rabs c1*IZR (zz (te p))) by (rewrite Rabs_mult; apply Rmult_le_compat_l; auto using Rabs_pos).
 assert (M: Rabs (r*r*U-((2*(c1*c1)+a*a)/(2*U)+2*c1*li p/U))<=(a*a+4*(Rabs c1*IZR (zz (te p))))/(2*U)).
 { replace (r*r*U-((2*(c1*c1)+a*a)/(2*U)+2*c1*li p/U)) with ((2*(w*w)-a*a+4*(c1*d1))/(2*U)) by (unfold w,d1; field; lra). unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/(2*U))) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra).
   apply Rmult_le_compat_r. apply Rlt_le,Rinv_0_lt_compat; lra. apply Rabs_le_between in D. apply Rabs_le. lra. }
 set (f0 := (2*(c1*c1)+a*a)/(2*U)-k0). set (f1 := 2*(c1*IZR (zz (tx p)))/U-k1). set (f2 := 2*(c1*IZR (zz (ty p)))/U-k2). set (f3 := 2*(c1*IZR (zz (tz p)))/U-k3).
 replace (r*r*U-(k0+(k1*dx+k2*dy+k3*dz))) with ((r*r*U-((2*(c1*c1)+a*a)/(2*U)+2*c1*li p/U))+(f0+f1*dx+f2*dy+f3*dz)) by (unfold f0,f1,f2,f3,li; field; lra).
 assert (F: Rabs (f0+f1*dx+f2*dy+f3*dz)<=4). { assert (g: forall f d, 0<=f<1 -> Rabs d<=1 -> Rabs (f*d)<=1). { intros f d h1 h2. rewrite Rabs_mult,(Rabs_right f) by lra. pose proof (Rabs_pos d). nra. }
   assert (G1: Rabs (f1*dx)<=1) by (apply g; auto; unfold f1; lra). assert (G2: Rabs (f2*dy)<=1) by (apply g; auto; unfold f2; lra). assert (G3: Rabs (f3*dz)<=1) by (apply g; auto; unfold f3; lra).
   apply Rabs_le_between in G1,G2,G3. apply Rabs_le. unfold f0 in *. lra. }
 eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma t01_ok r : 0<=r<=1 -> ok r t01.
Proof. intro H. unfold ok,lin,li,t01. cbn [tc tx ty tz te]. change (IZR (zz 0%bigZ)) with 0. change (IZR (zz 2097152%bigZ)) with 2097152. assert (E: U = 2*2097152) by (unfold U; rewrite <- mult_IZR; f_equal). rewrite E. apply Rabs_le. lra. Qed.
Lemma ltb_ok a b : (a<?b)%bigZ = true -> IZR (zz a)<IZR (zz b). Proof. rewrite BigZ.spec_ltb. intro H. apply IZR_lt. now apply Z.ltb_lt. Qed.
Lemma leb_ok a b : (a<=?b)%bigZ = true -> IZR (zz a)<=IZR (zz b). Proof. rewrite BigZ.spec_leb. intro H. apply IZR_le. now apply Z.leb_le. Qed.
Lemma quo_ok n d N D : 0<d -> 0<=n<=d -> ok n N -> ok d D -> ok (n/d) (tquo N D).
Proof. intros d0 Hn HN HD. assert (Q01: 0<=n/d<=1). { split. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat; auto. apply (Rmult_le_reg_r d); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l; lra. }
 unfold tquo. destruct (0<?tlo D)%bigZ eqn:L; [|now apply t01_ok]. cbv zeta.
 match goal with |- ok _ (if ?b then ?r else _) => destruct b; [|now apply t01_ok] end.
 set (p := mkT _ _ _ _ 0). apply ltb_ok in L. change (IZR (zz 0%bigZ)) with 0 in L. pose proof (ok_lo _ _ HD) as LD. pose proof U0 as u0.
 set (v := lin p/U). assert (Hv: ok v p). { unfold ok,v. replace (lin p/U*U-lin p) with 0 by (field; lra). rewrite Rabs_R0. change (zz (te p)) with 0%Z. lra. }
 pose proof (ok_mag _ _ (sub_ok _ _ _ _ HN (mul_ok _ _ _ _ Hv HD))) as M. set (g := tmag (tsub N (tmul p D))) in *.
 unfold ok. change (lin (mkT (tc p) (tx p) (ty p) (tz p) (BigZ.shiftl g PP/tlo D+1))) with (lin p). cbn [te]. rewrite BigZ.spec_add,plus_IZR,BigZ.spec_div. change (IZR (zz 1%bigZ)) with 1.
 assert (L': (0<zz (tlo D))%Z) by (apply lt_IZR; lra). pose proof (dv (zz (BigZ.shiftl g PP)) (zz (tlo D)) L') as [_ B]. rewrite shl in B. apply Rlt_le. eapply Rle_lt_trans; [|exact B].
 set (l := IZR (zz (tlo D))) in *. set (G := IZR (zz g)) in *. assert (G0: 0<=G) by (pose proof (Rabs_pos ((n-v*d)*U)); lra).
 assert (E: n/d*U-lin p = (n-v*d)*U*/d) by (unfold v; field; lra). rewrite E,Rabs_mult,(Rabs_right (/d)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto).
 apply Rle_trans with (G*/d). apply Rmult_le_compat_r; auto. apply Rlt_le,Rinv_0_lt_compat; auto. unfold Rdiv. rewrite Rmult_assoc. apply Rmult_le_compat_l; auto.
 apply (Rmult_le_reg_r (d*l)). nra. replace (/d*(d*l)) with l by (field; lra). replace (U*/l*(d*l)) with (d*U) by (field; lra). exact LD. Qed.
End Sens.
