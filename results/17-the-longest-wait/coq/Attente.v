(* Entre deux alignements consecutifs, il s'ecoule moins de 3 pi/(4 om^3), ou om^2 = h/2. *)
From Coq Require Import Reals ZArith Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Champ Flot Bloc4 Gen5 Lien2 Aire Mono Ricc Croit Nouv Dyn1 Dyn2 Dyn3 Dyn4 Dyn6 Colle Bouts. Open Scope R_scope.
Section A.
Variables (y:R->nat->R)(h t0 t1 om:R). Hypotheses (h0:0<h)(o0:0<om)(o2:om*om = h/2)(M:Mv7 y h t0 t1)(t01:t0<t1).
Hypotheses (Z0:Dy (y t0) = 0)(Z1:Dy (y t1) = 0)(Zi:forall t, t0<t<t1 -> Dy (y t)<>0).
Notation r := (rT y). Notation b := (bT y). Notation z := (zT y). Notation B := (BT y h).
Definition Ps := Rec (PL y h om) (PD y h om) (fun t => B t-3/2).
Definition c3 := om*om*om.
Lemma c3p : 0<c3. Proof. unfold c3. repeat apply Rmult_lt_0_compat; auto. Qed.
Lemma CB t : t0<=t<=t1 -> continuous B t. Proof. intro H. eapply cont_der. exact (DB y h t0 t1 M t H). Qed.
Lemma Cphi t : t0<=t<=t1 -> continuous (fun t => B t-3/2) t. Proof. intro H. eapply cont_der. apply (dsub B (fun _ => 3/2)). exact (DB y h t0 t1 M t H). apply dcst. Qed.
Lemma HL t : t0<t<t1 -> B t-3/2<=0 -> exists e, is_derive (PL y h om) t e /\ c3<=e.
Proof. intros H N. destruct (dPL y h t0 t1 om o0 o2 M t ltac:(lra) (Zi t H) ltac:(lra)) as [e [D [E _]]]. exists (om*om*om*(1+e)). split; auto. pose proof c3p. fold c3. assert (0<=c3*e) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma HD t : t0<t<t1 -> 0<=B t-3/2 -> exists e, is_derive (PD y h om) t e /\ c3<=e.
Proof. intros H N. destruct (dPD y h t0 t1 om o0 o2 M t ltac:(lra) (Zi t H) ltac:(lra)) as [e [D [E _]]]. exists (om*om*om*(1+e)). split; auto. pose proof c3p. fold c3. assert (0<=c3*e) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma avance a c : t0<a -> a<=c -> c<t1 -> c3*(c-a)<=Ps c-Ps a.
Proof. intros A1 A2 A3. apply (recolle (PL y h om) (PD y h om) (fun t => B t-3/2) a c c3 A2). intros; apply Cphi; lra. intros; apply HL; auto; lra. intros; apply HD; auto; lra. intros t Ht E. apply egaux. lra. Qed.
Lemma Bp t : t0<=t<=t1 -> 0<B t. Proof. intro H. unfold BT. apply Rmult_lt_0_compat. exact (rT0 y h t0 t1 M t H). pose proof (Rle_0_sqr (b t)) as Q. unfold Rsqr in Q. lra. Qed.
(* une majoration commode, loin en z *)
Lemma majore : exists C, 0<C /\ forall t, t0<=t<=t1 -> (1<=z t /\ 2*Rabs (b t)<=z t -> Rabs (Ps t)<=C*/z t) /\ (1<= -z t /\ 2*Rabs (b t)<= -z t -> Rabs (Ps t-3/4*PI)<=C*/(-z t)).
Proof. destruct (majf r t0 t1 ltac:(lra)) as [Kr [Kr0 HR]]. intros t H. eapply cont_der. exact (Dr y h t0 t1 M t H). destruct (majf B t0 t1 ltac:(lra) CB) as [Kb [Kb0 HB]].
 set (L := 1+2*Kb). assert (L1: 1<=L) by (unfold L; lra). exists (3/4*(2*L*om)+om*(Kr*(5*(2*L*om*(2*L*om))))+1).
 assert (Cp: 0<=om*(Kr*(5*(2*L*om*(2*L*om))))) by (apply Rmult_le_pos; [lra|apply Rmult_le_pos; auto; apply Rmult_le_pos; [lra|apply Rle_0_sqr]]). assert (Lo: 0<2*L*om) by (apply Rmult_lt_0_compat; lra).
 split. lra. intros t Ht. pose proof (rT0 y h t0 t1 M t Ht) as r0. pose proof (Bp t Ht) as b0. pose proof (HR t Ht) as RK. rewrite Rabs_right in RK by lra. pose proof (HB t Ht) as BK. rewrite Rabs_right in BK by lra.
 (* l et g, dans les deux cas *)
 assert (X: exists l g, 1<=l<=L /\ Rabs g<=3*(Rabs (z t)+Rabs (b t)) /\ Ps t = Hor ((z t+b t)/(l*om)) g om (r t)).
 { unfold Ps,Rec. destruct (Rle_dec (B t-3/2) 0) as [N|N].
   - exists 1,(gamL (B t) (r t) (b t) (z t)). split. lra. split. apply gamL_b; lra. reflexivity.
   - exists (2*B t-2),(gamM (/(2*B t-2)) (r t) (b t) (z t)). split. unfold L. lra. split. apply gamM_b; auto. split. apply Rlt_le,Rinv_0_lt_compat; lra. rewrite <- Rinv_1. apply Rinv_le_contravar; lra. reflexivity. }
 destruct X as [l [g [Hl [Hg ->]]]]. assert (lo: 0<l*om) by (apply Rmult_lt_0_compat; lra).
 (* le cas positif, pour c = u/(l om), u >= zz/2 *)
 assert (P: forall zz bb g', 1<=zz -> 2*Rabs bb<=zz -> Rabs g'<=3*(zz+Rabs bb) -> Rabs (Hor ((zz+bb)/(l*om)) g' om (r t))<=(3/4*(2*L*om)+om*(Kr*(5*(2*L*om*(2*L*om))))+1)*/zz).
 { intros zz bb g' Z Bb Gg. assert (u0: zz/2<=zz+bb) by (pose proof (Rle_abs (-bb)) as Q; rewrite Rabs_Ropp in Q; lra). assert (c0: 0<(zz+bb)/(l*om)) by (apply Rdiv_lt_0_compat; lra). assert (Ic: /((zz+bb)/(l*om))<=2*L*om*/zz).
   { replace (/((zz+bb)/(l*om))) with (l*om*/(zz+bb)) by (field; repeat split; lra). replace (2*L*om*/zz) with (L*om*/(zz/2)) by (field; lra). apply Rmult_le_compat; try lra. apply Rlt_le,Rinv_0_lt_compat; lra. apply Rmult_le_compat_r; lra. apply Rinv_le_contravar; lra. }
   assert (Ic0: 0</((zz+bb)/(l*om))) by now apply Rinv_0_lt_compat. pose proof (Hor_petit _ g' om (r t) (5*zz) Kr c0 o0 (conj (Rlt_le _ _ r0) RK) ltac:(lra)) as H. set (ic := /((zz+bb)/(l*om))) in *. set (iz := /zz) in *. assert (iz0: 0<iz) by (apply Rinv_0_lt_compat; lra). assert (izz: zz*iz = 1) by (unfold iz; field; lra).
   apply Rle_trans with (1 := H). assert (S1: ic*ic<=(2*L*om*iz)*(2*L*om*iz)) by (apply Rmult_le_compat; lra). assert (K5: 0<=om*(Kr*(5*zz))) by (apply Rmult_le_pos; [lra|apply Rmult_le_pos; lra]). apply (Rmult_le_compat_l _ _ _ K5) in S1.
   replace (om*(Kr*(5*zz))*(2*L*om*iz*(2*L*om*iz))) with (om*(Kr*(5*(2*L*om*(2*L*om))))*iz*(zz*iz)) in S1 by ring. rewrite izz,Rmult_1_r in S1. rewrite !Rmult_plus_distr_r. lra. }
 split; intros [Z Bb].
 - rewrite (Rabs_right (z t)) in Hg by lra. apply P; auto.
 - replace ((z t+b t)/(l*om)) with (-((-z t+-b t)/(l*om))) by (field; split; lra). rewrite Hor_op. replace (3/4*PI-Hor ((-z t+-b t)/(l*om)) (-g) om (r t)-3/4*PI) with (-Hor ((-z t+-b t)/(l*om)) (-g) om (r t)) by ring. rewrite Rabs_Ropp. apply P; auto. now rewrite Rabs_Ropp. rewrite !Rabs_Ropp. rewrite (Rabs_left (z t)) in Hg by lra. exact Hg. Qed.
(* z devient aussi grand que l'on veut pres des bouts *)
Lemma D1n t : t0<=t<=t1 -> Dy (y t) = 0 -> D1y (y t)<>0.
Proof. intros Ht Z N. apply (Zi ((t0+t1)/2) ltac:(lra)). exact (simple y h t0 t1 t ((t0+t1)/2) ltac:(lra) M Ht ltac:(lra) Z N). Qed.
Lemma grand t : t0<=t<=t1 -> Dy (y t) = 0 -> forall K, 0<K -> exists d, 0<d /\ forall s, t0<=s<=t1 -> Rabs (s-t)<d -> s<>t -> (t<s -> K<=z s) /\ (s<t -> z s<= -K).
Proof. intros Ht Z K K0. pose proof (rT0 y h t0 t1 M t Ht) as r0. destruct (quotient (fun t => Dy (y t)) (fun t => D1y (y t)) t) as [d [d0 Hd]]; auto. apply dDy. exact (M_D y h t0 t1 t M Ht). eapply cont_der. apply dD1y. exact (M_D y h t0 t1 t M Ht). now apply D1n.
 destruct (majf b t0 t1 ltac:(lra)) as [Kb [Kb0 HB]]. intros u Hu. eapply cont_der. exact (Db y h t0 t1 M u Hu). destruct (cont_eps r t (r t/2)) as [d' [d1 Hd']]. eapply cont_der. exact (Dr y h t0 t1 M t Ht). lra.
 set (m := K+4*Kb). assert (m0: 0<m) by (unfold m; lra). set (e := r t/(6*m)). assert (e0: 0<e) by (apply Rdiv_lt_0_compat; lra). exists (Rmin d (Rmin d' e)). split. repeat apply Rmin_glb_lt; auto. intros s Hs Hst Ns.
 pose proof (Rmin_l d (Rmin d' e)) as q1. pose proof (Rmin_r d (Rmin d' e)) as q2. pose proof (Rmin_l d' e) as q3. pose proof (Rmin_r d' e) as q4. destruct (Hd s ltac:(lra) Ns) as [A1 A2]. specialize (Hd' s ltac:(lra)). apply Rabs_def2 in Hd'. pose proof (HB s Hs) as Bs. apply Rabs_le_between in Bs. assert (rs: r t/2<=r s) by lra.
 assert (F: forall x, 0<x -> x<e -> m<=r t/2*/(3*x)). { intros x X0 X1. apply (Rmult_le_reg_r (6*x)). lra. replace (r t/2*/(3*x)*(6*x)) with (r t) by (field; lra). unfold e in X1. apply (Rmult_lt_compat_r (6*m)) in X1; [|lra]. replace (r t/(6*m)*(6*m)) with (r t) in X1 by (field; lra). lra. }
 split; intro L; unfold zT; change (ry (y s)) with (r s).
 - rewrite Rabs_right in Hst by lra. specialize (A1 L). pose proof (F (s-t) ltac:(lra) ltac:(lra)) as Q. assert (I0: 0</(3*(s-t))) by (apply Rinv_0_lt_compat; lra). assert (r t/2*/(3*(s-t))<=r s*(D1y (y s)/Dy (y s))) by (apply Rmult_le_compat; lra). unfold m in Q. lra.
 - rewrite Rabs_left in Hst by lra. specialize (A2 L). pose proof (F (t-s) ltac:(lra) ltac:(lra)) as Q. assert (I0: 0</(3*(t-s))) by (apply Rinv_0_lt_compat; lra). assert (r t/2*/(3*(t-s))<=r s*(-(D1y (y s)/Dy (y s)))) by (apply Rmult_le_compat; lra). unfold m in Q. lra. Qed.
Lemma bout0 e : 0<e -> exists d, 0<d /\ forall s, t0<s<t1 -> s-t0<d -> Rabs (Ps s)<=e.
Proof. intro E. destruct majore as [C [C0 HC]]. destruct (majf b t0 t1 ltac:(lra)) as [Kb [Kb0 HB]]. intros u Hu. eapply cont_der. exact (Db y h t0 t1 M u Hu). set (K := 1+2*Kb+C/e). assert (0<C/e) by now apply Rdiv_lt_0_compat. destruct (grand t0 ltac:(lra) Z0 K ltac:(unfold K; lra)) as [d [d0 Hd]].
 exists d. split; auto. intros s Hs Hst. destruct (Hd s ltac:(lra) ltac:(rewrite Rabs_right; lra) ltac:(lra)) as [A _]. specialize (A ltac:(lra)). destruct (HC s ltac:(lra)) as [P _]. pose proof (HB s ltac:(lra)). eapply Rle_trans. apply P. unfold K in A. split; lra. apply (Rmult_le_reg_r (z s)). unfold K in A. lra. replace (C*/z s*z s) with C by (field; unfold K in A; lra). assert (e*(C/e)<=e*z s) by (apply Rmult_le_compat_l; unfold K in A; lra). replace (e*(C/e)) with C in H1 by (field; lra). lra. Qed.
Lemma bout1 e : 0<e -> exists d, 0<d /\ forall s, t0<s<t1 -> t1-s<d -> Rabs (Ps s-3/4*PI)<=e.
Proof. intro E. destruct majore as [C [C0 HC]]. destruct (majf b t0 t1 ltac:(lra)) as [Kb [Kb0 HB]]. intros u Hu. eapply cont_der. exact (Db y h t0 t1 M u Hu). set (K := 1+2*Kb+C/e). assert (0<C/e) by now apply Rdiv_lt_0_compat. destruct (grand t1 ltac:(lra) Z1 K ltac:(unfold K; lra)) as [d [d0 Hd]].
 exists d. split; auto. intros s Hs Hst. destruct (Hd s ltac:(lra) ltac:(rewrite Rabs_left; lra) ltac:(lra)) as [_ A]. specialize (A ltac:(lra)). destruct (HC s ltac:(lra)) as [_ P]. pose proof (HB s ltac:(lra)). eapply Rle_trans. apply P. unfold K in A. split; lra. set (x := -z s) in *. assert (x0: 1+2*Kb+C/e<=x) by (unfold x,K in *; lra). apply (Rmult_le_reg_r x). lra. replace (C*/x*x) with C by (field; lra). assert (e*(C/e)<=e*x) by (apply Rmult_le_compat_l; lra). replace (e*(C/e)) with C in H1 by (field; lra). lra. Qed.
Lemma dessous t : t0<t<t1 -> c3*(t-t0)<=Ps t.
Proof. intro Ht. pose proof c3p as cp. apply Rnot_lt_le. intro N. set (e := (c3*(t-t0)-Ps t)/3). assert (e0: 0<e) by (unfold e; lra). destruct (bout0 e e0) as [d [d0 Hd]]. set (x := Rmin (d/2) (Rmin ((t-t0)/2) (e/c3))). assert (ec: 0<e/c3) by now apply Rdiv_lt_0_compat. assert (x0: 0<x) by (unfold x; repeat apply Rmin_glb_lt; lra).
 assert (x1: x<=d/2) by apply Rmin_l. assert (x2: x<=(t-t0)/2) by (eapply Rle_trans; [apply Rmin_r|apply Rmin_l]). assert (x3: x<=e/c3) by (eapply Rle_trans; [apply Rmin_r|apply Rmin_r]). specialize (Hd (t0+x) ltac:(lra) ltac:(lra)). apply Rabs_le_between in Hd. pose proof (avance (t0+x) t ltac:(lra) ltac:(lra) ltac:(lra)) as Q. assert (c3*x<=e) by (apply (Rmult_le_compat_l c3) in x3; [|lra]; replace (c3*(e/c3)) with e in x3 by (field; lra); exact x3). unfold e in *. lra. Qed.
Lemma dessus t : t0<t<t1 -> Ps t<=3/4*PI-c3*(t1-t).
Proof. intro Ht. pose proof c3p as cp. apply Rnot_lt_le. intro N. set (e := (Ps t-(3/4*PI-c3*(t1-t)))/3). assert (e0: 0<e) by (unfold e; lra). destruct (bout1 e e0) as [d [d0 Hd]]. set (x := Rmin (d/2) (Rmin ((t1-t)/2) (e/c3))). assert (ec: 0<e/c3) by now apply Rdiv_lt_0_compat. assert (x0: 0<x) by (unfold x; repeat apply Rmin_glb_lt; lra).
 assert (x1: x<=d/2) by apply Rmin_l. assert (x2: x<=(t1-t)/2) by (eapply Rle_trans; [apply Rmin_r|apply Rmin_l]). assert (x3: x<=e/c3) by (eapply Rle_trans; [apply Rmin_r|apply Rmin_r]). specialize (Hd (t1-x) ltac:(lra) ltac:(lra)). apply Rabs_le_between in Hd. pose proof (avance t (t1-x) ltac:(lra) ltac:(lra) ltac:(lra)) as Q. assert (c3*x<=e) by (apply (Rmult_le_compat_l c3) in x3; [|lra]; replace (c3*(e/c3)) with e in x3 by (field; lra); exact x3). unfold e in *. lra. Qed.
Theorem attente : c3*(t1-t0)<3/4*PI.
Proof. pose proof c3p as cp. apply Rnot_le_lt. intro N. (* egalite partout *) assert (Eg: forall t, t0<t<t1 -> Ps t = c3*(t-t0)) by (intros t Ht; pose proof (dessous t Ht); pose proof (dessus t Ht); lra).
 (* un instant ou z est tres grand *)
 destruct (majf B t0 t1 ltac:(lra) CB) as [KB [KB0 HB]]. destruct (cont_eps r t0 (r t0/2)) as [d' [d1 Hd']]. eapply cont_der. exact (Dr y h t0 t1 M t0 ltac:(lra)). pose proof (rT0 y h t0 t1 M t0 ltac:(lra)). lra. pose proof (rT0 y h t0 t1 M t0 ltac:(lra)) as r0.
 set (L := 1+2*KB). assert (L1: 1<=L) by (unfold L; lra). assert (L3: 1<=L^3) by (apply pow_R1_Rle; lra). set (K := 1+(256*L^3+1)*2/r t0). assert (K0: 0<(256*L^3+1)*2/r t0) by (apply Rdiv_lt_0_compat; lra). destruct (grand t0 ltac:(lra) Z0 K ltac:(unfold K; lra)) as [d [d0 Hd]].
 set (x := Rmin ((t1-t0)/2) (Rmin (d/2) (d'/2))). assert (x0: 0<x) by (unfold x; repeat apply Rmin_glb_lt; lra). assert (x1: x<=(t1-t0)/2) by apply Rmin_l. assert (x2: x<=d/2) by (eapply Rle_trans; [apply Rmin_r|apply Rmin_l]). assert (x3: x<=d'/2) by (eapply Rle_trans; [apply Rmin_r|apply Rmin_r]).
 set (t := t0+x). assert (Ht: t0<t<t1) by (unfold t; lra). destruct (Hd t ltac:(lra) ltac:(unfold t; rewrite Rabs_right; lra) ltac:(lra)) as [A _]. specialize (A ltac:(lra)). specialize (Hd' t ltac:(unfold t; rewrite Rabs_right; lra)). apply Rabs_def2 in Hd'. assert (rt: r t0/2<r t) by lra.
 assert (Big: 256*L^3<r t*(z t*z t)). { assert (zK: (256*L^3+1)*2/r t0<=z t) by (unfold K in A; lra). assert (z1: 1<=z t) by (unfold K in A; lra). assert (Q: 256*L^3+1<=r t0/2*z t). { apply (Rmult_le_compat_l (r t0/2)) in zK; [|lra]. replace (r t0/2*((256*L^3+1)*2/r t0)) with (256*L^3+1) in zK by (field; lra). exact zK. } assert (r t0/2*z t<=r t*(z t*z t)) by (rewrite <- Rmult_assoc; assert (r t0/2*z t<=r t*z t) by (apply Rmult_le_compat_r; lra); assert (0<=r t*z t) by (apply Rmult_le_pos; lra); nra). lra. }
 pose proof (HB t ltac:(lra)) as Bt. rewrite Rabs_right in Bt by (pose proof (Bp t ltac:(lra)); lra).
 assert (Str: exists k, c3<k /\ (forall e, B t-3/2<=0 -> is_derive (PL y h om) t e -> k<=e) /\ (forall e, 0<=B t-3/2 -> is_derive (PD y h om) t e -> k<=e)).
 { assert (SL: B t<=3/2 -> exists k, c3<k /\ is_derive (PL y h om) t k). { intro Q. destruct (dPL y h t0 t1 om o0 o2 M t ltac:(lra) (Zi t Ht) Q) as [e [D [_ E]]]. specialize (E ltac:(lra)). exists (om*om*om*(1+e)). split; auto. fold c3. pose proof (Rmult_lt_0_compat _ _ cp E). lra. }
   assert (SD: 3/2<=B t -> exists k, c3<k /\ is_derive (PD y h om) t k). { intro Q. destruct (dPD y h t0 t1 om o0 o2 M t ltac:(lra) (Zi t Ht) Q) as [e [D [_ E]]]. assert (P3: (2*B t-2)^3<=L^3) by (apply pow_incr; unfold L; lra). specialize (E ltac:(lra)). exists (om*om*om*(1+e)). split; auto. fold c3. pose proof (Rmult_lt_0_compat _ _ cp E). lra. }
   destruct (Rtotal_order (B t) (3/2)) as [Q|[Q|Q]].
   - destruct (SL ltac:(lra)) as [k [k1 k2]]. exists k. split; auto. split; intros e N' D. rewrite (uniq _ _ _ _ D k2). lra. lra.
   - destruct (SL ltac:(lra)) as [k [k1 k2]]. destruct (SD ltac:(lra)) as [k' [k1' k2']]. exists (Rmin k k'). split. now apply Rmin_glb_lt. split; intros e N' D. rewrite (uniq _ _ _ _ D k2). apply Rmin_l. rewrite (uniq _ _ _ _ D k2'). apply Rmin_r.
   - destruct (SD ltac:(lra)) as [k [k1 k2]]. exists k. split; auto. split; intros e N' D. lra. rewrite (uniq _ _ _ _ D k2). lra. }
 destruct Str as [k [k1 [KL KD]]]. set (u := (t+t1)/2). assert (Hu: t<u<t1) by (unfold u; lra).
 destruct (pres (PL y h om) (PD y h om) (fun t => B t-3/2) t u c3 ltac:(intros; apply Cphi; lra) ltac:(intros; apply HL; auto; lra) ltac:(intros; apply HD; auto; lra) ltac:(intros v Hv E; apply egaux; lra) t k ltac:(lra) KL KD ((k-c3)/2) ltac:(lra)) as [g [g0 [Kq [Kq0 G]]]].
 set (s := Rmin u (t+g/2)). assert (s1: t<s) by (unfold s; apply Rmin_glb_lt; lra). assert (s2: s<=u) by apply Rmin_l. assert (s3: s<=t+g/2) by apply Rmin_r. destruct (G s ltac:(lra) ltac:(rewrite Rabs_right; lra)) as [_ G2]. specialize (G2 ltac:(lra)). fold Ps in G2. rewrite (Eg s ltac:(lra)),(Eg t Ht) in G2.
 assert (0<(k-c3)/2*(s-t)) by (apply Rmult_lt_0_compat; lra). lra. Qed.
End A.
Print Assumptions attente.
