(* F, definie le long d'une solution, a pour derivee dFP ; d'ou l'inegalite differentielle. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot.
Require Import Mecanique Forme Etat Limite Trajet.
Open Scope R_scope.
Section Comp.
Variables u1 u2 u3 a1 a2 k k3 w:R.
Lemma d_Pval (rij rik al bt s t:R->R) x drij drik dal dbe ds dt : s x<>0 -> t x<>0 -> is_derive rij x drij -> is_derive rik x drik -> is_derive al x dal -> is_derive bt x dbe -> is_derive s x ds -> is_derive t x dt ->
 is_derive (fun x => Pval (rij x) (rik x) (al x) (bt x) (s x) (t x)) x (dPval (rij x) (rik x) (al x) (bt x) (s x) (t x) drij drik dal dbe ds dt).
Proof. intros S T H1 H2 H3 H4 H5 H6. unfold Pval,dPval. auto_derive. { repeat split; try (eexists; eassumption); try (repeat apply Rmult_integral_contrapositive_currified; auto; lra). }
 rewrite (UD _ _ _ H1),(UD _ _ _ H2),(UD _ _ _ H3),(UD _ _ _ H4),(UD _ _ _ H5),(UD _ _ _ H6). field. auto. Qed.
Lemma d_w (a b c d s:R->R) x a' b' c' d' s' : s x<>0 -> is_derive a x a' -> is_derive b x b' -> is_derive c x c' -> is_derive d x d' -> is_derive s x s' ->
 is_derive (fun x => (a x*b x+c x*d x)/(2*s x)) x (((a'*b x+a x*b'+c'*d x+c x*d')*s x-(a x*b x+c x*d x)*s')/(2*s x^2)).
Proof. intros S H1 H2 H3 H4 H5. auto_derive. { repeat split; try (eexists; eassumption). lra. }
 rewrite (UD _ _ _ H1),(UD _ _ _ H2),(UD _ _ _ H3),(UD _ _ _ H4),(UD _ _ _ H5). field. auto. Qed.
Variables r12 r13 r23 a12 a13 b12 b23 c13 c23:R->R. Variable x:R.
Variables n11 n22 n33 n12 n13 n23:R.
Hypotheses (h1:0<r12 x)(h2:0<r13 x)(h3:0<r23 x)(h4:0<T1 (r12 x) (r13 x) (r23 x))(h5:0<T2 (r12 x) (r13 x) (r23 x)) (W:0<w).
Notation D12 := (dr12 u1 u2 (r12 x) (a12 x) (b12 x)). Notation D13 := (dr13 u1 u3 (r13 x) (a13 x) (c13 x)). Notation D23 := (dr23 u2 u3 (r23 x) (b23 x) (c23 x)).
Hypotheses (d1:is_derive r12 x D12)(d2:is_derive r13 x D13)(d3:is_derive r23 x D23)
 (d4:is_derive a12 x (da12 u1 u2 u3 (r12 x) (r13 x) (r23 x) n11 n12))(d5:is_derive a13 x (da13 u1 u2 u3 (r12 x) (r13 x) (r23 x) n11 n13))
 (d6:is_derive b12 x (db12 u1 u2 u3 (r12 x) (r13 x) (r23 x) n22 n12))(d7:is_derive b23 x (db23 u1 u2 u3 (r12 x) (r13 x) (r23 x) n22 n23))
 (d8:is_derive c13 x (dc13 u1 u2 u3 (r12 x) (r13 x) (r23 x) n33 n13))(d9:is_derive c23 x (dc23 u1 u2 u3 (r12 x) (r13 x) (r23 x) n33 n23)).
Notation DS := (dsp u1 u2 u3 (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x)).
Lemma d_sp : is_derive (fun x => sp (r12 x) (r13 x) (r23 x)) x DS.
Proof. unfold sp,dsp. auto_derive. { repeat split; eexists; eassumption. } rewrite (UD _ _ _ d1),(UD _ _ _ d2),(UD _ _ _ d3). field. Qed.
Lemma d_dif f df : is_derive f x df -> is_derive (fun x => sp (r12 x) (r13 x) (r23 x)-f x) x (DS-df).
Proof. intro H. apply (is_derive_minus (V:=R_NormedModule)); auto. apply d_sp. Qed.
Lemma d_FP : is_derive (fun x => FP a1 a2 k k3 w (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x)) x
  (dFP u1 u2 u3 a1 a2 k k3 w (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x) n11 n22 n33 n12 n13 n23).
Proof. assert (hs: sp (r12 x) (r13 x) (r23 x) <> 0) by (unfold sp; lra).
 set (q1 := fun x => Q1 (r12 x) (r13 x) (r23 x) (a12 x) (a13 x)). set (q2 := fun x => Q2 (r12 x) (r13 x) (r23 x) (b12 x) (b23 x)).
 set (v3 := fun x => w3 (r12 x) (r13 x) (r23 x) (c13 x) (c23 x)). set (z3 := fun x => T3 (r12 x) (r13 x) (r23 x)).
 assert (E1: is_derive q1 x (dQ1 u1 u2 u3 (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x) n11 n12 n13)).
 { unfold q1,Q1,dQ1. apply (d_Pval r12 r13 a12 a13 (fun x => sp (r12 x) (r13 x) (r23 x)) (fun x => T1 (r12 x) (r13 x) (r23 x))); auto; try lra. apply d_sp. unfold T1. now apply d_dif. }
 assert (E2: is_derive q2 x (dQ2 u1 u2 u3 (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x) n22 n12 n23)).
 { unfold q2,Q2,dQ2. apply (d_Pval r12 r23 b12 b23 (fun x => sp (r12 x) (r13 x) (r23 x)) (fun x => T2 (r12 x) (r13 x) (r23 x))); auto; try lra. apply d_sp. unfold T2. now apply d_dif. }
 assert (E3: is_derive z3 x (DS-D12)) by (unfold z3,T3; now apply d_dif).
 assert (E4: is_derive v3 x (dw3 u1 u2 u3 (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x) n33 n13 n23)).
 { unfold v3,w3,dw3. apply (d_w r23 c13 r13 c23 (fun x => sp (r12 x) (r13 x) (r23 x))); auto. apply d_sp. }
 unfold FP. change (is_derive (fun x => (a1*q1 x+a2*q2 x)/w+(k*z3 x*(q1 x+q2 x)-k3*v3 x)/(r12 x*w)) x (dFP u1 u2 u3 a1 a2 k k3 w (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x) n11 n22 n33 n12 n13 n23)).
 auto_derive. { repeat split; try (eexists; eassumption). apply Rmult_integral_contrapositive_currified; lra. }
 rewrite (UD _ _ _ E1),(UD _ _ _ E2),(UD _ _ _ E3),(UD _ _ _ E4),(UD _ _ _ d1).
 unfold dFP. change (T3 (r12 x) (r13 x) (r23 x)) with (z3 x). change (Q1 (r12 x) (r13 x) (r23 x) (a12 x) (a13 x)) with (q1 x). change (Q2 (r12 x) (r13 x) (r23 x) (b12 x) (b23 x)) with (q2 x). change (w3 (r12 x) (r13 x) (r23 x) (c13 x) (c23 x)) with (v3 x).
 field. lra. Qed.
End Comp.
Lemma f1i m m' r : 0<m -> 0<m' -> 0<r -> -1/(/m*/m'*r) = -(m*m'*/r). Proof. intros; field; repeat split; lra. Qed.
Lemma f2i m m' r n : 0<m -> 0<m' -> 0<r -> n/(/m*/m'*r^3) = n*m*m'*(/r)^3. Proof. intros; field; repeat split; lra. Qed.
Lemma f4i m m' r d : 0<m -> 0<m' -> 0<r -> r^2=d -> -1/(/m*/m'*r) = -(m*m'*(d*(/r)^3)). Proof. intros ? ? ? <-; field; repeat split; lra. Qed.
Lemma f5i m m' r d : 0<m -> 0<m' -> 0<r -> r^2=d -> 1/(/m*/m'*r) = m*m'*(d*(/r)^3). Proof. intros ? ? ? <-; field; repeat split; lra. Qed.
Lemma f3i r d : 0<r -> r^2 = d -> /r = d*(/r)^3. Proof. intros H <-; field; lra. Qed.
Section Sol.
Variables m1 m2 m3 t0:R. Variable q:mouvement. Hypotheses (M1:0<m1)(M2:0<m2)(M3:0<m3).
Hypothesis N : forall t, t0<t -> newton m1 m2 m3 q t.
Hypotheses (Px : forall t, t0<t -> impx m1 m2 m3 q t = 0) (Py : forall t, t0<t -> impy m1 m2 m3 q t = 0).
Definition es t := E (x1 q t-x2 q t) (y1 q t-y2 q t) (x1 q t-x3 q t) (y1 q t-y3 q t) (m1*vx1 q t) (m1*vy1 q t) (m2*vx2 q t) (m2*vy2 q t).
Lemma e23 t : R23 (es t) = D23 q t. Proof. unfold R23,D23,dist,gx,gy; simpl. f_equal. ring. Qed.
Lemma e_rx t : t0<t -> rx (es t) = m3*vx3 q t. Proof. intro H. pose proof (Px t H) as K. unfold impx in K. unfold rx; simpl. lra. Qed.
Lemma e_ry t : t0<t -> ry (es t) = m3*vy3 q t. Proof. intro H. pose proof (Py t H) as K. unfold impy in K. unfold ry; simpl. lra. Qed.
Definition vF := fun t => FP (A1 (/m1) (/m2) (/m3)) (A2 (/m1) (/m2) (/m3)) (Ka (/m1) (/m2) (/m3)) (K3 (/m1) (/m2) (/m3)) (Ww (/m1) (/m2) (/m3)) (R12 (es t)) (R13 (es t)) (R23 (es t)) (va12 (es t)) (va13 (es t)) (vb12 (es t)) (vb23 (es t)) (vc13 (es t)) (vc23 (es t)).
Definition sp_ t := (D12 q t+D13 q t+D23 q t)/2.
Ltac ex H := auto_derive; [repeat split; exun H| der H].
Ltac fin v d := match goal with H: newton _ _ _ _ ?t, k12:_=_, k22:_=_, k32:_=_, J12:-1/(/m1*/m2*_)=_, J13:-1/(/m1*/m3*_)=_, J23:-1/(/m2*/m3*_)=_, I12:1/(/m1*/m2*_)=_, I13:1/(/m1*/m3*_)=_, I23:1/(/m2*/m3*_)=_, X:rx _=_, Y:ry _=_, W1:vx3 _ _=_, W2:vy3 _ _=_ |- _ =>
   unfold d; rewrite e23; change (R12 (es t)) with (D12 q t); change (R13 (es t)) with (D13 q t); rewrite ?k12,?k22,?k32; rewrite ?J12,?J13,?J23,?I12,?I13,?I23; rewrite ?f2i by assumption;
   unfold v11,v22,v33,v12,v13,v23; rewrite ?X,?Y; clear X Y; unfold v,rx,ry,gx,gy; cbn [es ax ay bx by_ px py qx qy];
   ex H; rewrite ?acc_i; rewrite ?W1,?W2; generalize (/D12 q t) (/D13 q t) (/D23 q t); intros; clear -M1 M2 M3; field; repeat split; lra end.
Lemma dvF t : t0<t -> 0<T1 (R12 (es t)) (R13 (es t)) (R23 (es t)) -> 0<T2 (R12 (es t)) (R13 (es t)) (R23 (es t)) ->
 is_derive vF t (dFP (/m1) (/m2) (/m3) (A1 (/m1) (/m2) (/m3)) (A2 (/m1) (/m2) (/m3)) (Ka (/m1) (/m2) (/m3)) (K3 (/m1) (/m2) (/m3)) (Ww (/m1) (/m2) (/m3)) (R12 (es t)) (R13 (es t)) (R23 (es t)) (va12 (es t)) (va13 (es t)) (vb12 (es t)) (vb23 (es t)) (vc13 (es t)) (vc23 (es t)) (v11 (es t)) (v22 (es t)) (v33 (es t)) (v12 (es t)) (v13 (es t)) (v23 (es t))).
Proof. intros Ht H1 H2. pose proof (N t Ht) as H. pose proof (nc12 _ _ _ _ _ H) as c12. pose proof (nc13 _ _ _ _ _ H) as c13. pose proof (nc23 _ _ _ _ _ H) as c23.
 assert (I1: 0</m1) by (now apply Rinv_0_lt_compat). assert (I2: 0</m2) by (now apply Rinv_0_lt_compat). assert (I3: 0</m3) by (now apply Rinv_0_lt_compat).
 pose proof (e_rx t Ht) as X. pose proof (e_ry t Ht) as Y. pose proof (Px t Ht) as X0. pose proof (Py t Ht) as Y0. unfold impx in X0. unfold impy in Y0.
 assert (W1: vx3 q t = -(m1*vx1 q t+m2*vx2 q t)/m3) by (field_simplify_eq; lra). assert (W2: vy3 q t = -(m1*vy1 q t+m2*vy2 q t)/m3) by (field_simplify_eq; lra).
 assert (s12: D12 q t^2 = (x1 q t-x2 q t)^2+(y1 q t-y2 q t)^2) by (unfold D12,dist; apply pow2_sqrt; apply Rlt_le,arg,c12).
 assert (s13: D13 q t^2 = (x1 q t-x3 q t)^2+(y1 q t-y3 q t)^2) by (unfold D13,dist; apply pow2_sqrt; apply Rlt_le,arg,c13).
 assert (s23: D23 q t^2 = (x2 q t-x3 q t)^2+(y2 q t-y3 q t)^2) by (unfold D23,dist; apply pow2_sqrt; apply Rlt_le,arg,c23).
 assert (dr: forall (r:R->R) (r':R) (f:R->R), (forall t, f t = r t) -> is_derive r t r' -> is_derive f t r') by (intros r r' f Hf Hr; apply (is_derive_ext (V:=R_NormedModule) r); auto).
 assert (k12: k1 (D12 q t) (D13 q t) (D23 q t) = (x1 q t-x2 q t)*(x1 q t-x3 q t)+(y1 q t-y2 q t)*(y1 q t-y3 q t)) by (unfold k1; rewrite s12,s13,s23; field).
 assert (k22: k2 (D12 q t) (D13 q t) (D23 q t) = -((x1 q t-x2 q t)*(x2 q t-x3 q t)+(y1 q t-y2 q t)*(y2 q t-y3 q t))) by (unfold k2; rewrite s12,s13,s23; field).
 assert (k32: kk3 (D12 q t) (D13 q t) (D23 q t) = (x1 q t-x3 q t)*(x2 q t-x3 q t)+(y1 q t-y3 q t)*(y2 q t-y3 q t)) by (unfold kk3; rewrite s12,s13,s23; field).
 pose proof (f4i _ _ _ _ M1 M2 c12 s12) as J12. pose proof (f4i _ _ _ _ M1 M3 c13 s13) as J13. pose proof (f4i _ _ _ _ M2 M3 c23 s23) as J23. pose proof (f5i _ _ _ _ M1 M2 c12 s12) as I12. pose proof (f5i _ _ _ _ M1 M3 c13 s13) as I13. pose proof (f5i _ _ _ _ M2 M3 c23 s23) as I23.
 assert (G0: forall t, t0<t -> True) by auto.
 apply (d_FP (/m1) (/m2) (/m3) _ _ _ _ _ (fun t => R12 (es t)) (fun t => R13 (es t)) (fun t => R23 (es t)) (fun t => va12 (es t)) (fun t => va13 (es t)) (fun t => vb12 (es t)) (fun t => vb23 (es t)) (fun t => vc13 (es t)) (fun t => vc23 (es t))); auto.
 - rewrite e23; auto.
 - unfold Ww,Hh. repeat apply Rmult_lt_0_compat; lra.
 - replace (dr12 _ _ _ _ _) with (((x1 q t-x2 q t)*(vx1 q t-vx2 q t)+(y1 q t-y2 q t)*(vy1 q t-vy2 q t))/D12 q t). apply (dd12 m1 m2 m3 t0 q N t Ht).
   unfold dr12,va12,vb12; simpl. change (R12 (es t)) with (D12 q t). field. repeat split; lra.
 - replace (dr13 _ _ _ _ _) with (((x1 q t-x3 q t)*(vx1 q t-vx3 q t)+(y1 q t-y3 q t)*(vy1 q t-vy3 q t))/D13 q t). apply (dd13 m1 m2 m3 t0 q N t Ht).
   unfold dr13,va13,vc13. rewrite X,Y; simpl. change (R13 (es t)) with (D13 q t). field. repeat split; lra.
 - apply (dr (D23 q)). apply e23. replace (dr23 _ _ _ _ _) with (((x2 q t-x3 q t)*(vx2 q t-vx3 q t)+(y2 q t-y3 q t)*(vy2 q t-vy3 q t))/D23 q t). apply (dd23 m1 m2 m3 t0 q N t Ht).
   unfold dr23,vb23,vc23. rewrite X,Y,e23; unfold gx,gy; simpl. field. repeat split; lra.
 - fin va12 da12.
 - fin va13 da13.
 - fin vb12 db12.
 - fin vb23 db23.
 - fin vc13 dc13.
 - fin vc23 dc23.
Qed.
End Sol.
