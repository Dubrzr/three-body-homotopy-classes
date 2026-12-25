(* Passage aux alignements de type 1 ou 2, par continuite. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot.
Require Import Mecanique Forme2 Etats2 Limite2.
Open Scope R_scope.
Lemma cont_pos (g:R->R) x : continuous g x -> 0 < g x -> exists d, 0<d /\ forall y, Rabs (y-x)<d -> 0 < g y.
Proof. intros C P. assert (L: locally x (fun h => 0 < g h)). { apply (C (fun y => 0<y)). exists (mkposreal _ P). intros y Hy. unfold ball in Hy; simpl in Hy; unfold AbsRing_ball,abs,minus,plus,opp in Hy; simpl in Hy. apply Rabs_def2 in Hy. lra. }
 destruct L as [d Hd]. exists d. split. apply cond_pos. intros y Hy. apply Hd. unfold ball; simpl; unfold AbsRing_ball,abs,minus,plus,opp; simpl. exact Hy. Qed.
Lemma lim_neg (g:R->R) d : 0<d -> continuous g 0 -> (forall h, 0<h<d -> g h <= 0) -> g 0 <= 0.
Proof. intros Pd C H. destruct (Rle_or_lt (g 0) 0) as [|P]; auto. exfalso. destruct (cont_pos g 0 C P) as [d' [Pd' K]].
 set (h := Rmin d d'/2). assert (0<Rmin d d') by (now apply Rmin_glb_lt). pose proof (Rmin_l d d'). pose proof (Rmin_r d d'). assert (g h<=0) by (apply H; unfold h; lra). assert (0<g h). { apply K. rewrite Rabs_pos_eq; unfold h; lra. } lra. Qed.
Section C.
Variables r12 r13 r23 a12 a13 b12 b23 c13 c23 n11 n22 n33 n12 n13 n23 : R->R. Variable x:R.
Hypotheses (h1:0<r12 x)(h2:0<r13 x)(h3:0<r23 x)(h4:0<T3 (r12 x) (r13 x) (r23 x)).
Hypotheses (d1:ex_derive r12 x)(d2:ex_derive r13 x)(d3:ex_derive r23 x)(d4:ex_derive a12 x)(d5:ex_derive a13 x)(d6:ex_derive b12 x)(d7:ex_derive b23 x)(d8:ex_derive c13 x)(d9:ex_derive c23 x)
 (d10:ex_derive n11 x)(d11:ex_derive n22 x)(d12:ex_derive n33 x)(d13:ex_derive n12 x)(d14:ex_derive n13 x)(d15:ex_derive n23 x).
Ltac ed := lazymatch goal with
 | |- ex_derive (fun x => @?f x + @?g x) _ => apply (ex_derive_plus (V:=R_NormedModule) f g); ed
 | |- ex_derive (fun x => @?f x - @?g x) _ => apply (ex_derive_minus (V:=R_NormedModule) f g); ed
 | |- ex_derive (fun x => - @?f x) _ => apply (ex_derive_opp (V:=R_NormedModule) f); ed
 | |- ex_derive (fun x => @?f x * @?g x) _ => apply (ex_derive_mult f g); ed
 | |- ex_derive (fun x => @?f x / @?g x) _ => apply (ex_derive_div f g); [ed|ed|]
 | |- ex_derive (fun x => (@?f x) ^ ?n) _ => apply (ex_derive_pow f n); ed
 | |- ex_derive (fun x => ?f x) _ => assumption
 | |- ex_derive (fun _ => ?c) _ => apply ex_derive_const
 | |- _ => assumption end.
Ltac nz := unfold T3,sp in *; try lra; repeat (apply Rmult_integral_contrapositive_currified || apply pow_nonzero); lra.
Ltac dp f := eassert (ex_derive f x) by (unfold wA,wB,Q3,Pval,T1,T2,T3,dsp,dr12,dr13,dr23,sp; ed; nz).
Lemma sp_ex : ex_derive (fun x => sp (r12 x) (r13 x) (r23 x)) x. Proof. unfold sp. ed. nz. Qed.
Lemma T1_ex : ex_derive (fun x => T1 (r12 x) (r13 x) (r23 x)) x. Proof. unfold T1,sp. ed. nz. Qed.
Lemma T2_ex : ex_derive (fun x => T2 (r12 x) (r13 x) (r23 x)) x. Proof. unfold T2,sp. ed. nz. Qed.
Lemma T3_ex : ex_derive (fun x => T3 (r12 x) (r13 x) (r23 x)) x. Proof. unfold T3,sp. ed. nz. Qed.
Lemma wA_ex : ex_derive (fun x => wA (r12 x) (r13 x) (r23 x) (a12 x) (a13 x)) x. Proof. unfold wA,sp. ed; nz. Qed.
Lemma wB_ex : ex_derive (fun x => wB (r12 x) (r13 x) (r23 x) (b12 x) (b23 x)) x. Proof. unfold wB,sp. ed; nz. Qed.
Lemma Q3_ex : ex_derive (fun x => Q3 (r12 x) (r13 x) (r23 x) (c13 x) (c23 x)) x. Proof. unfold Q3,Pval,T3,sp. ed; nz. Qed.
Lemma U_ex : ex_derive (fun x => UP 1 1 1 (r12 x) (r13 x) (r23 x)) x. Proof. unfold UP. ed; nz. Qed.
Lemma TT_ex : ex_derive (fun x => TP 1 1 1 (n11 x) (n22 x) (n33 x)) x. Proof. unfold TP. ed; nz. Qed.
Notation DS := (fun x => dsp 1 1 1 (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x)).
Lemma ds_ex : ex_derive DS x. Proof. unfold dsp,dr12,dr13,dr23. ed; nz. Qed.
Lemma dwA_ex : ex_derive (fun x => dwA 1 1 1 (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x) (n11 x) (n12 x) (n13 x)) x. Proof. unfold dwA,da12,da13,k1,dsp,dr12,dr13,dr23,sp. ed; nz. Qed.
Lemma dwB_ex : ex_derive (fun x => dwB 1 1 1 (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x) (n22 x) (n12 x) (n23 x)) x. Proof. unfold dwB,db12,db23,k2,dsp,dr12,dr13,dr23,sp. ed; nz. Qed.
Lemma dQ3_ex : ex_derive (fun x => dQ3 1 1 1 (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x) (n33 x) (n13 x) (n23 x)) x. Proof. unfold dQ3,dPval,dc13,dc23,kk3,dsp,dr12,dr13,dr23,T3,sp. ed; nz. Qed.
Lemma dFw_ex (t1 t2 s w1 w2 q e1 e2 es f1 f2 f3:R->R) : 0<s x -> ex_derive t1 x -> ex_derive t2 x -> ex_derive s x -> ex_derive w1 x -> ex_derive w2 x -> ex_derive q x -> ex_derive e1 x -> ex_derive e2 x -> ex_derive es x -> ex_derive f1 x -> ex_derive f2 x -> ex_derive f3 x ->
  ex_derive (fun x => dFw (t1 x) (t2 x) (s x) (w1 x) (w2 x) (q x) (e1 x) (e2 x) (es x) (f1 x) (f2 x) (f3 x)) x.
Proof. intros. unfold dFw,dNw,Fw. ed; repeat (apply Rmult_integral_contrapositive_currified || apply pow_nonzero); lra. Qed.
Lemma J_ex : ex_derive (fun x => dFV 1 1 1 (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x) (n11 x) (n22 x) (n33 x) (n12 x) (n13 x) (n23 x)
  +(1/64)*(r12 x/(sp (r12 x) (r13 x) (r23 x))^2)*(UP 1 1 1 (r12 x) (r13 x) (r23 x)+Q3 (r12 x) (r13 x) (r23 x) (c13 x) (c23 x)^2)) x.
Proof. assert (S: 0<sp (r12 x) (r13 x) (r23 x)) by (unfold sp; lra).
 pose proof sp_ex as e0. pose proof T1_ex as e1. pose proof T2_ex as e2. pose proof wA_ex as e3. pose proof wB_ex as e4. pose proof Q3_ex as e5. pose proof U_ex as e6. pose proof ds_ex as e7. pose proof dwA_ex as e8. pose proof dwB_ex as e9. pose proof dQ3_ex as e10.
 assert (f13: ex_derive (fun x => dr13 1 1 (r13 x) (a13 x) (c13 x)) x) by (unfold dr13; ed; nz). assert (f23: ex_derive (fun x => dr23 1 1 (r23 x) (b23 x) (c23 x)) x) by (unfold dr23; ed; nz).
 apply (ex_derive_plus (V:=R_NormedModule) (fun x => dFV 1 1 1 (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x) (n11 x) (n22 x) (n33 x) (n12 x) (n13 x) (n23 x)) (fun x => (1/64)*(r12 x/(sp (r12 x) (r13 x) (r23 x))^2)*(UP 1 1 1 (r12 x) (r13 x) (r23 x)+Q3 (r12 x) (r13 x) (r23 x) (c13 x) (c23 x)^2))).
 - unfold dFV. apply (dFw_ex (fun x => T1 (r12 x) (r13 x) (r23 x)) (fun x => T2 (r12 x) (r13 x) (r23 x)) (fun x => sp (r12 x) (r13 x) (r23 x)) (fun x => wA (r12 x) (r13 x) (r23 x) (a12 x) (a13 x)) (fun x => wB (r12 x) (r13 x) (r23 x) (b12 x) (b23 x)) (fun x => Q3 (r12 x) (r13 x) (r23 x) (c13 x) (c23 x))); auto.
   apply (ex_derive_minus (V:=R_NormedModule) DS (fun x => dr23 1 1 (r23 x) (b23 x) (c23 x))); auto. apply (ex_derive_minus (V:=R_NormedModule) DS (fun x => dr13 1 1 (r13 x) (a13 x) (c13 x))); auto.
 - set (S0 := fun x => sp (r12 x) (r13 x) (r23 x)) in *. set (U0 := fun x => UP 1 1 1 (r12 x) (r13 x) (r23 x)) in *. set (Q0 := fun x => Q3 (r12 x) (r13 x) (r23 x) (c13 x) (c23 x)) in *.
   change (ex_derive (fun x => (1/64)*(r12 x/(S0 x)^2)*(U0 x+Q0 x^2)) x). assert (S1: 0<S0 x) by exact S. clear -d1 e0 e5 e6 S1. ed; try (apply pow_nonzero); lra. Qed.
End C.
Section P. Variable e:etat.
Definition lam h := h*(ay e*(py e+qy e)+ax e*(px e+qx e))/(ax e^2+ay e^2).
Definition path h := E (ax e) (ay e) (bx e-h*ay e) (by_ e+h*ax e) (px e-lam h*ay e) (py e+lam h*ax e) (qx e+lam h*ay e) (qy e-lam h*ax e).
Hypotheses (H12:0<R12 e)(H13:0<R13 e)(H23:0<R23 e)(HT3:0<T3 (R12 e) (R13 e) (R23 e)) (L0:Lz e=0).
Lemma arg x y : 0 < sqrt (x^2+y^2) -> 0 < x^2+y^2. Proof. intro H. destruct (Rle_or_lt (x^2+y^2) 0); auto. rewrite sqrt_neg_0 in H; lra. Qed.
Lemma path0 : path 0 = e. Proof. unfold path,lam. destruct e; simpl. f_equal; unfold Rdiv; ring. Qed.
Theorem vJ_all : vT e < vU e -> vJ e <= 0.
Proof. intro HT. destruct (Req_dec (cross e) 0) as [Z|N]; [|apply vJ_noncol; auto; lra].
 pose proof (arg _ _ H12) as p12. pose proof (arg _ _ H13) as p13. pose proof (arg _ _ H23) as p23.
 assert (S: forall h, h<>0 -> cross (path h) <> 0). { intros h Hh. replace (cross (path h)) with (cross e+h*(ax e^2+ay e^2)) by (unfold cross; simpl; ring). rewrite Z, Rplus_0_l. apply Rmult_integral_contrapositive_currified; lra. }
 assert (L: forall h, Lz (path h) = 0). { intro h. replace (Lz (path h)) with (Lz e + (lam h*(ax e^2+ay e^2) - h*(ay e*(py e+qy e)+ax e*(px e+qx e)))) by (unfold Lz,gx,gy; simpl; ring). rewrite L0. unfold lam. field. lra. }
 assert (E0: path 0 = e) by apply path0.
 assert (dr: forall f g x, ex_derive f x -> ex_derive g x -> 0 < f x^2+g x^2 -> ex_derive (fun h => sqrt (f h^2+g h^2)) x) by (intros f g x Hf Hg Hp; auto_derive; repeat split; auto; simpl in *; rewrite ?Rmult_1_r in *; lra).
 assert (dl: ex_derive lam 0) by (unfold lam; auto_derive; auto).
 assert (X1: ex_derive (fun h => R12 (path h)) 0) by (change (ex_derive (fun _:R => R12 e) 0); apply ex_derive_const).
 assert (X2: ex_derive (fun h => R13 (path h)) 0). { unfold R13. apply (dr (fun h => bx (path h)) (fun h => by_ (path h))). simpl; auto_derive; auto. simpl; auto_derive; auto. rewrite E0; exact p13. }
 assert (X3: ex_derive (fun h => R23 (path h)) 0). { unfold R23. apply (dr (fun h => gx (path h)) (fun h => gy (path h))). unfold gx; simpl; auto_derive; auto. unfold gy; simpl; auto_derive; auto. rewrite E0; exact p23. }
 assert (Y: ex_derive (fun h => v11 (path h)) 0 /\ ex_derive (fun h => v22 (path h)) 0 /\ ex_derive (fun h => v33 (path h)) 0) by (unfold v11,v22,v33,rx,ry; simpl; repeat split; auto_derive; repeat split; auto). destruct Y as [Y1 [Y2 Y3]].
 assert (G1: ex_derive (fun h => vU (path h)-vT (path h)) 0).
 { apply (ex_derive_minus (V:=R_NormedModule) (fun h => vU (path h)) (fun h => vT (path h))). unfold vU. apply U_ex; rewrite ?E0; auto. unfold vT. apply TT_ex; auto. }
 assert (G2: ex_derive (fun h => vJ (path h)) 0).
 { unfold vJ,vdF,vU,vQ3. apply J_ex; rewrite ?E0; auto; unfold va12,va13,vb12,vb23,vc13,vc23,v12,v13,v23,rx,ry,gx,gy; simpl; auto_derive; repeat split; auto. }
 destruct (cont_pos (fun h => vU (path h)-vT (path h)) 0) as [d [Pd Hd]]. now apply (ex_derive_continuous (V:=R_NormedModule)). rewrite E0; lra.
 rewrite <- E0. apply (lim_neg (fun h => vJ (path h)) d Pd). now apply (ex_derive_continuous (V:=R_NormedModule)).
 intros h Hh. apply vJ_noncol; auto. apply S; lra. pose proof (Hd h) as K. rewrite Rabs_pos_eq in K by lra. assert (0<vU (path h)-vT (path h)) by (apply K; lra). lra. Qed.
End P.
