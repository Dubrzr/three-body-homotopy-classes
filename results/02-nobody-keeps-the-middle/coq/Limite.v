(* Passage aux positions alignees avec 3 au milieu, par continuite. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot.
Require Import Mecanique Forme Etat.
Open Scope R_scope.
Lemma lim_neg (g:R->R) : continuous g 0 -> (forall h, h <> 0 -> g h <= 0) -> g 0 <= 0.
Proof. intros C H. destruct (Rle_or_lt (g 0) 0) as [|P]; auto. exfalso.
 assert (L: locally 0 (fun h => 0 < g h)). { apply C. exists (mkposreal _ P). intros y Hy. unfold ball in Hy; simpl in Hy; unfold AbsRing_ball,abs,minus,plus,opp in Hy; simpl in Hy. apply Rabs_def2 in Hy. lra. }
 destruct L as [d Hd]. assert (B: ball 0 d (d/2)). { unfold ball; simpl; unfold AbsRing_ball,abs,minus,plus,opp; simpl. pose proof (cond_pos d). rewrite Rabs_pos_eq; lra. }
 apply Hd in B. pose proof (H (d/2)). pose proof (cond_pos d). lra. Qed.
Section C.
Variables u1 u2 u3 a1 a2 k k3 w c2 cd : R. Hypotheses (U1:0<u1) (U2:0<u2) (U3:0<u3) (W:0<w) (CD:0<cd).
Variables r12 r13 r23 a12 a13 b12 b23 c13 c23 n11 n22 n33 n12 n13 n23 : R->R. Variable x:R.
Hypotheses (h1:0<r12 x)(h2:0<r13 x)(h3:0<r23 x)(h4:0<T1 (r12 x) (r13 x) (r23 x))(h5:0<T2 (r12 x) (r13 x) (r23 x)).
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
Ltac nz := unfold T1,T2,sp in *; try lra; repeat (apply Rmult_integral_contrapositive_currified || apply pow_nonzero); lra.
Lemma be_ex : ex_derive (fun x => be u1 u2 u3 a1 a2 k k3 w c2 cd (r12 x) (r13 x) (r23 x)) x.
Proof. unfold be,bP,UP,T3,sp. ed; clear -U1 U2 U3 W CD h1 h2 h3 h4 h5; nz. Qed.
Lemma JP_ex : ex_derive (fun x => JP u1 u2 u3 a1 a2 k k3 w c2 cd (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x) (n11 x) (n22 x) (n33 x) (n12 x) (n13 x) (n23 x)) x.
Proof. unfold JP,TP. pose proof be_ex as B. set (bb0 := fun x => be u1 u2 u3 a1 a2 k k3 w c2 cd (r12 x) (r13 x) (r23 x)) in *.
 change (ex_derive (fun x => UP u1 u2 u3 (r12 x) (r13 x) (r23 x) * (dFP u1 u2 u3 a1 a2 k k3 w (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x) (n11 x) (n22 x) (n33 x) (n12 x) (n13 x) (n23 x) - bP u1 u2 u3 a1 a2 k k3 w (r12 x) (r13 x) (r23 x) + c2 / cd * FP a1 a2 k k3 w (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x) ^ 2 / sp (r12 x) (r13 x) (r23 x)) + bb0 x * ((u1 * n11 x + u2 * n22 x + u3 * n33 x) / 2)) x).
 unfold UP,dFP,bP,FP,Q1,Q2,w3,dQ1,dQ2,dw3,Pval,dPval,da12,da13,db12,db23,dc13,dc23,k1,k2,kk3,dsp,dr12,dr13,dr23,T1,T2,T3,sp. ed; clear -U1 U2 U3 W CD h1 h2 h3 h4 h5; nz. Qed.
End C.
Section P. Variable e:etat.
Let D := ax e^2+ay e^2.
Definition lam h := h*(ay e*(py e+qy e)+ax e*(px e+qx e))/(ax e^2+ay e^2).
Definition path h := E (ax e) (ay e) (bx e-h*ay e) (by_ e+h*ax e) (px e-lam h*ay e) (py e+lam h*ax e) (qx e+lam h*ay e) (qy e-lam h*ax e).
Hypotheses (H12:0<R12 e)(H13:0<R13 e)(H23:0<R23 e)(HT1:0<T1 (R12 e) (R13 e) (R23 e))(HT2:0<T2 (R12 e) (R13 e) (R23 e)) (L0:Lz e=0).
Lemma arg x y : 0 < sqrt (x^2+y^2) -> 0 < x^2+y^2. Proof. intro H. destruct (Rle_or_lt (x^2+y^2) 0); auto. rewrite sqrt_neg_0 in H; lra. Qed.
Lemma path0 : path 0 = e. Proof. unfold path,lam. destruct e; simpl. f_equal; unfold Rdiv; ring. Qed.
Theorem JV_all u1 u2 u3 : 0<u1->0<u2->0<u3->u2<=u1->u3<=u1->
  JV e u1 u2 u3 (A1 u1 u2 u3) (A2 u1 u2 u3) (Ka u1 u2 u3) (K3 u1 u2 u3) (Ww u1 u2 u3) (Cc u1 u2) (Cd u1 u2) <= 0
  /\ be u1 u2 u3 (A1 u1 u2 u3) (A2 u1 u2 u3) (Ka u1 u2 u3) (K3 u1 u2 u3) (Ww u1 u2 u3) (Cc u1 u2) (Cd u1 u2) (R12 e) (R13 e) (R23 e) <= 0.
Proof. intros U1 U2 U3 L2 L3. destruct (Req_dec (cross e) 0) as [Z|N]; [|now apply JV_noncol].
 pose proof (arg _ _ H12) as p12. pose proof (arg _ _ H13) as p13. pose proof (arg _ _ H23) as p23.
 assert (W: 0<Ww u1 u2 u3) by (unfold Ww,Hh; repeat apply Rmult_lt_0_compat; lra). assert (Dd: 0<Cd u1 u2) by (unfold Cd,Hh; repeat apply Rmult_lt_0_compat; lra).
 assert (S: forall h, h<>0 -> cross (path h) <> 0). { intros h Hh. replace (cross (path h)) with (cross e+h*(ax e^2+ay e^2)) by (unfold cross; simpl; ring). rewrite Z, Rplus_0_l. apply Rmult_integral_contrapositive_currified; lra. }
 assert (L: forall h, Lz (path h) = 0). { intro h. replace (Lz (path h)) with (Lz e + (lam h*(ax e^2+ay e^2) - h*(ay e*(py e+qy e)+ax e*(px e+qx e)))) by (unfold Lz,gx,gy; simpl; ring). rewrite L0. unfold lam. field. lra. }
 assert (E0: path 0 = e) by apply path0.
 assert (dr: forall f g x, ex_derive f x -> ex_derive g x -> 0 < f x^2+g x^2 -> ex_derive (fun h => sqrt (f h^2+g h^2)) x) by (intros f g x Hf Hg Hp; auto_derive; repeat split; auto; simpl in *; rewrite ?Rmult_1_r in *; lra).
 assert (dl: ex_derive lam 0) by (unfold lam; auto_derive; auto).
 assert (X1: ex_derive (fun h => R12 (path h)) 0) by (change (ex_derive (fun _:R => R12 e) 0); apply ex_derive_const).
 assert (X2: ex_derive (fun h => R13 (path h)) 0). { unfold R13. apply (dr (fun h => bx (path h)) (fun h => by_ (path h))). simpl; auto_derive; auto. simpl; auto_derive; auto. rewrite E0; exact p13. }
 assert (X3: ex_derive (fun h => R23 (path h)) 0). { unfold R23. apply (dr (fun h => gx (path h)) (fun h => gy (path h))). unfold gx; simpl; auto_derive; auto. unfold gy; simpl; auto_derive; auto. rewrite E0; exact p23. }
 assert (G1: ex_derive (fun h => be u1 u2 u3 (A1 u1 u2 u3) (A2 u1 u2 u3) (Ka u1 u2 u3) (K3 u1 u2 u3) (Ww u1 u2 u3) (Cc u1 u2) (Cd u1 u2) (R12 (path h)) (R13 (path h)) (R23 (path h))) 0)
  by (apply be_ex; rewrite ?E0; auto).
 assert (G2: ex_derive (fun h => JV (path h) u1 u2 u3 (A1 u1 u2 u3) (A2 u1 u2 u3) (Ka u1 u2 u3) (K3 u1 u2 u3) (Ww u1 u2 u3) (Cc u1 u2) (Cd u1 u2)) 0).
 { unfold JV. apply JP_ex; rewrite ?E0; auto; unfold va12,va13,vb12,vb23,vc13,vc23,v11,v22,v33,v12,v13,v23,rx,ry,gx,gy; simpl; auto_derive; repeat split; auto. }
 split.
 - rewrite <- E0. apply (lim_neg (fun h => JV (path h) u1 u2 u3 (A1 u1 u2 u3) (A2 u1 u2 u3) (Ka u1 u2 u3) (K3 u1 u2 u3) (Ww u1 u2 u3) (Cc u1 u2) (Cd u1 u2))).
   now apply (ex_derive_continuous (V:=R_NormedModule)). intros h Hh. apply JV_noncol; auto.
 - rewrite <- E0. apply (lim_neg (fun h => be u1 u2 u3 (A1 u1 u2 u3) (A2 u1 u2 u3) (Ka u1 u2 u3) (K3 u1 u2 u3) (Ww u1 u2 u3) (Cc u1 u2) (Cd u1 u2) (R12 (path h)) (R13 (path h)) (R23 (path h)))).
   now apply (ex_derive_continuous (V:=R_NormedModule)). intros h Hh. apply JV_noncol; auto. Qed.
(* forme utile : si T<=U, alors dF/dt <= -c (u3 U + F^2)/s *)
Theorem inegalite u1 u2 u3 : 0<u1->0<u2->0<u3->u2<=u1->u3<=u1->
  let U := UP u1 u2 u3 (R12 e) (R13 e) (R23 e) in
  TP u1 u2 u3 (v11 e) (v22 e) (v33 e) <= U ->
  dFP u1 u2 u3 (A1 u1 u2 u3) (A2 u1 u2 u3) (Ka u1 u2 u3) (K3 u1 u2 u3) (Ww u1 u2 u3) (R12 e) (R13 e) (R23 e) (va12 e) (va13 e) (vb12 e) (vb23 e) (vc13 e) (vc23 e) (v11 e) (v22 e) (v33 e) (v12 e) (v13 e) (v23 e)
  <= -(u1*u2/(16*(u1+u2)^2))*(u3*U+(FP (A1 u1 u2 u3) (A2 u1 u2 u3) (Ka u1 u2 u3) (K3 u1 u2 u3) (Ww u1 u2 u3) (R12 e) (R13 e) (R23 e) (va12 e) (va13 e) (vb12 e) (vb23 e) (vc13 e) (vc23 e))^2)/sp (R12 e) (R13 e) (R23 e).
Proof. intros U1 U2 U3 L2 L3 U HT. destruct (JV_all u1 u2 u3 U1 U2 U3 L2 L3) as [A B]. unfold JV,JP in A. fold U in A. unfold be in A,B. fold U in A,B.
 assert (PU: 0<U) by (unfold U,UP,Rdiv; repeat apply Rplus_lt_0_compat; apply Rmult_lt_0_compat; try lra; apply Rinv_0_lt_compat; repeat apply Rmult_lt_0_compat; auto).
 replace (u1*u2/(16*(u1+u2)^2)) with (Cc u1 u2/Cd u1 u2) by (unfold Cc,Cd,Hh; field; lra).
 match goal with |- ?x <= -?c*(u3*U+?f^2)/?s => set (dF:=x) in *; set (cc:=c) in *; set (ff:=f) in *; set (ss:=s) in * end.
 match type of B with ?b+_<=0 => set (b0:=b) in * end. set (T:=TP u1 u2 u3 (v11 e) (v22 e) (v33 e)) in *. set (y := cc*u3*U/ss) in *.
 replace (-cc*(u3*U+ff^2)/ss) with (-y-cc*ff^2/ss) by (unfold y,Rdiv; ring). set (z := cc*ff^2/ss) in *. clearbody dF cc ff ss b0 T y z U. nra. Qed.
End P.
