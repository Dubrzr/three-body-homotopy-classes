(* Le triangle equilateral de Lagrange, d'effondrement a effondrement, a l'energie -h : il dure exactement wait h, sans aucun alignement. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Bloc4 Equi7 Statement8. Import ListNotations. Open Scope R_scope.
Section L.
Variable h:R. Hypothesis h0 : 0<h.
Definition Lh := 3/h. Definition Th := Lh*sqrt Lh.
Lemma L0 : 0<Lh. Proof. apply Rdiv_lt_0_compat; lra. Qed.
Lemma T0 : 0<Th. Proof. pose proof L0. apply Rmult_lt_0_compat; auto. now apply sqrt_lt_R0. Qed.
Lemma T2 : Th*Th = Lh*Lh*Lh. Proof. pose proof L0 as H. unfold Th. replace (Lh*sqrt Lh*(Lh*sqrt Lh)) with (Lh*Lh*(sqrt Lh*sqrt Lh)) by ring. rewrite sqrt_sqrt by lra. ring. Qed.
Lemma demi : Th*Tf = wait h/2.
Proof. unfold Th,Tf,H2,s6,wait,Lh. pose proof PI_RGT_0 as P. rewrite (sqrt_div 3 h) by lra. assert (E: sqrt 6 = sqrt 2*sqrt 3) by (rewrite <- sqrt_mult by lra; f_equal; ring). rewrite E. assert (0<sqrt 2) by (apply sqrt_lt_R0; lra). assert (0<sqrt 3) by (apply sqrt_lt_R0; lra). assert (0<sqrt h) by now apply sqrt_lt_R0. field. repeat split; lra. Qed.
Definition Ra t := Lh*ra (t/Th). Definition Wa t := Lh/Th*wa (t/Th).
Lemma dedans t : -(wait h/2)<t<wait h/2 -> -Tf<t/Th<Tf.
Proof. intro H. rewrite <- demi in H. pose proof T0 as T. split; apply (Rmult_lt_reg_l Th); auto; replace (Th*(t/Th)) with t by (field; lra); lra. Qed.
Lemma Ra_p t : -(wait h/2)<t<wait h/2 -> 0<Ra t. Proof. intro H. apply Rmult_lt_0_compat. exact L0. apply ra_p. now apply dedans. Qed.
Lemma d_ech t : is_derive (fun t => t/Th) t (/Th). Proof. pose proof T0. eapply dval. apply (ddiv (fun t => t)). apply (is_derive_id (K:=R_AbsRing)). unfold one; simpl. field. lra. Qed.
Lemma d_Ra t : -(wait h/2)<t<wait h/2 -> is_derive Ra t (Wa t).
Proof. intro H. pose proof T0 as T. unfold Ra,Wa. eapply dval. apply (dsca (fun t => ra (t/Th))). apply (is_derive_comp ra (fun t => t/Th) t). apply d_ra. now apply dedans. apply d_ech. unfold scal; simpl; unfold mult; simpl. field. lra. Qed.
Lemma d_Wa t : -(wait h/2)<t<wait h/2 -> is_derive Wa t (-3/(Ra t*Ra t)).
Proof. intro H. pose proof T0 as T. pose proof T2 as TT. pose proof L0 as L. pose proof (ra_p _ (dedans t H)) as r0. unfold Ra,Wa. eapply dval. apply (dsca (fun t => wa (t/Th))). apply (is_derive_comp wa (fun t => t/Th) t). apply d_wa. now apply dedans. apply d_ech. unfold scal; simpl; unfold mult; simpl. set (q := ra (t/Th)) in *. clearbody q.
 replace (Lh/Th*(/Th*(-3/(q*q)))) with (-3*Lh/(Th*Th*(q*q))) by (field; lra). rewrite TT. field. lra. Qed.
Definition lagrange : motion := Motion (fun i t => cx i*Ra t) (fun i t => cy i*Ra t) (fun i t => cx i*Wa t) (fun i t => cy i*Wa t).
Lemma lag_ec i j t : -(wait h/2)<t<wait h/2 -> body i -> body j -> i<>j -> dist lagrange i j t = Ra t.
Proof. intros Ht Hi Hj ij. pose proof (Ra_p t Ht) as r0. pose proof s32 as S. unfold dist. cbn [x y lagrange]. set (q := Ra t) in *. clearbody q. rewrite <- (sqrt_square q) at 5 by lra. f_equal. destruct Hi as [->|[->| ->]]; destruct Hj as [->|[->| ->]]; try (exfalso; now apply ij); cbn [cx cy]; cbn [pow]; nra. Qed.
Lemma lag_newton : newton lagrange (-(wait h/2)) (wait h/2).
Proof. intros t Ht. pose proof (Ra_p t Ht) as r0. split. intros i j Hi Hj ij. rewrite lag_ec by auto. lra. intros i Hi. split. apply (dsca Ra). now apply d_Ra. split. apply (dsca Ra). now apply d_Ra.
 assert (E: forall i j, body i -> body j -> i<>j -> dist lagrange i j t = Ra t) by (intros; now apply lag_ec). assert (c1: body 1) by (left; auto). assert (c2: body 2) by (right; left; auto). assert (c3: body 3) by (right; right; auto).
 split; (eapply dval; [apply (dsca Wa); now apply d_Wa|]); destruct Hi as [->|[->| ->]]; cbn [force]; unfold pull; rewrite !E by auto; cbn [x y lagrange cx cy]; field; lra. Qed.
Lemma wp : 0<wait h/2. Proof. rewrite <- demi. apply Rmult_lt_0_compat. exact T0. exact Tf_p. Qed.
Lemma Wa0 : Wa 0 = 0. Proof. unfold Wa,wa. replace (0/Th) with 0 by (unfold Rdiv; ring). rewrite te_0,sin_0. unfold Rdiv. ring. Qed.
Lemma Ra0 : Ra 0 = Lh. Proof. unfold Ra,ra. replace (0/Th) with 0 by (unfold Rdiv; ring). rewrite te_0,cos_0. ring. Qed.
Lemma lag_rest : at_rest lagrange 0. Proof. intros i _. cbn [vx vy lagrange]. rewrite Wa0. split; ring. Qed.
Lemma lag_spin : no_spin lagrange (-(wait h/2)) (wait h/2) h.
Proof. pose proof wp as W. pose proof L0 as L. split. exact lag_newton. exists 0. split. lra. split. split; cbn [vx vy lagrange]; rewrite Wa0; ring. split. unfold angular_momentum. cbn [x y vx vy lagrange]. rewrite Wa0. ring.
 unfold energy. rewrite !lag_ec by (try lra; unfold body; auto). cbn [vx vy lagrange]. rewrite Wa0,Ra0. unfold Lh. field. lra. Qed.
Lemma lag_aligned t : -(wait h/2)<t<wait h/2 -> ~aligned lagrange t.
Proof. intros Ht H. pose proof (Ra_p t Ht) as r0. unfold aligned in H. cbn [x y lagrange cx cy] in H. assert (S: 0<s3) by (unfold s3; assert (0<sqrt 3) by (apply sqrt_lt_R0; lra); lra). assert (K: 3*s3*(Ra t*Ra t) = 0) by lra. assert (0<Ra t*Ra t) by nra. nra. Qed.
End L.
