(* Controle des definitions : le triangle equilateral de Lagrange en expansion, q_i(t) = t^(2/3) e_i, solution explicite connue depuis 1772,
   satisfait bien "newton" et "sol_nulle". Les hypotheses des theoremes ne sont donc pas contradictoires par construction. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot.
Require Import Limite2 Mouvement2 Final2 Suites2.
Open Scope R_scope.
Definition r3 := sqrt 3. Lemma r3p : 0<r3 /\ r3*r3 = 3. Proof. unfold r3. split. apply sqrt_lt_R0; lra. apply sqrt_sqrt; lra. Qed.
Definition u t := Rpower t (2/3). Definition w t := 2/3*Rpower t (-1/3).
Definition mL := 2*r3/9.
Definition Lag := Mv u (fun _ => 0) (fun t => -1/2*u t) (fun t => r3/2*u t) (fun t => -1/2*u t) (fun t => -r3/2*u t)
                     w (fun _ => 0) (fun t => -1/2*w t) (fun t => r3/2*w t) (fun t => -1/2*w t) (fun t => -r3/2*w t).
Lemma up t : 0<u t. Proof. unfold u,Rpower. apply exp_pos. Qed.
Lemma d_pow a t : 0<t -> is_derive (fun t => Rpower t a) t (a*Rpower t (a-1)).
Proof. intro H. unfold Rpower. auto_derive; auto. replace ((a-1)*ln t) with (a*ln t-ln t) by ring. unfold Rminus. rewrite exp_plus,exp_Ropp,exp_ln by auto. ring. Qed.
Lemma du t : 0<t -> is_derive u t (w t). Proof. intro H. unfold u,w. replace (-1/3) with (2/3-1) by field. now apply d_pow. Qed.
Lemma dw t : 0<t -> is_derive w t (-(2/9)/(u t)^2).
Proof. intro H. replace (-(2/9)/(u t)^2) with (2/3*(-1/3*Rpower t (-1/3-1))). apply (is_derive_scal (fun t => Rpower t (-1/3)) t (2/3)). now apply d_pow.
 unfold u. replace (Rpower t (2/3)^2) with (Rpower t (4/3)). 2:{ simpl. rewrite Rmult_1_r,<- Rpower_plus. f_equal. field. } replace (-1/3-1) with (-(4/3)) by field. rewrite Rpower_Ropp. field. apply Rgt_not_eq,exp_pos. Qed.
Lemma dd a : 0<a -> sqrt (3*a^2) = r3*a. Proof. intro H. rewrite sqrt_mult by (try lra; apply pow2_ge_0). rewrite sqrt_pow2 by lra. reflexivity. Qed.
Lemma dl t : D12 Lag t = r3*u t /\ D13 Lag t = r3*u t /\ D23 Lag t = r3*u t.
Proof. pose proof (up t) as P. pose proof r3p as [_ E]. unfold D12,D13,D23,dist; simpl. repeat split; rewrite <- (dd (u t) P); f_equal; nra. Qed.
Theorem Lagrange_newton t : 0<t -> newton mL mL mL Lag t.
Proof. intro H. pose proof (up t) as P. pose proof r3p as [Rp E]. destruct (dl t) as [e1 [e2 e3]]. pose proof (du t H) as A. pose proof (dw t H) as B.
 assert (Q: 0<r3*u t) by (now apply Rmult_lt_0_compat).
 assert (D: forall c l l', is_derive l' t l -> is_derive (fun t => c*l' t) t (c*l)) by (intros c l l' K; apply (is_derive_scal l' t c); exact K).
 assert (Z: is_derive (fun _:R => 0) t 0) by apply (is_derive_const (V:=R_NormedModule)).
 assert (I: /(r3*u t)^3 = /(3*r3*(u t)^3)) by (f_equal; replace ((r3*u t)^3) with (r3*r3*r3*(u t)^3) by ring; rewrite E; ring).
 constructor; rewrite ?e1,?e2,?e3; auto; simpl; auto; unfold acc,Rdiv; rewrite ?I.
 - replace (-mL*_*_-_) with (-(2/9)/(u t)^2). exact B. unfold mL. field_simplify_eq; [|repeat split; lra]. ring.
 - replace (-mL*_*_-_) with 0. exact Z. unfold mL. field. repeat split; lra.
 - replace (-mL*_*_-_) with (-1/2*(-(2/9)/(u t)^2)). apply (D (-1/2) _ w B). unfold mL. field_simplify_eq; [|repeat split; lra]. ring.
 - replace (-mL*_*_-_) with (r3/2*(-(2/9)/(u t)^2)). apply (D (r3/2) _ w B). unfold mL. field_simplify_eq; [|repeat split; lra]. nra.
 - replace (-mL*_*_-_) with (-1/2*(-(2/9)/(u t)^2)). apply (D (-1/2) _ w B). unfold mL. field_simplify_eq; [|repeat split; lra]. ring.
 - replace (-mL*_*_-_) with (-r3/2*(-(2/9)/(u t)^2)). apply (D (-r3/2) _ w B). unfold mL. field_simplify_eq; [|repeat split; lra]. nra. Qed.
Theorem Lagrange_sol : sol_nulle mL mL mL 0 Lag.
Proof. constructor. exact Lagrange_newton. exists 1. split. lra. unfold impx,impy,moment; simpl. repeat split; field. Qed.
Print Assumptions Lagrange_sol.
