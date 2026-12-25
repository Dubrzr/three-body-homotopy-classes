(* Une solution bornee (masses egales, moment cinetique nul) passe une infinite de fois par des alignements de type 3. *)
From Coq Require Import Reals ZArith Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot.
Require Import Mecanique Forme2 Etats2 Limite2 Continu2 Mouvement2 Croissance2 Perm2 Taille2 Borne2.
Open Scope R_scope.
(* si J' >= c > 0 et I' = 2J, alors I n'est pas bornee *)
Lemma parabole (I J:R->R) a c M : 0<c -> (forall t, a<=t -> is_derive I t (2*J t)) -> (exists J0, forall t, a<=t -> J0+c*(t-a)<=J t) -> (forall t, a<=t -> 0<=I t<=M) -> False.
Proof. intros Pc DI [J0 HJ] B. set (x := (2*Rabs J0+M+1)/c+1). assert (M0: 0<=M) by (destruct (B a (Rle_refl a)); lra). pose proof (Rabs_pos J0) as A0.
 assert (X0: 0<=(2*Rabs J0+M+1)/c) by (apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; auto]). assert (X1: 1<=x) by (unfold x; lra).
 assert (cx: c*x = 2*Rabs J0+M+1+c) by (unfold x; field; lra).
 assert (K: I a-(2*J0*(a-a)+c*(a-a)^2)<=I (a+x)-(2*J0*(a+x-a)+c*(a+x-a)^2)).
 { apply (monte (fun t => I t-(2*J0*(t-a)+c*(t-a)^2)) a (a+x)). lra. intros t Ht. exists (2*J t-(2*J0+2*c*(t-a))). split.
   - pose proof (DI t (proj1 Ht)) as D. auto_derive. { now exists (2*J t). } rewrite (UD I t _ D). ring. - pose proof (HJ t (proj1 Ht)). lra. }
 replace (a-a) with 0 in K by ring. replace (a+x-a) with x in K by ring. destruct (B a (Rle_refl a)) as [b1 _]. destruct (B (a+x) ltac:(lra)) as [_ b2].
 assert (Y: M+1<=x*(2*J0+c*x)). { assert (-Rabs J0<=J0) by (pose proof (Rle_abs (-J0)); rewrite Rabs_Ropp in *; lra). apply Rle_trans with (1*(2*J0+c*x)). rewrite cx; lra. apply Rmult_le_compat_r; rewrite ?cx; lra. }
 replace (2*J0*x+c*x^2) with (x*(2*J0+c*x)) in K by ring. replace (2*J0*0+c*0^2) with 0 in K by ring. lra. Qed.
Section B.
Variable t0 ka a M:R. Variable q:mouvement. Hypothesis KA:0<ka.
Hypothesis N : forall t, t0<t -> newton 1 1 1 q t.
Hypothesis C : forall t, t0<t -> impx 1 1 1 q t = 0 /\ impy 1 1 1 q t = 0 /\ moment 1 1 1 q t = 0 /\ energie 1 1 1 q t = -ka.
Hypothesis A0 : t0<a.
Hypothesis T3 : forall t, a<=t -> D12 q t<D13 q t+D23 q t.
Hypothesis Bo : forall t, a<=t -> sp_ q t<=M.
Lemma tailles t : t0<t -> 0<D12 q t<=sp_ q t /\ 0<D13 q t<=sp_ q t /\ 0<D23 q t<=sp_ q t.
Proof. intro Ht. destruct (N t Ht) as [c1 c2 c3 _ _ _ _ _ _ _ _ _ _ _ _]. destruct (tri3 q t) as [u1 [u2 u3]]. unfold sp_. repeat split; lra. Qed.
Theorem bornee_impossible : False.
Proof. assert (PM: 0<M) by (destruct (tailles a A0) as [h _]; pose proof (Bo a (Rle_refl a)); lra).
 apply (parabole (I1 q) (JJ q) a (6*ka) (3*M^2)); [lra| | |].
 - intros t Ht. apply (dI1 t0 q N); lra.
 - set (l := 2*ka). set (c1 := 3*l^2*M^2). assert (P1: 0<=c1) by (unfold c1; pose proof (pow2_ge_0 l); pose proof (pow2_ge_0 M); repeat apply Rmult_le_pos; lra).
   exists (JJ q a-c1*Gam ka). intros t Ht.
   assert (K: JJ q a+c1*G2 ka q a-6*ka*(a-a)<=JJ q t+c1*G2 ka q t-6*ka*(t-a)).
   { apply (monte (fun t => JJ q t+c1*G2 ka q t-6*ka*(t-a)) a t Ht). intros x Hx. assert (Hx0: t0<x) by lra.
     destruct (dG2 t0 ka q KA N C x Hx0 (T3 x (proj1 Hx))) as [g [Dg Lg]].
     assert (C': forall t, t0<t -> impx 1 1 1 q t = 0 /\ impy 1 1 1 q t = 0 /\ energie 1 1 1 q t = -ka) by (intros u Hu; destruct (C u Hu) as [h1 [h2 [_ h4]]]; auto).
     pose proof (dJJ t0 (-ka) q N C' x Hx0) as DJ. exists (3*potentiel 1 1 1 q x+6*(-ka)+c1*g-6*ka). split.
     - auto_derive. { split; [now eexists; exact DJ|split; [now exists g|auto]]. } rewrite (UD _ _ _ DJ),(UD (G2 ka q) x g Dg). ring.
     - destruct (tailles x Hx0) as [[p1 q1] [[p2 q2] [p3 q3]]]. pose proof (Bo x (proj1 Hx)) as bx. set (r := D12 q x) in *. set (s := sp_ q x) in *.
       assert (E1: 2*l-l^2*r<=potentiel 1 1 1 q x). { unfold potentiel. fold r. assert (0<1*1/D13 q x) by (apply Rdiv_lt_0_compat; lra). assert (0<1*1/D23 q x) by (apply Rdiv_lt_0_compat; lra). assert (2*l-l^2*r<=1*1/r). { apply Rmult_le_reg_r with r; auto. replace (1*1/r*r) with 1 by (field; lra). pose proof (pow2_ge_0 (l*r-1)). lra. } lra. }
       assert (E2: r<=M^2*g). { apply Rle_trans with (M^2*(r/s^2)). 2: apply Rmult_le_compat_l; auto; apply pow2_ge_0. assert (PS: 0<s^2) by (apply pow_lt; lra). apply Rmult_le_reg_r with (s^2); auto. replace (M^2*(r/s^2)*s^2) with (r*M^2) by (field; lra). apply Rmult_le_compat_l. lra. apply pow_incr; lra. }
       assert (E3: 3*l^2*r<=c1*g). { unfold c1. replace (3*l^2*M^2*g) with (3*l^2*(M^2*g)) by ring. apply Rmult_le_compat_l; auto. pose proof (pow2_ge_0 l). lra. } unfold l in *. lra. }
   replace (a-a) with 0 in K by ring. pose proof (G2_b ka q KA a t) as GB. assert (c1*(G2 ka q t-G2 ka q a)<=c1*Gam ka) by (apply Rmult_le_compat_l; auto). lra.
 - intros t Ht. destruct (tailles t ltac:(lra)) as [[p1 q1] [[p2 q2] [p3 q3]]]. pose proof (Bo t Ht) as b. unfold I1. assert (D12 q t^2<=M^2) by (apply pow_incr; lra). assert (D13 q t^2<=M^2) by (apply pow_incr; lra). assert (D23 q t^2<=M^2) by (apply pow_incr; lra).
   pose proof (pow2_ge_0 (D12 q t)). pose proof (pow2_ge_0 (D13 q t)). pose proof (pow2_ge_0 (D23 q t)). lra. Qed.
End B.
(* une solution bornee a une energie strictement negative (viriel) *)
Theorem bornee_neg t0 E0 a M q : (forall t, t0<t -> newton 1 1 1 q t) -> (forall t, t0<t -> impx 1 1 1 q t = 0 /\ impy 1 1 1 q t = 0 /\ energie 1 1 1 q t = E0) -> t0<a -> (forall t, a<=t -> sp_ q t<=M) -> E0<0.
Proof. intros N C A0 Bo. destruct (Rlt_or_le E0 0) as [|E1]; auto. exfalso. assert (PM: 0<M) by (destruct (tailles t0 q N a A0) as [h _]; pose proof (Bo a (Rle_refl a)); lra).
 apply (parabole (I1 q) (JJ q) a (3/M) (3*M^2)). apply Rdiv_lt_0_compat; lra.
 - intros t Ht. apply (dI1 t0 q N); lra.
 - exists (JJ q a). intros t Ht. assert (K: JJ q a-3/M*(a-a)<=JJ q t-3/M*(t-a)).
   { apply (monte (fun t => JJ q t-3/M*(t-a)) a t Ht). intros x Hx. assert (Hx0: t0<x) by lra. pose proof (dJJ t0 E0 q N C x Hx0) as DJ. exists (3*potentiel 1 1 1 q x+6*E0-3/M). split.
     - auto_derive. { now eexists; exact DJ. } rewrite (UD _ _ _ DJ). ring.
     - destruct (tailles t0 q N x Hx0) as [[p1 q1] [[p2 q2] [p3 q3]]]. pose proof (Bo x (proj1 Hx)) as bx. assert (/M<=/D12 q x) by (apply Rinv_le_contravar; lra). unfold potentiel,Rdiv. assert (0</D13 q x) by (apply Rinv_0_lt_compat; lra). assert (0</D23 q x) by (apply Rinv_0_lt_compat; lra). lra. }
   replace (a-a) with 0 in K by ring. lra.
 - intros t Ht. destruct (tailles t0 q N t ltac:(lra)) as [[p1 q1] [[p2 q2] [p3 q3]]]. pose proof (Bo t Ht) as b. unfold I1. assert (D12 q t^2<=M^2) by (apply pow_incr; lra). assert (D13 q t^2<=M^2) by (apply pow_incr; lra). assert (D23 q t^2<=M^2) by (apply pow_incr; lra).
   pose proof (pow2_ge_0 (D12 q t)). pose proof (pow2_ge_0 (D13 q t)). pose proof (pow2_ge_0 (D23 q t)). lra. Qed.
Print Assumptions bornee_impossible.
