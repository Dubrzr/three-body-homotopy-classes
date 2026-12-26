(* L'horloge : 3/4 (chi - sin chi cos chi) + sin^2 chi . om r gam, ou cot chi = c = (z+b)/(l om).  Sa derivee. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Flot Bloc4. Open Scope R_scope.
Definition Hor (c g om r:R) := 3/4*(PI/2-atan c-c/(1+c*c))+om*(r*g)/(1+c*c).
Definition Pq (l om b z:R) := l*l*(om*om)+(z+b)*(z+b).
Definition Gq (l l1 r b z om N g g1:R) := l*l*((l*(N+r*(om*om+(z+b)*(z+b)))+r*r*l1*(z+b))/(r*Pq l om b z)*(3/2+2*(r*(z+b))*g/l)+2*(r*b)*g+r*r*g1)-r*Pq l om b z.
Lemma c1p c : 0<1+c*c. Proof. pose proof (Rle_0_sqr c) as H. unfold Rsqr in H. lra. Qed.
Lemma d_atan c t c1 : is_derive c t c1 -> is_derive (fun t => atan (c t)) t (c1/(1+c t*c t)).
Proof. intro H. eapply dval. apply (is_derive_comp atan c t (/(1+(c t)^2)) c1). apply is_derive_Reals. pose proof (derivable_pt_lim_atan (c t)) as K. exact K. exact H. unfold scal; simpl; unfold mult; simpl. pose proof (c1p (c t)). field. lra. Qed.
Lemma dHor (c g r:R->R) om t c1 g1 r1 : is_derive c t c1 -> is_derive g t g1 -> is_derive r t r1 -> is_derive (fun t => Hor (c t) (g t) om (r t)) t (-(3/2)*c1/((1+c t*c t)*(1+c t*c t))+om*((r1*g t+r t*g1)/(1+c t*c t)-2*(r t*g t)*(c t*c1)/((1+c t*c t)*(1+c t*c t)))).
Proof. intros Dc Dg Dr. pose proof (c1p (c t)) as P. assert (DI: is_derive (fun t => /(1+c t*c t)) t (-(2*(c t*c1))/((1+c t*c t)*(1+c t*c t)))).
 { eapply dval. apply (dinv (fun t => 1+c t*c t)). apply (dadd (fun _ => 1) (fun t => c t*c t)). apply dcst. apply (dmul c c); exact Dc. lra. cbv beta. field. lra. }
 unfold Hor. eapply dval. apply (dadd (fun t => 3/4*(PI/2-atan (c t)-c t/(1+c t*c t))) (fun t => om*(r t*g t)/(1+c t*c t))).
 - apply (dmul (fun _ => 3/4) (fun t => PI/2-atan (c t)-c t/(1+c t*c t))). apply dcst. apply (dsub (fun t => PI/2-atan (c t)) (fun t => c t/(1+c t*c t))). apply (dsub (fun _ => PI/2) (fun t => atan (c t))). apply dcst. apply d_atan. exact Dc. apply (dmul c (fun t => /(1+c t*c t))). exact Dc. exact DI.
 - apply (dmul (fun t => om*(r t*g t)) (fun t => /(1+c t*c t))). apply (dmul (fun _ => om) (fun t => r t*g t)). apply dcst. apply (dmul r g). exact Dr. exact Dg. exact DI.
 - cbv beta. field. lra. Qed.
Lemma dcot (l b z:R->R) om t l1 b1 z1 : is_derive l t l1 -> is_derive b t b1 -> is_derive z t z1 -> 0<l t -> 0<om -> is_derive (fun t => (z t+b t)/(l t*om)) t ((z1+b1)/(l t*om)-(z t+b t)*l1/(l t*l t*om)).
Proof. intros Dl Db Dz L O. eapply dval. apply (dmul (fun t => z t+b t) (fun t => /(l t*om))). apply (dadd z b). exact Dz. exact Db. apply (dinv (fun t => l t*om)). apply (dmul l (fun _ => om)). exact Dl. apply dcst. assert (0<l t*om) by now apply Rmult_lt_0_compat. lra. cbv beta. field. split; lra. Qed.
Theorem dHorloge (l g r b z:R->R) om t l1 g1 k N : 0<l t -> 0<om -> 0<r t -> is_derive l t l1 -> is_derive g t g1 -> is_derive r t (2*b t) -> is_derive b t ((k/2-r t*(b t*b t+om*om))/(r t*r t)) -> is_derive z t (-(r t*(z t*z t)+2*(r t*(b t*z t))+N+k/2)/(r t*r t)) ->
 is_derive (fun t => Hor ((z t+b t)/(l t*om)) (g t) om (r t)) t (om*om*om*(1+Gq (l t) l1 (r t) (b t) (z t) om N (g t) g1/(r t*Pq (l t) om (b t) (z t)))).
Proof. intros L O R0 Dl Dg Dr Db Dz. eapply dval. exact (dHor (fun t => (z t+b t)/(l t*om)) g r om t _ g1 (2*b t) (dcot l b z om t l1 _ _ Dl Db Dz L O) Dg Dr).
 cbv beta. unfold Gq,Pq. set (l0 := l t) in *. set (g0 := g t). set (r0 := r t) in *. set (b0 := b t). set (z0 := z t). clearbody l0 g0 r0 b0 z0. assert (P: 0<l0*l0*(om*om)+(z0+b0)*(z0+b0)). { pose proof (Rle_0_sqr (z0+b0)) as S. unfold Rsqr in S. assert (0<l0*l0*(om*om)) by (repeat apply Rmult_lt_0_compat; auto). lra. }
 field. repeat split; try lra. Qed.
