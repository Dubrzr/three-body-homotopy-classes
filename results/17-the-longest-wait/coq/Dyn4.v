(* gam a droite (B >= 3/2) : l = 2B-2, m = 1/l *)
From Coq Require Import Reals ZArith Lra Lia Psatz. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot. Require Import Flot Bloc4 Dyn2 Dyn3. Require Import Aff Form Reel. Open Scope R_scope.
Definition gamM (m r b z:R) := m*m*(z*(439/500+(1-m)*(2/5+7/25*(1-m))+(19/100-(1-m)*(11/25-13/50*(1-m)))*xq r z)-b*((1-m)*(37/50+34/25*(1-m)))).
Definition gamM1 (m r b z m1 r1 b1 z1:R) := 2*(m*m1)*(z*(439/500+(1-m)*(2/5+7/25*(1-m))+(19/100-(1-m)*(11/25-13/50*(1-m)))*xq r z)-b*((1-m)*(37/50+34/25*(1-m))))
 +m*m*(z1*(439/500+(1-m)*(2/5+7/25*(1-m))+(19/100-(1-m)*(11/25-13/50*(1-m)))*xq r z)+z*(-m1*(2/5+14/25*(1-m))+m1*(11/25-13/25*(1-m))*xq r z+(19/100-(1-m)*(11/25-13/50*(1-m)))*dxq r z r1 z1)-(b1*((1-m)*(37/50+34/25*(1-m)))-b*(m1*(37/50+68/25*(1-m))))).
Lemma d_gamM (m r b z:R->R) t m1 r1 b1 z1 : 0<r t -> is_derive m t m1 -> is_derive r t r1 -> is_derive b t b1 -> is_derive z t z1 -> is_derive (fun t => gamM (m t) (r t) (b t) (z t)) t (gamM1 (m t) (r t) (b t) (z t) m1 r1 b1 z1).
Proof. intros R0 Dm Dr Db Dz. pose proof (d_xq r z t r1 z1 R0 Dr Dz) as X. assert (W: is_derive (fun t => 1-m t) t (0-m1)) by (apply (dsub (fun _ => 1) m); [apply dcst|exact Dm]).
 assert (A0: is_derive (fun t => 439/500+(1-m t)*(2/5+7/25*(1-m t))) t (0+((0-m1)*(2/5+7/25*(1-m t))+(1-m t)*(0+(0*(1-m t)+7/25*(0-m1)))))).
 { apply (dadd (fun _ => 439/500) (fun t => (1-m t)*(2/5+7/25*(1-m t)))). apply dcst. apply (dmul (fun t => 1-m t) (fun t => 2/5+7/25*(1-m t))). exact W. apply (dadd (fun _ => 2/5) (fun t => 7/25*(1-m t))). apply dcst. apply (dmul (fun _ => 7/25) (fun t => 1-m t)). apply dcst. exact W. }
 assert (A1: is_derive (fun t => 19/100-(1-m t)*(11/25-13/50*(1-m t))) t (0-((0-m1)*(11/25-13/50*(1-m t))+(1-m t)*(0-(0*(1-m t)+13/50*(0-m1)))))).
 { apply (dsub (fun _ => 19/100) (fun t => (1-m t)*(11/25-13/50*(1-m t)))). apply dcst. apply (dmul (fun t => 1-m t) (fun t => 11/25-13/50*(1-m t))). exact W. apply (dsub (fun _ => 11/25) (fun t => 13/50*(1-m t))). apply dcst. apply (dmul (fun _ => 13/50) (fun t => 1-m t)). apply dcst. exact W. }
 assert (A2: is_derive (fun t => (1-m t)*(37/50+34/25*(1-m t))) t ((0-m1)*(37/50+34/25*(1-m t))+(1-m t)*(0+(0*(1-m t)+34/25*(0-m1))))).
 { apply (dmul (fun t => 1-m t) (fun t => 37/50+34/25*(1-m t))). exact W. apply (dadd (fun _ => 37/50) (fun t => 34/25*(1-m t))). apply dcst. apply (dmul (fun _ => 34/25) (fun t => 1-m t)). apply dcst. exact W. }
 unfold gamM. eapply dval. apply (dmul (fun t => m t*m t) (fun t => z t*(439/500+(1-m t)*(2/5+7/25*(1-m t))+(19/100-(1-m t)*(11/25-13/50*(1-m t)))*xq (r t) (z t))-b t*((1-m t)*(37/50+34/25*(1-m t))))). apply (dmul m m); exact Dm.
 apply (dsub (fun t => z t*(439/500+(1-m t)*(2/5+7/25*(1-m t))+(19/100-(1-m t)*(11/25-13/50*(1-m t)))*xq (r t) (z t))) (fun t => b t*((1-m t)*(37/50+34/25*(1-m t))))).
 apply (dmul z (fun t => 439/500+(1-m t)*(2/5+7/25*(1-m t))+(19/100-(1-m t)*(11/25-13/50*(1-m t)))*xq (r t) (z t))). exact Dz. apply (dadd (fun t => 439/500+(1-m t)*(2/5+7/25*(1-m t))) (fun t => (19/100-(1-m t)*(11/25-13/50*(1-m t)))*xq (r t) (z t))). exact A0. apply (dmul (fun t => 19/100-(1-m t)*(11/25-13/50*(1-m t))) (fun t => xq (r t) (z t))). exact A1. exact X.
 apply (dmul b (fun t => (1-m t)*(37/50+34/25*(1-m t)))). exact Db. exact A2.
 cbv beta. unfold gamM1. set (x := xq (r t) (z t)). set (dx := dxq (r t) (z t) r1 z1). clearbody x dx. field. Qed.
Theorem idD (p e A Y K s om : R) : 0<p -> 0<e -> 0<om -> p*p*(om*om) = 1+/(e*e)/2-A*A/(e*e) ->
 let m := e*e in let l := /m in let r := p*p in let b := A/e/p in let z := Y/(e*e*e)/p in let B := 1+l/2 in let k := K/m in let N := 2*(s/(m*m*m))+15/2*k in
 let b1 := (k/2-r*(b*b+om*om))/(r*r) in let z1 := -(r*(z*z)+2*(r*(b*z))+N+k/2)/(r*r) in let B1 := b*k/r in
 let f := droiteR m A Y 1 in
 r*Pq l om b z*Gq l (2*B1) r b z om N (gamM m r b z) (gamM1 m r b z (-(2*B1)*(m*m)) (2*b) b1 z1)*(m*m*m*(m*m*m)) = GR (fC f) (f1 f) (f0 f) m K s.
Proof. intros p0 e0 o0 E. cbv zeta. pose proof (Rle_0_sqr Y) as z0. unfold Rsqr in z0. assert (pp: 0<p*p) by now apply Rmult_lt_0_compat. assert (ee: 0<e*e) by now apply Rmult_lt_0_compat. assert (Eo: om*om = (1+/(e*e)/2-A*A/(e*e))/(p*p)) by (apply Rmult_eq_reg_l with (p*p); [rewrite E; field; lra|lra]).
 assert (o2: 0<om*om) by now apply Rmult_lt_0_compat. assert (q0: 0<1+/(e*e)/2-A*A/(e*e)) by (rewrite <- E; now apply Rmult_lt_0_compat). assert (q1: 0<e*e*2+1-A*A*2) by (replace (e*e*2+1-A*A*2) with (2*(e*e)*(1+/(e*e)/2-A*A/(e*e))) by (field; lra); apply Rmult_lt_0_compat; lra).
 clear E. unfold Gq,Pq,gamM1,gamM,dxq,xq. rewrite Eo in *. unfold GR,droiteR,droiteG,bind. cbn [fC f1 f0]. nombres. field. repeat split; try lra.
 - assert (0<e*e*(e*e)*(e*e)) by (apply Rmult_lt_0_compat; auto; now apply Rmult_lt_0_compat). lra.
 - pose proof (Rle_0_sqr (Y+A*(e*e))) as z1. unfold Rsqr in z1. lra. Qed.
