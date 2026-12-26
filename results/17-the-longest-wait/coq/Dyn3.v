(* gam a gauche (B <= 3/2) : sa derivee, et l'identite avec les formules calculees *)
From Coq Require Import Reals ZArith Lra Lia Psatz. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot. Require Import Flot Bloc4 Dyn2. Require Import Aff Form Reel. Open Scope R_scope.
Definition xq (r z:R) := r*(z*z)/(r*(z*z)+9).
Definition gamL (B r b z:R) := z*(439/500-4/25*(1-2/3*B)+(19/100+17/100*(1-2/3*B))*xq r z)-b*(37/100*(1-2/3*B)).
Definition dxq (r z r1 z1:R) := 9*(r1*(z*z)+2*(r*(z*z1)))/((r*(z*z)+9)*(r*(z*z)+9)).
Definition gamL1 (B r b z B1 r1 b1 z1:R) := z1*(439/500-4/25*(1-2/3*B)+(19/100+17/100*(1-2/3*B))*xq r z)+z*(4/25*(2/3*B1)-17/100*(2/3*B1)*xq r z+(19/100+17/100*(1-2/3*B))*dxq r z r1 z1)-(b1*(37/100*(1-2/3*B))-b*(37/100*(2/3*B1))).
Lemma rz9 r z : 0<r -> 0<r*(z*z)+9. Proof. intro H. pose proof (Rle_0_sqr z) as S. unfold Rsqr in S. assert (0<=r*(z*z)) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma d_xq (r z:R->R) t r1 z1 : 0<r t -> is_derive r t r1 -> is_derive z t z1 -> is_derive (fun t => xq (r t) (z t)) t (dxq (r t) (z t) r1 z1).
Proof. intros R0 Dr Dz. pose proof (rz9 _ (z t) R0) as P. assert (D: is_derive (fun t => r t*(z t*z t)) t (r1*(z t*z t)+r t*(z1*z t+z t*z1))) by (apply (dmul r (fun t => z t*z t)); [exact Dr|apply (dmul z z); exact Dz]).
 unfold xq,dxq. eapply dval. apply (dmul (fun t => r t*(z t*z t)) (fun t => /(r t*(z t*z t)+9))). exact D. apply (dinv (fun t => r t*(z t*z t)+9)). apply (dadd (fun t => r t*(z t*z t)) (fun _ => 9)). exact D. apply dcst. lra. cbv beta. field. lra. Qed.
Lemma d_gamL (B r b z:R->R) t B1 r1 b1 z1 : 0<r t -> is_derive B t B1 -> is_derive r t r1 -> is_derive b t b1 -> is_derive z t z1 -> is_derive (fun t => gamL (B t) (r t) (b t) (z t)) t (gamL1 (B t) (r t) (b t) (z t) B1 r1 b1 z1).
Proof. intros R0 DB Dr Db Dz. pose proof (d_xq r z t r1 z1 R0 Dr Dz) as X. assert (W: is_derive (fun t => 1-2/3*B t) t (0-(0*B t+2/3*B1))) by (apply (dsub (fun _ => 1) (fun t => 2/3*B t)); [apply dcst|apply (dmul (fun _ => 2/3) B); [apply dcst|exact DB]]).
 unfold gamL. eapply dval. apply (dsub (fun t => z t*(439/500-4/25*(1-2/3*B t)+(19/100+17/100*(1-2/3*B t))*xq (r t) (z t))) (fun t => b t*(37/100*(1-2/3*B t)))).
 apply (dmul z (fun t => 439/500-4/25*(1-2/3*B t)+(19/100+17/100*(1-2/3*B t))*xq (r t) (z t))). exact Dz. apply (dadd (fun t => 439/500-4/25*(1-2/3*B t)) (fun t => (19/100+17/100*(1-2/3*B t))*xq (r t) (z t))). apply (dsub (fun _ => 439/500) (fun t => 4/25*(1-2/3*B t))). apply dcst. apply (dmul (fun _ => 4/25) (fun t => 1-2/3*B t)). apply dcst. exact W.
 apply (dmul (fun t => 19/100+17/100*(1-2/3*B t)) (fun t => xq (r t) (z t))). apply (dadd (fun _ => 19/100) (fun t => 17/100*(1-2/3*B t))). apply dcst. apply (dmul (fun _ => 17/100) (fun t => 1-2/3*B t)). apply dcst. exact W. exact X.
 apply (dmul b (fun t => 37/100*(1-2/3*B t))). exact Db. apply (dmul (fun _ => 37/100) (fun t => 1-2/3*B t)). apply dcst. exact W.
 cbv beta. unfold gamL1. ring. Qed.
Ltac nombres := repeat match goal with |- context [rrat ?n ?d] => unfold rrat end; unfold rent,rsc; repeat match goal with |- context [IZR (zz ?n)] => let q := eval vm_compute in (zz n) in change (IZR (zz n)) with (IZR q) end.
Theorem idL (p a Z w d s om : R) : 0<p -> 0<om -> p*p*(om*om) = 3/2*(1-w)-a*a ->
 let r := p*p in let b := a/p in let z := Z/p in let B := 3/2*(1-w) in let k := 3*w+d in let N := 2*s+15/2*k in
 let b1 := (k/2-r*(b*b+om*om))/(r*r) in let z1 := -(r*(z*z)+2*(r*(b*z))+N+k/2)/(r*r) in let B1 := b*k/r in
 let f := gaucheR w a Z 1 in
 r*Pq 1 om b z*Gq 1 0 r b z om N (gamL B r b z) (gamL1 B r b z B1 (2*b) b1 z1) = GL (fC f) (f1 f) (f0 f) w d s.
Proof. intros p0 o0 E. cbv zeta. pose proof (Rle_0_sqr Z) as z0. unfold Rsqr in z0. assert (pp: 0<p*p) by now apply Rmult_lt_0_compat. assert (Eo: om*om = (3/2*(1-w)-a*a)/(p*p)) by (apply Rmult_eq_reg_l with (p*p); [rewrite E; field; lra|lra]).
 assert (o2: 0<om*om) by now apply Rmult_lt_0_compat. assert (q0: 0<3/2*(1-w)-a*a) by (rewrite <- E; now apply Rmult_lt_0_compat). clear E. unfold Gq,Pq,gamL1,gamL,dxq,xq. rewrite Eo in *. unfold GL,gaucheR,gaucheG,bind. cbn [fC f1 f0]. nombres. field. repeat split; try lra.
 pose proof (Rle_0_sqr (Z+a)) as z1. unfold Rsqr in z1. lra. Qed.
