(* Les inegalites de forme, valables pour tous les triangles : le calcul par boites *)
From Coq Require Import Reals ZArith Lra Lia Psatz Bool List. From Bignums Require Import BigZ. Require Import Aff. Import ListNotations. Open Scope R_scope.
Section Code. Local Open Scope bigZ_scope.
Definition Q := 65536.
Definition rac x := BigZ.sqrt ((Q+x)*Q).
Definition fpsi s := ((s+2*Q)*(Q*Q*Q))/(2*s*((s+Q)*(s+Q))).
Definition fchi s := let s2 := s*s in let s3 := s2*s in ((3*s3+6*s2*Q+4*s*(Q*Q)+2*(Q*Q*Q))*(Q*Q*Q))/(2*s3*((s+Q)*(s+Q))).
Record enc := mkE { pl:big; ph:big; cl:big; ch:big }.
Definition ev xl xh := let sl := rac xl in let sh := rac xh+1 in mkE (fpsi sh) (fpsi sl+1) (fchi sh) (fchi sl+1).
Definition ml a b := a*b/Q. Definition mu a b := a*b/Q+1.
Definition lw wl wh h := if 0<=?h then wl*h/Q else wh*h/Q. Definition uw wl wh h := if 0<=?h then wh*h/Q+1 else wl*h/Q+1.
Definition b2 := (big*big)%type.
Definition essai (q:nat) (pos:bool) (e t:b2) : bool := let el := fst e in let eh := snd e in let tl := fst t in let th := snd t in
 if (0<=?el)&&(0<=?tl)&&(2*th<=?Q) then
 if 3*(Q*Q*(Q*Q))<?2*(el*el)*(Q*Q+th*th+(Q-th)*(Q-th)) then true else if (if pos then false else 9*(Q-el)<?Q) then true else
 let xh := if pos then ml tl el else mu th eh in let xl := if pos then mu th eh else ml tl el in let yh := if pos then ml (Q-th) el else mu (Q-tl) eh in let yl := if pos then mu (Q-tl) eh else ml (Q-th) el in
 if (if pos then (yl<?Q)&&(xl<?Q) else eh<?Q) then
 let a := if pos then ev el eh else ev (-eh) (-el) in let b := if pos then ev (-xl) (-xh) else ev xl xh in let c := if pos then ev (-yl) (-yh) else ev yl yh in
 let w2l := ml tl tl in let w2h := mu th th in let w3l := ml (Q-th) (Q-th) in let w3h := mu (Q-tl) (Q-tl) in
 match q with
 | O => 0<=?(pl a-21846)+lw w2l w2h (pl b-21846)+lw w3l w3h (pl c-21846)
 | 1%nat => let h := fun k => cl k-(122*ph k/25+1) in 0<=?h a+lw w2l w2h (h b)+lw w3l w3h (h c)
 | 2%nat => let h := fun k => cl k-(152*ph k/25+1) in let E := h a+lw w2l w2h (h b)+lw w3l w3h (h c) in if 0<=?E then true else 0<=?1000*(eh*eh)*E+285*(Q*Q*Q)
 | _ => let V := eh*eh*(ph a+uw w2l w2h (ph b)+uw w3l w3h (ph c))/(Q*Q)+1+81920 in let S := 3*Q+el*el*(cl a+lw w2l w2h (cl b)+lw w3l w3h (cl c))/(Q*Q) in V*V*V<=?S*(Q*Q)
 end else false else false.
Fixpoint go2 (n:nat) (t:b2->b2->bool) (x y:b2) : bool := if t x y then true else match n with O => false | S n =>
 if 5*Q*(snd y-fst y)*(Q+10*snd x)<=?100*(Q*Q)*(snd x-fst x) then let m := BigZ.shiftr (fst x+snd x) 1 in if go2 n t (fst x,m) y then go2 n t (m,snd x) y else false
 else let m := BigZ.shiftr (fst y+snd y) 1 in if go2 n t x (fst y,m) then go2 n t x (m,snd y) else false end.
Definition E1 : b2 := (0,65536). Definition T1 : b2 := (0,32768).
Definition fini q pos := go2 60 (essai q pos) E1 T1.
End Code.
Definition psiR s := (s+2)/(2*s*((s+1)*(s+1))). Definition chiR s := (3/2*(s*s*s)+3*(s*s)+2*s+1)/(s*s*s*((s+1)*(s+1))).
Lemma psi_x s : 0<s -> /s-1+(s*s-1)/2 = (s*s-1)*(s*s-1)*psiR s. Proof. intro H. unfold psiR. field. split; lra. Qed.
Lemma chi_x s : 0<s -> /s*/s*/s-1+3/2*(s*s-1) = (s*s-1)*(s*s-1)*chiR s. Proof. intro H. unfold chiR. field. split; lra. Qed.
Lemma inv_le a b : 0<a -> a<=b -> /b<=/a. Proof. intros. now apply Rinv_le_contravar. Qed.
Lemma psi_d s t : 0<s -> s<=t -> psiR t<=psiR s.
Proof. intros S T. assert (E: forall x, 0<x -> psiR x = /(2*x*(x+1))+/(2*x*((x+1)*(x+1)))) by (intros x X; unfold psiR; field; split; lra). rewrite !E by lra. assert (A: 0<2*s*(s+1)) by (repeat apply Rmult_lt_0_compat; lra). assert (B: 2*s*(s+1)<=2*t*(t+1)) by (apply Rmult_le_compat; lra).
 assert (q0: 0<(s+1)*(s+1)) by (apply Rmult_lt_0_compat; lra). assert (q1: (s+1)*(s+1)<=(t+1)*(t+1)) by (apply Rmult_le_compat; lra).
 apply Rplus_le_compat; apply inv_le; auto. apply Rmult_lt_0_compat; lra. apply Rmult_le_compat; lra. Qed.
Lemma chi_d s t : 0<s -> s<=t -> chiR t<=chiR s.
Proof. intros S T. assert (E: forall x, 0<x -> chiR x = 3/2*/((x+1)*(x+1))+3*/(x*((x+1)*(x+1)))+2*/(x*x*((x+1)*(x+1)))+/(x*x*x*((x+1)*(x+1)))) by (intros x X; unfold chiR; field; split; lra). rewrite !E by lra.
 assert (q0: 0<(s+1)*(s+1)) by (apply Rmult_lt_0_compat; lra). assert (q1: (s+1)*(s+1)<=(t+1)*(t+1)) by (apply Rmult_le_compat; lra). assert (s2: 0<s*s) by (apply Rmult_lt_0_compat; lra). assert (t2: s*s<=t*t) by (apply Rmult_le_compat; lra). assert (s3: 0<s*s*s) by (apply Rmult_lt_0_compat; lra). assert (t3: s*s*s<=t*t*t) by (apply Rmult_le_compat; lra).
 assert (I: forall a b, 0<a -> a<=b -> /(b*((t+1)*(t+1)))<=/(a*((s+1)*(s+1)))) by (intros a b A B; apply inv_le; [now apply Rmult_lt_0_compat|apply Rmult_le_compat; lra]).
 pose proof (inv_le _ _ q0 q1). pose proof (I s t S T). pose proof (I _ _ s2 t2). pose proof (I _ _ s3 t3). lra. Qed.
(* ---- encadrements *)
Definition q := 65536. Notation RR x := (IZR (zz x)).
Lemma bmz a b : RR (a*b)%bigZ = RR a*RR b. Proof. now rewrite BigZ.spec_mul,mult_IZR. Qed.
Lemma baz a b : RR (a+b)%bigZ = RR a+RR b. Proof. now rewrite BigZ.spec_add,plus_IZR. Qed.
Lemma bsz a b : RR (a-b)%bigZ = RR a-RR b. Proof. now rewrite BigZ.spec_sub,minus_IZR. Qed.
Lemma boz a : RR (-a)%bigZ = -RR a. Proof. now rewrite BigZ.spec_opp,opp_IZR. Qed.
Lemma Qq : RR Q = q. Proof. reflexivity. Qed.
Lemma bdz a b : 0<RR b -> RR (a/b)%bigZ<=RR a/RR b<RR (a/b)%bigZ+1.
Proof. intro H. rewrite BigZ.spec_div. apply dv. now apply lt_IZR. Qed.
Ltac cst := repeat match goal with |- context [RR ?n] => match n with | 0%bigZ => change (RR n) with 0 | 1%bigZ => change (RR n) with 1 | 2%bigZ => change (RR n) with 2 | 3%bigZ => change (RR n) with 3 | 4%bigZ => change (RR n) with 4 | 6%bigZ => change (RR n) with 6 end end.
Lemma rac_ok (xl xh:big) x s : 0<q+RR xl -> RR xl<=x*q<=RR xh -> 0<s -> s*s = 1+x -> 0<RR (rac xl) /\ RR (rac xl)<=s*q /\ s*q<=RR (rac xh+1)%bigZ.
Proof. intros H0 [H1 H2] S E. assert (G: forall y, 0<q+RR y -> 0<RR (rac y) /\ RR (rac y)*RR (rac y)<=(q+RR y)*q /\ (q+RR y)*q<(RR (rac y)+1)*(RR (rac y)+1)).
 { intros y Y. unfold rac. rewrite BigZ.spec_sqrt. set (n := zz ((Q+y)*Q)%bigZ). assert (En: IZR n = (q+RR y)*q) by (unfold n; now rewrite bmz,baz,Qq). assert (n1: (1<=n)%Z). { assert (0<n)%Z; [|lia]. apply lt_IZR. rewrite En. apply Rmult_lt_0_compat; [auto|unfold q; lra]. }
   destruct (Z.sqrt_spec n ltac:(lia)) as [A B]. assert (P: (0<Z.sqrt n)%Z) by (apply Z.sqrt_pos; lia). split. now apply IZR_lt. rewrite <- En. split. rewrite <- mult_IZR. now apply IZR_le. replace 1 with (IZR 1) by reflexivity. rewrite <- plus_IZR,<- mult_IZR. apply IZR_lt. exact B. }
 destruct (G xl H0) as [a1 [a2 _]]. destruct (G xh ltac:(lra)) as [b1 [_ b3]]. split; auto. assert (sq: (s*q)*(s*q) = (q+x*q)*q) by (replace (s*q*(s*q)) with (s*s*(q*q)) by ring; rewrite E; ring). assert (q0: 0<q) by (unfold q; lra). assert (S0: 0<s*q) by now apply Rmult_lt_0_compat.
 assert (K1: (q+RR xl)*q<=(s*q)*(s*q)) by (rewrite sq; apply Rmult_le_compat_r; lra). assert (K2: (s*q)*(s*q)<=(q+RR xh)*q) by (rewrite sq; apply Rmult_le_compat_r; lra). split.
 - apply Rnot_lt_le. intro L. assert ((s*q)*(s*q)<RR (rac xl)*RR (rac xl)) by (apply Rmult_le_0_lt_compat; lra). lra.
 - rewrite baz. cst. apply Rnot_lt_le. intro L. assert ((RR (rac xh)+1)*(RR (rac xh)+1)<(s*q)*(s*q)) by (apply Rmult_le_0_lt_compat; lra). lra. Qed.
Lemma fpsi_ok s : 0<RR s -> RR (fpsi s)<=psiR (RR s/q)*q<RR (fpsi s)+1.
Proof. intro S. assert (q0: 0<q) by (unfold q; lra). unfold fpsi. set (d := (2*s*((s+Q)*(s+Q)))%bigZ). assert (Ed: RR d = 2*RR s*((RR s+q)*(RR s+q))) by (unfold d; rewrite !bmz,!baz,Qq; cst; ring). assert (D: 0<RR d) by (rewrite Ed; apply Rmult_lt_0_compat; [lra|apply Rmult_lt_0_compat; lra]).
 pose proof (bdz ((s+2*Q)*(Q*Q*Q))%bigZ d D) as B. rewrite Ed,!bmz,!baz,!bmz,Qq in B. change (RR 2%bigZ) with 2 in B. replace (psiR (RR s/q)*q) with ((RR s+2*q)*(q*q*q)/(2*RR s*((RR s+q)*(RR s+q)))). exact B. unfold psiR. field. repeat split; lra. Qed.
Lemma fchi_ok s : 0<RR s -> RR (fchi s)<=chiR (RR s/q)*q<RR (fchi s)+1.
Proof. intro S. assert (q0: 0<q) by (unfold q; lra). unfold fchi. cbv zeta. set (d := (2*(s*s*s)*((s+Q)*(s+Q)))%bigZ). assert (Ed: RR d = 2*(RR s*RR s*RR s)*((RR s+q)*(RR s+q))) by (unfold d; rewrite !bmz,!baz,Qq; cst; ring).
 assert (D: 0<RR d) by (rewrite Ed; apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [lra|apply Rmult_lt_0_compat; [now apply Rmult_lt_0_compat|auto]]|apply Rmult_lt_0_compat; lra]).
 pose proof (bdz ((3*(s*s*s)+6*(s*s)*Q+4*s*(Q*Q)+2*(Q*Q*Q))*(Q*Q*Q))%bigZ d D) as B. rewrite Ed,!bmz,!baz,!bmz,Qq in B. change (RR 2%bigZ) with 2 in B. change (RR 3%bigZ) with 3 in B. change (RR 4%bigZ) with 4 in B. change (RR 6%bigZ) with 6 in B.
 replace (chiR (RR s/q)*q) with ((3*(RR s*RR s*RR s)+6*(RR s*RR s)*q+4*RR s*(q*q)+2*(q*q*q))*(q*q*q)/(2*(RR s*RR s*RR s)*((RR s+q)*(RR s+q)))). exact B. unfold chiR. field. repeat split; lra. Qed.
Lemma ev_ok (xl xh:big) x s : 0<q+RR xl -> RR xl<=x*q<=RR xh -> 0<s -> s*s = 1+x -> let e := ev xl xh in (RR (pl e)<=psiR s*q<=RR (ph e)) /\ (RR (cl e)<=chiR s*q<=RR (ch e)).
Proof. intros H0 H1 S E. cbv zeta. unfold ev. cbn [pl ph cl ch]. destruct (rac_ok xl xh x s H0 H1 S E) as [a [b c]]. assert (q0: 0<q) by (unfold q; lra). set (sl := rac xl) in *. set (sh := (rac xh+1)%bigZ) in *. clearbody sl sh. assert (sh0: 0<RR sh) by (assert (0<s*q) by (now apply Rmult_lt_0_compat); lra).
 assert (l1: RR sl/q<=s) by (apply (Rmult_le_reg_r q); auto; unfold Rdiv; rewrite Rmult_assoc,Rinv_l by lra; lra). assert (l2: s<=RR sh/q) by (apply (Rmult_le_reg_r q); auto; unfold Rdiv; rewrite Rmult_assoc,Rinv_l by lra; lra). assert (l0: 0<RR sl/q) by now apply Rdiv_lt_0_compat.
 pose proof (psi_d _ _ l0 l1) as p1. pose proof (psi_d _ _ S l2) as p2. pose proof (chi_d _ _ l0 l1) as p3. pose proof (chi_d _ _ S l2) as p4. apply (Rmult_le_compat_r q) in p1,p2,p3,p4; try lra. pose proof (fpsi_ok sl a). pose proof (fpsi_ok sh sh0). pose proof (fchi_ok sl a). pose proof (fchi_ok sh sh0). rewrite !baz. change (RR 1%bigZ) with 1. repeat split; lra. Qed.
