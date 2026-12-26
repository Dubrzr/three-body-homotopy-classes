(* Les inegalites de forme : ce que prouve chaque boite *)
From Coq Require Import Reals ZArith Lra Lia Psatz Bool List. From Bignums Require Import BigZ. Require Import Aff Forme. Import ListNotations. Open Scope R_scope.
Notation RR x := (IZR (zz x)).
Lemma q0 : 0<q. Proof. unfold q. lra. Qed.
Lemma dq a : RR (a/Q)%bigZ<=RR a/q<RR (a/Q)%bigZ+1. Proof. rewrite <- Qq. apply bdz. rewrite Qq. exact q0. Qed.
Lemma mxy x y a b : x*q = a -> y*q = b -> a*b/q = x*y*q. Proof. intros <- <-. pose proof q0. field. lra. Qed.
Lemma ml_ok a b x y : 0<=RR a -> 0<=RR b -> RR a<=x*q -> RR b<=y*q -> RR (ml a b)<=x*y*q.
Proof. intros A B X Y. pose proof q0 as Q0. unfold ml. pose proof (dq (a*b)%bigZ) as [H _]. rewrite bmz in H. rewrite <- (mxy x y _ _ eq_refl eq_refl). apply Rle_trans with (1 := H). unfold Rdiv. apply Rmult_le_compat_r; [apply Rlt_le,Rinv_0_lt_compat; lra|]. apply Rmult_le_compat; auto. Qed.
Lemma mu_ok a b x y : 0<=x -> 0<=y -> x*q<=RR a -> y*q<=RR b -> x*y*q<=RR (mu a b).
Proof. intros A B X Y. pose proof q0 as Q0. unfold mu. pose proof (dq (a*b)%bigZ) as [_ H]. rewrite bmz in H. rewrite baz. change (RR 1%bigZ) with 1. rewrite <- (mxy x y _ _ eq_refl eq_refl). apply Rlt_le,Rle_lt_trans with (2 := H). unfold Rdiv. apply Rmult_le_compat_r; [apply Rlt_le,Rinv_0_lt_compat; lra|]. apply Rmult_le_compat; auto; apply Rmult_le_pos; lra. Qed.
Lemma lw_ok wl wh h w v : 0<=w -> RR wl<=w*q<=RR wh -> RR h<=v*q -> RR (lw wl wh h)<=w*v*q.
Proof. intros W [L H] V. pose proof q0 as Q0. rewrite <- (mxy w v _ _ eq_refl eq_refl). assert (Iq: 0<=/q) by (apply Rlt_le,Rinv_0_lt_compat; lra). assert (W1: 0<=w*q) by (apply Rmult_le_pos; lra). assert (T: (w*q)*RR h<=(w*q)*(v*q)) by (apply Rmult_le_compat_l; auto).
 unfold lw. destruct (0<=?h)%bigZ eqn:E.
 - apply leb_ok in E. change (RR 0%bigZ) with 0 in E. pose proof (dq (wl*h)%bigZ) as [K _]. rewrite bmz in K. apply Rle_trans with (1 := K). unfold Rdiv. apply Rmult_le_compat_r; auto. apply Rle_trans with (2 := T). now apply Rmult_le_compat_r.
 - assert (E2: RR h<=0). { rewrite BigZ.spec_leb in E. apply Z.leb_gt in E. apply IZR_lt in E. change (RR 0%bigZ) with 0 in E. lra. } pose proof (dq (wh*h)%bigZ) as [K _]. rewrite bmz in K. apply Rle_trans with (1 := K). unfold Rdiv. apply Rmult_le_compat_r; auto. apply Rle_trans with (2 := T). rewrite !(Rmult_comm _ (RR h)). now apply Rmult_le_compat_neg_l. Qed.
Lemma uw_ok wl wh h w v : 0<=w -> RR wl<=w*q<=RR wh -> v*q<=RR h -> w*v*q<=RR (uw wl wh h).
Proof. intros W [L H] V. pose proof q0 as Q0. rewrite <- (mxy w v _ _ eq_refl eq_refl). assert (Iq: 0<=/q) by (apply Rlt_le,Rinv_0_lt_compat; lra). assert (W1: 0<=w*q) by (apply Rmult_le_pos; lra). assert (T: (w*q)*(v*q)<=(w*q)*RR h) by (apply Rmult_le_compat_l; auto).
 unfold uw. destruct (0<=?h)%bigZ eqn:E; rewrite baz; change (RR 1%bigZ) with 1; apply Rlt_le.
 - apply leb_ok in E. change (RR 0%bigZ) with 0 in E. pose proof (dq (wh*h)%bigZ) as [_ K]. rewrite bmz in K. apply Rle_lt_trans with (2 := K). unfold Rdiv. apply Rmult_le_compat_r; auto. apply Rle_trans with (1 := T). now apply Rmult_le_compat_r.
 - assert (E2: RR h<=0). { rewrite BigZ.spec_leb in E. apply Z.leb_gt in E. apply IZR_lt in E. change (RR 0%bigZ) with 0 in E. lra. } pose proof (dq (wl*h)%bigZ) as [_ K]. rewrite bmz in K. apply Rle_lt_trans with (2 := K). unfold Rdiv. apply Rmult_le_compat_r; auto. apply Rle_trans with (1 := T). rewrite !(Rmult_comm _ (RR h)). now apply Rmult_le_compat_neg_l. Qed.
(* ce que l'on veut, pour un triplet de fonctions *)
Definition comb (f:R->R) t s1 s2 s3 := f s1+t*t*f s2+(1-t)*(1-t)*f s3.
Definition but (n:nat) e t s1 s2 s3 := match n with
 | O => 0<=comb (fun s => psiR s-1/3) t s1 s2 s3
 | 1%nat => 0<=comb (fun s => chiR s-122/25*psiR s) t s1 s2 s3
 | 2%nat => 0<=e*e*comb (fun s => chiR s-152/25*psiR s) t s1 s2 s3+57/200
 | _ => let V := 5/4+e*e*comb psiR t s1 s2 s3 in V*V*V<=3+e*e*comb chiR t s1 s2 s3 end.
Definition sg (pos:bool) := if pos then 1 else -1.
Definition Qf n pos e t := 0<=e -> 0<=t<=1/2 -> e*e*(1+t*t+(1-t)*(1-t))<=3/2 -> (pos = false -> 1/9<=1-e) -> forall s1 s2 s3, 0<s1 -> 0<s2 -> 0<s3 -> s1*s1 = 1+sg pos*e -> s2*s2 = 1-sg pos*(t*e) -> s3*s3 = 1-sg pos*((1-t)*e) -> but n e t s1 s2 s3.
Definition in2 (r:R) (b:b2) := RR (fst b)<=r*q<=RR (snd b).
Definition enc_ok (E:enc) s := (RR (pl E)<=psiR s*q<=RR (ph E)) /\ (RR (cl E)<=chiR s*q<=RR (ch E)).
Lemma sum3 (f:R->R) t s1 s2 s3 a b c w2l w2h w3l w3h : 0<=t<=1 -> RR w2l<=t*t*q<=RR w2h -> RR w3l<=(1-t)*(1-t)*q<=RR w3h -> RR a<=f s1*q -> RR b<=f s2*q -> RR c<=f s3*q -> RR (a+lw w2l w2h b+lw w3l w3h c)%bigZ<=comb f t s1 s2 s3*q.
Proof. intros T W2 W3 A B C. rewrite !baz. pose proof (lw_ok w2l w2h b (t*t) (f s2) ltac:(apply Rmult_le_pos; lra) W2 B). pose proof (lw_ok w3l w3h c ((1-t)*(1-t)) (f s3) ltac:(apply Rmult_le_pos; lra) W3 C). unfold comb. lra. Qed.
Lemma sum3u (f:R->R) t s1 s2 s3 a b c w2l w2h w3l w3h : 0<=t<=1 -> RR w2l<=t*t*q<=RR w2h -> RR w3l<=(1-t)*(1-t)*q<=RR w3h -> f s1*q<=RR a -> f s2*q<=RR b -> f s3*q<=RR c -> comb f t s1 s2 s3*q<=RR (a+uw w2l w2h b+uw w3l w3h c)%bigZ.
Proof. intros T W2 W3 A B C. rewrite !baz. pose proof (uw_ok w2l w2h b (t*t) (f s2) ltac:(apply Rmult_le_pos; lra) W2 B). pose proof (uw_ok w3l w3h c ((1-t)*(1-t)) (f s3) ltac:(apply Rmult_le_pos; lra) W3 C). unfold comb. lra. Qed.
Lemma divup k p (k0 v:R) : 0<k0 -> RR k = k0 -> v*q<=RR p -> k0/25*v*q<=RR (k*p/25+1)%bigZ.
Proof. intros K0 K P. pose proof (bdz (k*p)%bigZ 25%bigZ ltac:(change (RR 25%bigZ) with 25; lra)) as [_ H]. rewrite bmz,K in H. change (RR 25%bigZ) with 25 in H. rewrite baz. change (RR 1%bigZ) with 1. assert (k0*(v*q)<=k0*RR p) by (apply Rmult_le_compat_l; lra). lra. Qed.
Lemma fin_ok n e t s1 s2 s3 (el eh:big) (a b c:enc) w2l w2h w3l w3h : 0<=RR el -> RR el<=e*q<=RR eh -> 0<=t<=1 -> RR w2l<=t*t*q<=RR w2h -> RR w3l<=(1-t)*(1-t)*q<=RR w3h -> enc_ok a s1 -> enc_ok b s2 -> enc_ok c s3 -> 0<=e -> 0<=comb psiR t s1 s2 s3 -> 0<=comb chiR t s1 s2 s3 ->
 (match n with
 | O => 0<=?(pl a-21846)+lw w2l w2h (pl b-21846)+lw w3l w3h (pl c-21846)
 | 1%nat => let h := fun k => cl k-(122*ph k/25+1) in 0<=?h a+lw w2l w2h (h b)+lw w3l w3h (h c)
 | 2%nat => let h := fun k => cl k-(152*ph k/25+1) in let E := h a+lw w2l w2h (h b)+lw w3l w3h (h c) in if 0<=?E then true else 0<=?1000*(eh*eh)*E+285*(Q*Q*Q)
 | _ => let V := eh*eh*(ph a+uw w2l w2h (ph b)+uw w3l w3h (ph c))/(Q*Q)+1+81920 in let S := 3*Q+el*el*(cl a+lw w2l w2h (cl b)+lw w3l w3h (cl c))/(Q*Q) in V*V*V<=?S*(Q*Q)
 end)%bigZ = true -> but n e t s1 s2 s3.
Proof. intros e0 He T W2 W3 [A1 A2] [B1 B2] [C1 C2] ep cp cc H. pose proof q0 as Q0. assert (pq: forall x, 0<=x*q -> 0<=x) by (intros x X; apply (Rmult_le_reg_r q); lra). destruct n as [|[|[|n]]]; unfold but.
 - apply pq. apply leb_ok in H. change (RR 0%bigZ) with 0 in H. apply Rle_trans with (1 := H). apply (sum3 (fun s => psiR s-1/3)); auto; rewrite bsz; cbv beta; change (RR 21846%bigZ) with 21846; unfold q in *; lra.
 - cbv zeta in H. apply pq. apply leb_ok in H. change (RR 0%bigZ) with 0 in H. apply Rle_trans with (1 := H). apply (sum3 (fun s => chiR s-122/25*psiR s)); auto; rewrite bsz; cbv beta; [pose proof (divup 122%bigZ _ 122 _ ltac:(lra) eq_refl (proj2 A1))|pose proof (divup 122%bigZ _ 122 _ ltac:(lra) eq_refl (proj2 B1))|pose proof (divup 122%bigZ _ 122 _ ltac:(lra) eq_refl (proj2 C1))]; lra.
 - cbv zeta in H. set (E := (_+_+_)%bigZ) in H. assert (K: RR E<=comb (fun s => chiR s-152/25*psiR s) t s1 s2 s3*q). { apply (sum3 (fun s => chiR s-152/25*psiR s)); auto; rewrite bsz; cbv beta; [pose proof (divup 152%bigZ _ 152 _ ltac:(lra) eq_refl (proj2 A1))|pose proof (divup 152%bigZ _ 152 _ ltac:(lra) eq_refl (proj2 B1))|pose proof (divup 152%bigZ _ 152 _ ltac:(lra) eq_refl (proj2 C1))]; lra. }
   set (X := comb (fun s => chiR s-152/25*psiR s) t s1 s2 s3) in *. clearbody X E. assert (ee: 0<=e*e) by now apply Rmult_le_pos. destruct (0<=?E)%bigZ eqn:E1.
   + apply leb_ok in E1. change (RR 0%bigZ) with 0 in E1. assert (0<=X) by (apply pq; lra). assert (0<=e*e*X) by now apply Rmult_le_pos. lra.
   + assert (E2: RR E<=0). { rewrite BigZ.spec_leb in E1. apply Z.leb_gt in E1. apply IZR_lt in E1. change (RR 0%bigZ) with 0 in E1. lra. } apply leb_ok in H. rewrite baz,!bmz,Qq in H. change (RR 0%bigZ) with 0 in H. change (RR 1000%bigZ) with 1000 in H. change (RR 285%bigZ) with 285 in H.
     assert (S: (e*q)*(e*q)<=RR eh*RR eh) by (apply Rmult_le_compat; try lra; apply Rmult_le_pos; lra). assert (S2: RR eh*RR eh*RR E<=(e*q)*(e*q)*RR E) by (rewrite !(Rmult_comm _ (RR E)); now apply Rmult_le_compat_neg_l). assert (S3: (e*q)*(e*q)*RR E<=(e*q)*(e*q)*(X*q)) by (apply Rmult_le_compat_l; [apply Rle_0_sqr|auto]).
     assert (q3: 0<q*q*q) by (apply Rmult_lt_0_compat; auto; now apply Rmult_lt_0_compat). apply (Rmult_le_reg_r (q*q*q)); auto. replace ((e*e*X+57/200)*(q*q*q)) with ((e*q)*(e*q)*(X*q)+57/200*(q*q*q)) by ring. lra.
 - cbv zeta in H. set (P := (ph a+uw w2l w2h (ph b)+uw w3l w3h (ph c))%bigZ) in *. set (C := (cl a+lw w2l w2h (cl b)+lw w3l w3h (cl c))%bigZ) in *. assert (KP: comb psiR t s1 s2 s3*q<=RR P) by (apply sum3u; auto; lra). assert (KC: RR C<=comb chiR t s1 s2 s3*q) by (apply sum3; auto; lra).
   cbv zeta. set (X := comb psiR t s1 s2 s3) in *. set (Y := comb chiR t s1 s2 s3) in *. clearbody X Y P C. apply leb_ok in H. rewrite !bmz,!baz,!bmz,Qq in H. change (RR 1%bigZ) with 1 in H. change (RR 3%bigZ) with 3 in H. change (RR 81920%bigZ) with 81920 in H.
   assert (qq: 0<q*q) by now apply Rmult_lt_0_compat. pose proof (bdz (eh*eh*P)%bigZ (Q*Q)%bigZ ltac:(rewrite bmz,Qq; exact qq)) as [_ D1]. pose proof (bdz (el*el*C)%bigZ (Q*Q)%bigZ ltac:(rewrite bmz,Qq; exact qq)) as [D2 _]. rewrite !bmz,Qq in D1,D2. set (V := RR (eh*eh*P/(Q*Q))%bigZ) in *. set (Z := RR (el*el*C/(Q*Q))%bigZ) in *. clearbody V Z.
   assert (P0: 0<=RR P) by (apply Rle_trans with (2 := KP); apply Rmult_le_pos; lra). assert (E1: e*e*X*q<=RR eh*RR eh*RR P/(q*q)). { replace (e*e*X*q) with ((e*q)*(e*q)*(X*q)/(q*q)) by (field; lra). unfold Rdiv. apply Rmult_le_compat_r; [apply Rlt_le,Rinv_0_lt_compat; lra|]. assert (0<=e*q) by (apply Rmult_le_pos; lra). assert (0<=X*q) by (apply Rmult_le_pos; lra). apply Rmult_le_compat; auto. now apply Rmult_le_pos. apply Rmult_le_compat; lra. }
   assert (Vu: (5/4+e*e*X)*q<=V+1+81920) by (unfold q in *; lra). assert (E2: RR el*RR el*RR C/(q*q)<=e*e*Y*q). { replace (e*e*Y*q) with ((e*q)*(e*q)*(Y*q)/(q*q)) by (field; lra). unfold Rdiv. apply Rmult_le_compat_r; [apply Rlt_le,Rinv_0_lt_compat; lra|]. apply Rle_trans with (RR el*RR el*(Y*q)). apply Rmult_le_compat_l; [apply Rle_0_sqr|auto]. apply Rmult_le_compat_r. apply Rmult_le_pos; lra. apply Rmult_le_compat; lra. }
   assert (V0: 0<=(5/4+e*e*X)*q) by (apply Rmult_le_pos; [assert (0<=e*e*X) by (apply Rmult_le_pos; auto; now apply Rmult_le_pos); lra|lra]). set (v := (5/4+e*e*X)*q) in *. set (vb := V+1+81920) in *. assert (V3: v*v*v<=vb*vb*vb) by (apply Rmult_le_compat; auto; [now apply Rmult_le_pos|apply Rmult_le_compat; auto]).
   assert (q3: 0<q*q*q) by now apply Rmult_lt_0_compat. apply (Rmult_le_reg_r (q*q*q)); auto. replace ((5/4+e*e*X)*(5/4+e*e*X)*(5/4+e*e*X)*(q*q*q)) with (v*v*v) by (unfold v; ring). apply Rle_trans with (1 := V3). apply Rle_trans with (1 := H).
   replace ((3+e*e*Y)*(q*q*q)) with ((3*q+e*e*Y*q)*(q*q)) by ring. apply Rmult_le_compat_r; lra. Qed.
