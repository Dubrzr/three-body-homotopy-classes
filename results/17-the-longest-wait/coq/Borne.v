(* L'horloge reste toujours strictement entre 0 et 3 pi/4 *)
From Coq Require Import Reals ZArith Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Champ Flot Bloc4 Gen5 Lien2 Aire Mono Ricc Croit Dyn1 Dyn2 Dyn3 Dyn4 Dyn6 Colle Bouts. Open Scope R_scope.
Definition J c := PI/2-atan c-c/(1+c*c).
Lemma d_at t : is_derive atan t (/(1+t*t)). Proof. apply is_derive_Reals. pose proof (derivable_pt_lim_atan t) as K. replace (1+t*t) with (1+t^2) by ring. exact K. Qed.
Lemma did t : is_derive (fun t:R => t) t 1. Proof. exact (is_derive_id (K:=R_AbsRing) t). Qed.
Lemma dq t : is_derive (fun t:R => t*t) t (1*t+t*1). Proof. exact (dmul (fun t => t) (fun t => t) t 1 1 (did t) (did t)). Qed.
Lemma dcub t : is_derive (fun t:R => t*t*t) t ((1*t+t*1)*t+t*t*1). Proof. exact (dmul (fun t => t*t) (fun t => t) t _ 1 (dq t) (did t)). Qed.
Lemma sq0 x : 0<=x*x. Proof. exact (Rle_0_sqr x). Qed.
Lemma atan_ge3 x : 0<=x -> x-x*x*x/3<=atan x.
Proof. intro H. assert (Q: atan 0-(0-0*0*0/3)<=atan x-(x-x*x*x/3)). { apply (mono (fun t => atan t-(t-t*t*t/3)) (fun t => /(1+t*t)-(1-t*t))). exact H. intros t _. apply (dsub atan (fun t => t-t*t*t/3)). apply d_at. eapply dval. apply (dsub (fun t => t) (fun t => t*t*t/3)). apply did. apply (ddiv (fun t => t*t*t)). apply dcub. field.
  intros t _. pose proof (c1p t) as P. apply (Rmult_le_reg_r (1+t*t)); auto. rewrite Rmult_0_l,Rmult_minus_distr_r,Rinv_l by lra. pose proof (sq0 (t*t)). lra. } rewrite atan_0 in Q. lra. Qed.
Lemma pi31 : 31/10<PI.
Proof. pose proof Machin_2_3 as M. pose proof (atan_ge3 (/2) ltac:(lra)). pose proof (atan_ge3 (/3) ltac:(lra)). lra. Qed.
Lemma atan_t1 c : 0<=c -> atan c<=PI/4+(c-1)/2.
Proof. intro H. assert (Z: PI/4+(1-1)/2-atan 1 = 0) by (rewrite atan_1; field). assert (D: forall t, is_derive (fun t => PI/4+(t-1)/2-atan t) t (1/2-/(1+t*t))). { intro t. apply (dsub (fun t => PI/4+(t-1)/2) atan). eapply dval. apply (dadd (fun _ => PI/4) (fun t => (t-1)/2)). apply dcst. apply (ddiv (fun t => t-1)). apply (dsub (fun t => t) (fun _ => 1)). apply did. apply dcst. field. apply d_at. }
 assert (S: forall t, /(1+t*t) = 1/2+(1-t*t)*/(2*(1+t*t))) by (intro t; pose proof (c1p t); field; lra). assert (I: forall t, 0</(2*(1+t*t))) by (intro t; pose proof (c1p t); apply Rinv_0_lt_compat; lra). destruct (Rle_dec c 1) as [L|L].
 - assert (Q: PI/4+(1-1)/2-atan 1<=PI/4+(c-1)/2-atan c). { apply (monoi (fun t => PI/4+(t-1)/2-atan t) (fun t => 1/2-/(1+t*t))); auto. intros t Ht. rewrite S. assert (0<=(1-t*t)*/(2*(1+t*t))) by (apply Rmult_le_pos; [nra|apply Rlt_le,I]). lra. } lra.
 - assert (Q: PI/4+(1-1)/2-atan 1<=PI/4+(c-1)/2-atan c). { apply (mono (fun t => PI/4+(t-1)/2-atan t) (fun t => 1/2-/(1+t*t))); auto. lra. intros t Ht. rewrite S. assert (0<=(t*t-1)*/(2*(1+t*t))) by (apply Rmult_le_pos; [nra|apply Rlt_le,I]). lra. } lra. Qed.
(* pour c >= 1 : J c >= 4/(3 c (2c^2+3)) *)
Lemma petit_x t : 0<=t<=1 -> 4*(t*t*t)/(3*(2+3*(t*t)))<=atan t-t/(1+t*t).
Proof. intro H. assert (Q: atan 0-0/(1+0*0)-4*(0*0*0)/(3*(2+3*(0*0)))<=atan t-t/(1+t*t)-4*(t*t*t)/(3*(2+3*(t*t)))).
 { apply (mono (fun x => atan x-x/(1+x*x)-4*(x*x*x)/(3*(2+3*(x*x)))) (fun x => 2*(x*x)/((1+x*x)*(1+x*x))-4*(x*x)*(2+x*x)/((2+3*(x*x))*(2+3*(x*x))))). lra.
   - intros x _. pose proof (sq0 x) as P. eapply dval. apply (dsub (fun x => atan x-x/(1+x*x)) (fun x => 4*(x*x*x)/(3*(2+3*(x*x))))).
     apply (dsub atan (fun x => x/(1+x*x))). apply d_at. apply (dmul (fun x => x) (fun x => /(1+x*x))). apply did. apply (dinv (fun x => 1+x*x)). apply (dadd (fun _ => 1) (fun x => x*x)). apply dcst. apply dq. lra.
     apply (dmul (fun x => 4*(x*x*x)) (fun x => /(3*(2+3*(x*x))))). apply (dmul (fun _ => 4) (fun x => x*x*x)). apply dcst. apply dcub. apply (dinv (fun x => 3*(2+3*(x*x)))). apply (dmul (fun _ => 3) (fun x => 2+3*(x*x))). apply dcst. apply (dadd (fun _ => 2) (fun x => 3*(x*x))). apply dcst. apply (dmul (fun _ => 3) (fun x => x*x)). apply dcst. apply dq. lra.
     cbv beta. field. split; lra.
   - intros x Hx. assert (s0: 0<=x*x<=1) by (split; [apply sq0|nra]). set (s := x*x) in *. clearbody s. replace (2*s/((1+s)*(1+s))-4*s*(2+s)/((2+3*s)*(2+3*s))) with (2*s*(s*(2+s*(1-2*s)))*/((1+s)*(1+s)*((2+3*s)*(2+3*s)))) by (field; split; lra). apply Rmult_le_pos. apply Rmult_le_pos; [lra|]. apply Rmult_le_pos; [lra|]. nra. apply Rlt_le,Rinv_0_lt_compat. repeat apply Rmult_lt_0_compat; lra. }
 rewrite atan_0 in Q. replace (0/(1+0*0)) with 0 in Q by field. replace (4*(0*0*0)/(3*(2+3*(0*0)))) with 0 in Q by field. lra. Qed.
Lemma J_loin c : 1<=c -> 4/(3*(c*(2*(c*c)+3)))<=J c.
Proof. intro H. assert (t0: 0</c) by (apply Rinv_0_lt_compat; lra). assert (t1: /c<=1) by (rewrite <- Rinv_1; apply Rinv_le_contravar; lra). pose proof (petit_x (/c) ltac:(lra)) as Q. assert (E: J c = atan (/c)-/c/(1+/c*/c)). { unfold J. rewrite (atan_inv c ltac:(lra)). pose proof (sq0 c). field. repeat split; nra. }
 rewrite E. eapply Rle_trans; [|exact Q]. right. pose proof (sq0 c). field. repeat split; nra. Qed.
Definition Kf c := 3/4*J c*(1+c*c).
Lemma Kf1 c : Kf c = 3/4*((PI/2-atan c)*(1+c*c)-c). Proof. unfold Kf,J. pose proof (c1p c). field. lra. Qed.
Lemma dec1 b c k : 0<=c<=b -> b<=2/5 -> k<=3/4*((31/20-b)*(1+b*b)-b) -> k<=3/4*((31/20-c)*(1+c*c)-c).
Proof. intros H B K. assert (Q: 0<=(b-c)*(2-31/20*(b+c)+(b*b+b*c+c*c))) by (apply Rmult_le_pos; nra). lra. Qed.
Lemma dec2 b c k : 0<=c<=b -> k<=3/4*((31/40+(1-b)/2)*(1+b*b)-b) -> k<=3/4*((31/40+(1-c)/2)*(1+c*c)-c).
Proof. intros H K. assert (Q: 0<=(b-c)*(3/2-51/40*(b+c)+1/2*(b*b+b*c+c*c))). { apply Rmult_le_pos. lra. pose proof (sq0 (b-c)). pose proof (sq0 (b+c-17/10)). lra. } lra. Qed.
Lemma K_ok c : 0<=c -> 0<Kf c /\ 654/1000<Kf c*Kf c+1617/1000*(c*Kf c).
Proof. intro H. pose proof (c1p c) as P. pose proof pi31 as p3. assert (G: forall k a, 0<k -> 0<=a<=c -> k<=Kf c -> 654/1000<k*k+1617/1000*(a*k) -> 0<Kf c /\ 654/1000<Kf c*Kf c+1617/1000*(c*Kf c)).
 { intros k a k0 a0 k1 k2. split. lra. assert (k*k<=Kf c*Kf c) by (apply Rmult_le_compat; lra). assert (a*k<=c*Kf c) by (apply Rmult_le_compat; lra). lra. }
 destruct (Rle_dec c (2/5)) as [A|A]; [|destruct (Rle_dec c (6/5)) as [B|B]].
 - assert (k1: 3/4*((31/20-c)*(1+c*c)-c)<=Kf c). { rewrite Kf1. destruct (atan_le c H) as [_ T]. assert ((31/20-c)*(1+c*c)<=(PI/2-atan c)*(1+c*c)) by (apply Rmult_le_compat_r; lra). lra. }
   destruct (Rle_dec c (1/4)) as [C|C]. apply (G (83/100) 0); try lra. apply Rle_trans with (2 := k1). apply (dec1 (1/4)); lra. apply (G (69/100) (1/4)); try lra. apply Rle_trans with (2 := k1). apply (dec1 (2/5)); lra.
 - apply Rnot_le_lt in A. assert (k1: 3/4*((31/40+(1-c)/2)*(1+c*c)-c)<=Kf c). { rewrite Kf1. pose proof (atan_t1 c H) as T. assert ((31/40+(1-c)/2)*(1+c*c)<=(PI/2-atan c)*(1+c*c)) by (apply Rmult_le_compat_r; lra). lra. }
   assert (S: forall a k, 2/5<=a<=c -> 0<k -> k<=3/4*((31/40+(1-c)/2)*(1+c*c)-c) -> 654/1000<k*k+1617/1000*(a*k) -> 0<Kf c /\ 654/1000<Kf c*Kf c+1617/1000*(c*Kf c)) by (intros a k Ha Hk K1 K2; apply (G k a); auto; lra).
   destruct (Rle_dec c (1/2)). apply (S (2/5) (585/1000)); try lra. apply (dec2 (1/2)); lra. destruct (Rle_dec c (6/10)). apply (S (1/2) (544/1000)); try lra. apply (dec2 (6/10)); lra. destruct (Rle_dec c (8/10)). apply (S (6/10) (476/1000)); try lra. apply (dec2 (8/10)); lra. destruct (Rle_dec c 1). apply (S (8/10) (412/1000)); try lra. apply (dec2 1); lra. destruct (Rle_dec c (11/10)). apply (S 1 (376/1000)); try lra. apply (dec2 (11/10)); lra. apply (S (11/10) (335/1000)); try lra. apply (dec2 (6/5)); lra.
 - apply Rnot_le_lt in B. assert (cc: 36/25<=c*c) by nra. assert (k1: (1+c*c)/(c*(2*(c*c)+3))<=Kf c). { unfold Kf. pose proof (J_loin c ltac:(lra)) as T. replace ((1+c*c)/(c*(2*(c*c)+3))) with (3/4*(4/(3*(c*(2*(c*c)+3))))*(1+c*c)) by (field; split; lra). apply Rmult_le_compat_r; lra. }
   assert (k0: 0<(1+c*c)/(c*(2*(c*c)+3))) by (apply Rdiv_lt_0_compat; [lra|apply Rmult_lt_0_compat; lra]). split. lra. assert (Q: 41/100<=c*Kf c). { apply Rle_trans with (c*((1+c*c)/(c*(2*(c*c)+3)))). 2: apply Rmult_le_compat_l; lra. replace (c*((1+c*c)/(c*(2*(c*c)+3)))) with ((1+c*c)/(2*(c*c)+3)) by (field; split; lra). apply (Rmult_le_reg_r (2*(c*c)+3)). lra. replace ((1+c*c)/(2*(c*c)+3)*(2*(c*c)+3)) with (1+c*c) by (field; lra). lra. }
   assert (0<Kf c*Kf c) by (apply Rmult_lt_0_compat; lra). lra. Qed.

(* le coeur algebrique : une forme quadratique definie positive *)
Lemma forme2 a1 a2 a3 x y : 0<a1 -> a2*a2<4*a1*a3 -> 0<y -> 0<a1*(x*x)-a2*(x*y)+a3*(y*y).
Proof. intros A D Y. apply (Rmult_lt_reg_l (4*a1)). lra. rewrite Rmult_0_r. replace (4*a1*(a1*(x*x)-a2*(x*y)+a3*(y*y))) with ((2*a1*x-a2*y)*(2*a1*x-a2*y)+(4*a1*a3-a2*a2)*(y*y)) by ring. pose proof (sq0 (2*a1*x-a2*y)). assert (0<(4*a1*a3-a2*a2)*(y*y)) by (apply Rmult_lt_0_compat; [lra|now apply Rmult_lt_0_compat]). lra. Qed.
Lemma coeur k c E A : 0<k -> 0<=c -> 654/1000<k*k+1617/1000*(c*k) -> 0<=E<=A -> E<=1078/1000 -> E*E<16/9*(k*k)+8/3*(c*k*A).
Proof. intros K C H EA E1. assert (ck: 0<=c*k) by (apply Rmult_le_pos; lra). assert (S1: 0<=E*(k*k+1617/1000*(c*k)-654/1000)) by (apply Rmult_le_pos; lra). assert (S2: 0<=(1078/1000-E)*(k*k)) by (apply Rmult_le_pos; [lra|apply Rlt_le; now apply Rmult_lt_0_compat]). assert (S3: 0<=c*k*(A-E)) by (apply Rmult_le_pos; lra). assert (S4: 0<=E*(1078/1000-E)) by (apply Rmult_le_pos; lra). assert (S5: 0<k*k) by (now apply Rmult_lt_0_compat).
 destruct (Req_dec E 0) as [Z|Z]. subst E. lra. assert (E0: 0<E) by lra. nra. Qed.
