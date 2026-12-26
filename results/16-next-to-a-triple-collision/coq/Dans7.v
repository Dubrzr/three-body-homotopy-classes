(* Question 7 : un etat tres proche du point de Lagrange est dans le bloc mince. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Ech Loc Locok1 Bloc1 Bloc4 Bloc7 Lien1 Pres Atteint Entree. Require Ham. Import ListNotations. Open Scope R_scope.
Definition e7 := 1/300000.
Lemma prod_k a b k : Rabs a<=k -> Rabs b<=k -> Rabs (a*b)<=k*k. Proof. intros A B. rewrite Rabs_mult. apply Rmult_le_compat; auto using Rabs_pos. Qed.
Lemma Kx_Fs s x : signes s -> Kx (Fs s x) = Kx x.
Proof. intro H. rewrite !Kx_Kix,(Kix_Fs s x H). destruct (R_Fs s x H) as [E1 [E2 E3]]. rewrite E1,E2,E3. reflexivity. Qed.
Lemma quasi_InB x s mu b0 : quasi e7 x s mu b0 -> x 6%nat = 1 -> x 7%nat = 1 -> Kx x = 0 -> 0<=x 8%nat -> 4*(x 8%nat*(mu*mu))<=s16 nE1 -> InB (Fs s x) /\ mu_ (Fs s x)<=2*mu.
Proof. intros [Hs [m0 [Hb H]]] x6 x7 K0 H8 E8. destruct (H 0%nat ltac:(lia)) as [A0 B0]. destruct (H 1%nat ltac:(lia)) as [A1 B1]. destruct (H 2%nat ltac:(lia)) as [A2 B2]. cbn [Nat.mul Nat.add] in *. set (z := Fs s x) in *.
 assert (Z0: z 0%nat = s 0%nat*x 0%nat) by reflexivity. assert (Z1: z 1%nat = s 0%nat*x 1%nat) by reflexivity. assert (Z2: z 2%nat = s 1%nat*x 2%nat) by reflexivity. assert (Z3: z 3%nat = s 1%nat*x 3%nat) by reflexivity. assert (Z4: z 4%nat = s 2%nat*x 4%nat) by reflexivity. assert (Z5: z 5%nat = s 2%nat*x 5%nat) by reflexivity. assert (Z6: z 6%nat = 1) by exact x6. assert (Z7: z 7%nat = 1) by exact x7. assert (Z8: z 8%nat = x 8%nat) by reflexivity.
 rewrite <- Z0 in A0. rewrite <- Z1 in B0. rewrite <- Z2 in A1. rewrite <- Z3 in B1. rewrite <- Z4 in A2. rewrite <- Z5 in B2. apply Rabs_le_between in A0,A1,A2,B0,B1,B2. unfold e7 in *.
 set (M := mu_ z). assert (EM: M = (z 0%nat+z 2%nat+z 4%nat)/3) by reflexivity. assert (HM: -(1/300000*mu)<=M-mu<=1/300000*mu) by lra. assert (M0: 0<M) by lra. assert (M2: M<=2*mu) by lra.
 set (n := Nm z). assert (N0: forall i, n i = Sl (/M) z i) by reflexivity.
 assert (Ua: forall j, (j<3)%nat -> Rabs (uu n j)<=1/100000). { intros j Hj. unfold uu. rewrite N0. assert (Q: forall a, -(1/300000*mu)<=a-mu<=1/300000*mu -> Rabs (/M*a-1)<=1/100000). { intros a Ha. replace (/M*a-1) with ((a-M)/M) by (field; lra). unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/M)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). apply Rmult_le_reg_r with M; auto. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. apply Rabs_le. split; lra. }
   cas j 3%nat; try lia; cbn [Nat.mul Nat.add Sl]; apply Q; lra. }
 assert (Eb: bb n = (z 1%nat+z 3%nat+z 5%nat)/3) by reflexivity. assert (Ob: forall j, (j<3)%nat -> Rabs (ob n j)<=1/100000). { intros j Hj. unfold ob. rewrite Eb,N0. cas j 3%nat; try lia; cbn [Nat.mul Nat.add Sl]; apply Rabs_le; split; lra. }
 set (k := 1/50000). assert (Yk: forall j, (j<3)%nat -> Rabs (yy n j)<=k). { intros j Hj. pose proof (Ua j Hj) as U. pose proof (Ob j Hj) as O. apply Rabs_le_between in U,O. unfold yy,rq,qK,qOm,k. cbn [fst snd]. apply Rabs_le. split; lra. }
 assert (Zk: forall j, (j<3)%nat -> Rabs (zc n j)<=5/1000000). { intros j Hj. pose proof (Ua j Hj) as U. pose proof (Ob j Hj) as O. apply Rabs_le_between in U,O. unfold zc,rq,qK,qOp. cbn [fst snd]. apply Rabs_le. split; lra. }
 assert (Zk': forall j, (j<3)%nat -> Rabs (zc n j)<=k) by (intros j Hj; eapply Rle_trans; [apply Zk; auto|unfold k; lra]).
 assert (E8': n 8%nat = x 8%nat*(M*M)). { rewrite N0. cbn [Sl]. rewrite Z8. field. lra. } assert (Hn8: 0<=n 8%nat<=s16 nE1). { rewrite E8'. split. apply Rmult_le_pos; nra. apply Rle_trans with (4*(x 8%nat*(mu*mu))); auto. replace (4*(x 8%nat*(mu*mu))) with (x 8%nat*(2*mu*(2*mu))) by ring. apply Rmult_le_compat_l; auto. apply Rmult_le_compat; lra. }
 assert (S1: s16 nE1<=1/65536) by (unfold s16,nE1; lra).
 assert (P: forall p q, (forall j, (j<3)%nat -> Rabs (p j)<=k) -> (forall j, (j<3)%nat -> Rabs (q j)<=k) -> Rabs (p3 p q)<=2*(k*k) /\ Rabs (pd p q)<=2*(k*k)).
 { intros p q Hp Hq. pose proof (prod_k _ _ k (Hp 0%nat ltac:(lia)) (Hq 0%nat ltac:(lia))) as R0. pose proof (prod_k _ _ k (Hp 1%nat ltac:(lia)) (Hq 1%nat ltac:(lia))) as R1. pose proof (prod_k _ _ k (Hp 2%nat ltac:(lia)) (Hq 2%nat ltac:(lia))) as R2. apply Rabs_le_between in R0,R1,R2. unfold p3,mo3,pd. split; apply Rabs_le; split; lra. }
 destruct (P _ _ Yk Yk) as [q1 q2]. destruct (P _ _ Yk Zk') as [q3 q4]. destruct (P _ _ Zk' Zk') as [q5 q6]. pose proof (Yk 0%nat ltac:(lia)) as y0. pose proof (Yk 1%nat ltac:(lia)) as y1. pose proof (Yk 2%nat ltac:(lia)) as y2. pose proof (Zk 0%nat ltac:(lia)) as z0. pose proof (Zk 1%nat ltac:(lia)) as z1. pose proof (Zk 2%nat ltac:(lia)) as z2.
 assert (E1: Rabs (n 8%nat*c3_ (yy n))<=2*k). { rewrite Rabs_mult,(Rabs_right (n 8%nat)) by lra. unfold c3_. pose proof (Rabs_pos (yy n 2)). apply Rle_trans with (1*k). apply Rmult_le_compat; lra. unfold k. lra. }
 assert (E1b: Rabs (n 8%nat*c3_ (yy n))<=1/65536*k). { rewrite Rabs_mult,(Rabs_right (n 8%nat)) by lra. unfold c3_. pose proof (Rabs_pos (yy n 2)). apply Rmult_le_compat; lra. }
 assert (E2: Rabs (n 8%nat*cd_ (yy n))<=1/65536*(2*k)). { rewrite Rabs_mult,(Rabs_right (n 8%nat)) by lra. pose proof (Rabs_pos (cd_ (yy n))). apply Rmult_le_compat; try lra. unfold cd_. apply Rabs_le_between in y0,y1. apply Rabs_le. split; lra. }
 apply Rabs_le_between in q1,q2,q3,q4,q5,q6,E1b,E2,z0,z1,z2.
 assert (W3: Rabs (zr3 n)<=s16 nZs). { unfold zr3,redr. unfold c3_ at 1. set (g1 := p3 (yy n) (yy n)) in *. set (g2 := p3 (yy n) (zc n)) in *. set (g3 := p3 (zc n) (zc n)) in *. set (g4 := n 8%nat*c3_ (yy n)) in *. unfold rq,qNA,qNB,qNC,qND,s16,nZs,k in *. cbn [fst snd]. apply Rabs_le. split; lra. }
 assert (Wd: Rabs (zrd n)<=s16 nZd). { unfold zrd,redr. unfold cd_ at 1. set (g1 := pd (yy n) (yy n)) in *. set (g2 := pd (yy n) (zc n)) in *. set (g3 := pd (zc n) (zc n)) in *. set (g4 := n 8%nat*cd_ (yy n)) in *. unfold rq,qNA,qNB,qNC,qND,s16,nZd,k in *. cbn [fst snd]. apply Rabs_le. split; lra. }
 split; [|exact M2]. split; [exact M0|]. fold n. split; [|exact W3]. constructor; auto.
 - change (/M*z 0%nat+/M*z 2%nat+/M*z 4%nat = 3). assert (S3: z 0%nat+z 2%nat+z 4%nat = 3*M) by lra. transitivity (/M*(z 0%nat+z 2%nat+z 4%nat)); [ring|rewrite S3; field; lra].
 - intros j Hj. eapply Rle_trans; [apply Yk; auto|]. unfold k,s16,nRho. lra.
 - eapply Rle_trans; [apply Zk; lia|]. unfold s16,nZm. lra.
 - rewrite Eb. unfold rq,qBe. cbn [fst snd]. apply Rabs_le. split; lra.
 - unfold n,Nm. rewrite Kx_Sl by (apply Rgt_not_eq,Rinv_0_lt_compat; auto). unfold z. rewrite Kx_Fs,K0 by auto. ring. Qed.
