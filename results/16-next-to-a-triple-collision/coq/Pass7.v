(* Question 7 : le long d'un mouvement donne, traversee du bloc puis du tube. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Ech Loc Bloc1 Bloc4 Bloc5 Bloc6 Bloc7 Trans Lien1 Tub7ok. Require Ham. Import ListNotations. Open Scope R_scope.
Definition TUBE7 := forall N1, InN N1 -> forall j, (j<3)%nat -> Rabs (yy N1 j) = s16 nRho -> Ev7 N1.
Definition EvM (M:R) (x:vec) := exists f A B T, depuis x f A B /\ 0<=T<B /\ (forall q u, (q<3)%nat -> 0<=u<=T -> Rabs (f u (2*q)%nat)<=M) /\ fin7 (f T).
Lemma EvM_Sl M l x : 0<l -> EvM M (Sl l x) -> EvM (M*/l) x.
Proof. intros l0 [f [A [B [T [D [HT [N G]]]]]]]. assert (P: 0</l^3) by (apply Rinv_0_lt_compat,pow_lt; auto). assert (L1: 0</l) by now apply Rinv_0_lt_compat.
 assert (c3: 0</(/l^3)) by now apply Rinv_0_lt_compat. pose (k := kS (/l)).
 assert (Dk: depuis (ph k (fun i => i) (Sl l x)) (fun t => ph k (fun i => i) (f (t//(/l)^3))) (/(/l)^3*A) (/(/l)^3*B)).
 { apply (ph_dep k (fun i => i) (/(/l)^3) (Sl l x 6%nat) (Sl l x 7%nat)); auto. apply Rinv_0_lt_compat,pow_lt,Rinv_0_lt_compat; auto. intros y _ _ i Hi. apply Fkap; auto. apply Rgt_not_eq,Rinv_0_lt_compat; auto. }
 assert (Q: 0</(/l)^3) by (apply Rinv_0_lt_compat,pow_lt,Rinv_0_lt_compat; auto).
 assert (V: forall u, 0<=u<=/(/l)^3*T -> 0<=u//(/l)^3<=T). { intros u Hu. split. apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; auto]. apply Rmult_le_reg_r with (/(/l)^3); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 exists (fun t => ph k (fun i => i) (f (t//(/l)^3))),(/(/l)^3*A),(/(/l)^3*B),(/(/l)^3*T). split; [|split; [|split]].
 - destruct Dk as [D1 [D2 [D3 D4]]]. split; [auto|split; [auto|split; [auto|]]]. intros i Hi. rewrite D4 by auto. unfold ph,k,kS,Sl. cas i 9%nat; try lia; field; lra.
 - split. apply Rmult_le_pos; lra. apply Rmult_lt_compat_l; lra.
 - intros q u Hq Hu. specialize (N q _ Hq (V u Hu)). unfold ph,k,kS. cas q 3%nat; try lia; cbn [Nat.mul Nat.add] in *; rewrite Rabs_mult,(Rabs_right (/l)),Rmult_comm by lra; apply Rmult_le_compat_r; lra.
 - apply (fin7_Sl l); auto. apply (fin7_ext (f T)); auto. intros i Hi. replace (/(/l)^3*T//(/l)^3) with T by (field; repeat split; try lra; apply Rgt_not_eq; auto; apply pow_lt; auto). unfold ph,k,kS,Sl. cas i 9%nat; try lia; field; lra. Qed.
Section P.
Hypothesis HT : TUBE7.
Lemma sort_tube y j : InB y -> (j<3)%nat -> Rabs (yy (Nm y) j) = s16 nRho -> EvM (64*mu_ y) y.
Proof. intros [m0 [I _]] Hj Y. pose proof (HT (Nm y) I j Hj Y) as [f [A [B [T [D [Ht [M G]]]]]]]. replace (64*mu_ y) with (64*/(/mu_ y)) by (rewrite Rinv_inv; ring). apply EvM_Sl. now apply Rinv_0_lt_compat. exists f,A,B,T. auto. Qed.
Theorem passage f A B t : solB f A B -> A<0 -> 0<=t<B -> InB (f 0) -> let M := 64*mu_ (f 0) in
 (forall q u, (q<3)%nat -> 0<=u<=t -> Rabs (f u (2*q)%nat)<=M) \/ exists T, 0<=T<=t /\ (forall q u, (q<3)%nat -> 0<=u<=T -> Rabs (f u (2*q)%nat)<=M) /\ fin7 (f T).
Proof. intros S A0 Ht I0 M. assert (B0: 0<B) by lra.
 assert (Bl: forall s, 0<=s<=t -> (forall u, 0<=u<=s -> InB (f u)) -> forall q u, (q<3)%nat -> 0<=u<=s -> Rabs (f u (2*q)%nat)<=M).
 { intros s Hs I q u Hq Hu. pose proof (I u Hu) as [mu0 [Iu _]]. pose proof (mu_dec f A B S A0 u ltac:(lra) (fun w Hw => I w ltac:(lra))) as Dm. pose proof (aa_b (Nm (f u)) q Iu Hq) as K. unfold Nm,Sl in K. assert (E: f u (2*q)%nat = mu_ (f u)*(/mu_ (f u)*f u (2*q)%nat)) by (field; lra).
   assert (K': 1/2<=/mu_ (f u)*f u (2*q)%nat<=3/2) by (cas q 3%nat; try lia; exact K). rewrite E,Rabs_mult,(Rabs_right (mu_ (f u))),(Rabs_right (/mu_ (f u)*_)) by lra. unfold M. nra. }
 destruct (sortie f A B S A0 B0 I0 t Ht) as [K|[s [Hs [K [j [Hj Y]]]]]]. left. intros q u Hq Hu. apply (Bl t); auto. lra.
 destruct (sort_tube (f s) j (K s ltac:(lra)) Hj Y) as [g [A' [B' [T [D [HT' [N G]]]]]]]. destruct D as [a0 [b0 [Sg G0]]].
 pose proof (mu_dec f A B S A0 s ltac:(lra) K) as Dm. pose proof (proj1 (K s ltac:(lra))) as ms.
 (* f(s+u) = g u *)
 set (a := Rmax A' (A-s)). set (b := Rmin B' (B-s)). assert (ab: a<0<b) by (unfold a,b; split; [apply Rmax_lub_lt; lra|apply Rmin_glb_lt; lra]).
 assert (E: forall u, a<u<b -> forall i, (i<9)%nat -> g u i = f (s+u) i).
 { apply (uniB g (fun u => f (s+u)) a b 0). apply (solB_inc g A' B'); auto. apply Rmax_l. apply Rmin_l.
   - pose proof (solB_dec f A B (-s) S) as K1. apply (solB_inc _ (A+-s) (B+-s)). apply Rmax_r. apply Rmin_r. intros u Hu i Hi. specialize (K1 u Hu i Hi). cbv beta in K1. eapply is_derive_ext; [|replace (s+u) with (u- -s) by ring; exact K1]. intro w. cbv beta. f_equal. ring.
   - lra. - intros i Hi. rewrite Rplus_0_r. now apply G0. }
 destruct (Rle_dec (s+T) t) as [L|L].
 - right. exists (s+T). split. lra. split.
   + intros q u Hq Hu. destruct (Rle_dec u s). apply (Bl s); auto; lra. replace u with (s+(u-s)) by ring. rewrite <- E. 2:{ unfold a,b in *. split. apply Rle_lt_trans with 0; lra. apply Rmin_glb_lt; lra. } 2:lia. eapply Rle_trans; [apply N; auto; lra|]. unfold M. lra.
   + apply (fin7_ext (g T)); auto. intros i Hi. apply E; auto. unfold b. split. lra. apply Rmin_glb_lt; lra.
 - left. intros q u Hq Hu. destruct (Rle_dec u s). apply (Bl s); auto; lra. replace u with (s+(u-s)) by ring. rewrite <- E. 2:{ unfold a,b in *. split. apply Rle_lt_trans with 0; lra. apply Rmin_glb_lt; lra. } 2:lia. eapply Rle_trans; [apply N; auto; lra|]. unfold M. lra. Qed.
End P.
