(* The longest wait between two alignments of three equal masses, with zero angular momentum.
   The definitions (motion, newton, aligned, no_spin, wait) are in Statement8.v. *)
From Coq Require Import Reals Lra Classical. From Coquelicot Require Import Coquelicot. Require Import Statement8. Require Relie Lagrange. Open Scope R_scope.
(* 1. Without a collision and without an alignment, a motion of energy -h cannot last longer than  wait h = 3 pi / (sqrt 2 . h^(3/2)). *)
Theorem longest_wait : forall m A B h, 0<h -> no_spin m A B h -> (forall t, A<t<B -> ~aligned m t) -> B-A<=wait h.
Proof. intros m A B h h0 H Z. apply Rnot_lt_le. intro K. set (e := (B-A-wait h)/3). assert (e0: 0<e) by (unfold e; lra). pose proof (Relie.w0 h h0) as W. pose proof (Relie.wait_closed m A B h h0 H (A+e) (B-e) ltac:(lra) ltac:(unfold e in *; lra) ltac:(lra) ltac:(intros t Ht; apply Z; lra)). unfold e in *. lra. Qed.
(* 2. This bound is the best possible, for every energy: Lagrange's equilateral triangle, from collapse to collapse, lasts exactly  wait h  and is never aligned. *)
Theorem longest_wait_is_attained : forall h, 0<h -> exists m, no_spin m (-(wait h/2)) (wait h/2) h /\ at_rest m 0 /\ forall t, -(wait h/2)<t<wait h/2 -> ~aligned m t.
Proof. intros h h0. exists (Lagrange.lagrange h). split. now apply Lagrange.lag_spin. split. now apply Lagrange.lag_rest. intros t Ht. now apply (Lagrange.lag_aligned h h0). Qed.
(* 3. So, as long as there is no collision, every interval of length  wait h  contains an alignment. *)
Theorem every_interval : forall m A B h, 0<h -> no_spin m A B h -> forall a, A<a -> a+wait h<B -> exists t, a<=t<=a+wait h /\ aligned m t.
Proof. intros m A B h h0 H a Ha Hb. pose proof (Relie.w0 h h0) as W. apply NNPP. intro N. pose proof (Relie.wait_closed m A B h h0 H a (a+wait h) Ha ltac:(lra) Hb ltac:(intros t Ht K; apply N; now exists t)). lra. Qed.
(* 4. Between two consecutive alignments the wait is strictly shorter. *)
Theorem between_two_alignments : forall m A B h, 0<h -> no_spin m A B h -> forall a b, A<a -> a<b -> b<B -> aligned m a -> aligned m b -> (forall t, a<t<b -> ~aligned m t) -> b-a<wait h.
Proof. intros m A B h h0 H a b Ha ab Hb Za Zb Z. exact (Relie.wait_strict m A B h h0 H a b Ha ab Hb Za Zb Z). Qed.
(* 5. Released from rest, the three bodies are aligned, or collide, at the latest after half of this time. *)
Theorem from_rest : forall m A B h s, 0<h -> newton m A B -> A<s<B -> at_rest m s -> energy m s = -h -> (forall t, s<=t<B -> ~aligned m t) -> B-s<=wait h/2.
Proof. intros m A B h s h0 N Hs R E Z. pose proof (Relie.w0 h h0) as W. assert (H: no_spin m A B h). { split; auto. exists s. split; auto. destruct (R 1%nat ltac:(left; auto)) as [u1 v1]. destruct (R 2%nat ltac:(right; left; auto)) as [u2 v2]. destruct (R 3%nat ltac:(right; right; auto)) as [u3 v3]. unfold centre_at_rest,angular_momentum. rewrite u1,v1,u2,v2,u3,v3. repeat split; try ring. exact E. }
 apply Rnot_lt_le. intro K. set (e := B-s-wait h/2) in *. assert (e0: 0<e) by (unfold e; lra). pose proof (Relie.wait_rest m A B h h0 H s (B-e/2) ltac:(lra) ltac:(unfold e in *; lra) ltac:(lra) R ltac:(intros t Ht; apply Z; lra)). unfold e in *. lra. Qed.
Print Assumptions longest_wait. Print Assumptions longest_wait_is_attained. Print Assumptions every_interval. Print Assumptions between_two_alignments. Print Assumptions from_rest.
