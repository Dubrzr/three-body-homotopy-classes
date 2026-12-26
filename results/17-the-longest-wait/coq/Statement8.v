(* What the theorem talks about: Newton's equations for three equal masses, energy, angular momentum, alignment. Nothing here depends on the proof. *)
From Coq Require Import Reals Lra. From Coquelicot Require Import Coquelicot.
Open Scope R_scope.
(* positions (x,y) and velocities (vx,vy) of the bodies 1, 2, 3, as functions of time *)
Record motion := Motion { x : nat->R->R; y : nat->R->R; vx : nat->R->R; vy : nat->R->R }.
Definition body (i:nat) := i = 1%nat \/ i = 2%nat \/ i = 3%nat.
Definition dist (m:motion) (i j:nat) (t:R) := sqrt ((x m j t-x m i t)^2+(y m j t-y m i t)^2).
(* one coordinate c (either x m or y m) of the attraction of the body i by the body j *)
Definition pull (m:motion) (c:nat->R->R) (i j:nat) (t:R) := (c j t-c i t)/dist m i j t^3.
Definition force (m:motion) (c:nat->R->R) (i:nat) (t:R) := match i with
 | 1%nat => pull m c 1 2 t+pull m c 1 3 t
 | 2%nat => pull m c 2 1 t+pull m c 2 3 t
 | _ => pull m c 3 1 t+pull m c 3 2 t end.
(* Newton's law (G = 1, masses 1), without collision, for all the times between A and B *)
Definition newton (m:motion) (A B:R) := forall t, A<t<B ->
 (forall i j, body i -> body j -> i<>j -> dist m i j t<>0) /\
 (forall i, body i -> is_derive (x m i) t (vx m i t) /\ is_derive (y m i) t (vy m i t) /\ is_derive (vx m i) t (force m (x m) i t) /\ is_derive (vy m i) t (force m (y m) i t)).
(* the three bodies are on a line (a syzygy) *)
Definition aligned (m:motion) (t:R) := (x m 2%nat t-x m 1%nat t)*(y m 3%nat t-y m 1%nat t)-(y m 2%nat t-y m 1%nat t)*(x m 3%nat t-x m 1%nat t) = 0.
Definition at_rest (m:motion) (t:R) := forall i, body i -> vx m i t = 0 /\ vy m i t = 0.
Definition centre_at_rest (m:motion) (t:R) := vx m 1%nat t+vx m 2%nat t+vx m 3%nat t = 0 /\ vy m 1%nat t+vy m 2%nat t+vy m 3%nat t = 0.
Definition angular_momentum (m:motion) (t:R) := (x m 1%nat t*vy m 1%nat t-y m 1%nat t*vx m 1%nat t)+(x m 2%nat t*vy m 2%nat t-y m 2%nat t*vx m 2%nat t)+(x m 3%nat t*vy m 3%nat t-y m 3%nat t*vx m 3%nat t).
Definition energy (m:motion) (t:R) := (vx m 1%nat t^2+vy m 1%nat t^2+(vx m 2%nat t^2+vy m 2%nat t^2)+(vx m 3%nat t^2+vy m 3%nat t^2))/2-(1/dist m 1 2 t+1/dist m 1 3 t+1/dist m 2 3 t).
(* a motion between the times A and B, without collision, whose centre of mass is at rest, with zero angular momentum and the energy -h.
   These three quantities are conserved: it is enough to know them at one time s. *)
Definition no_spin (m:motion) (A B h:R) := newton m A B /\ exists s, A<s<B /\ centre_at_rest m s /\ angular_momentum m s = 0 /\ energy m s = -h.
(* the longest wait for the energy -h: 3 pi / (sqrt 2 . h^(3/2)) *)
Definition wait (h:R) := 3*PI/(sqrt 2*(h*sqrt h)).
