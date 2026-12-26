(* What the theorem talks about: Newton's equations for three equal masses, rest, alignment, total collapse. Nothing here depends on the computation. *)
From Coq Require Import Reals List Lra. From Coquelicot Require Import Coquelicot.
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
Definition at_rest (m:motion) (t:R) := forall i, body i -> vx m i t = 0 /\ vy m i t = 0.
Definition aligned (m:motion) (t:R) := (x m 2%nat t-x m 1%nat t)*(y m 3%nat t-y m 1%nat t)-(y m 2%nat t-y m 1%nat t)*(x m 3%nat t-x m 1%nat t) = 0.
(* the size of the triangle: the sum of its three sides *)
Definition size (m:motion) (t:R) := dist m 1 2 t+dist m 1 3 t+dist m 2 3 t.
(* the three bodies fall together at the time T *)
Definition triple_collision (m:motion) (T:R) := forall e, 0<e -> exists d, 0<=d<T /\ forall t, d<=t<T -> size m t<e.
(* the set of times S has exactly k elements *)
Definition has_exactly (k:nat) (S:R->Prop) := exists l, NoDup l /\ length l = k /\ forall t, In t l <-> S t.
(* t is the time of the j-th alignment (syzygy) after the time 0 *)
Definition is_alignment (m:motion) (j:nat) (t:R) := 0<t /\ aligned m t /\ has_exactly j (fun u => 0<u<=t /\ aligned m u).
(* at the time 0, the bodies of s are at a distance at most d from those of p, along each axis *)
Definition close_starts (p s:motion) (d:R) := forall i, body i -> Rabs (x s i 0-x p i 0)<=d /\ Rabs (y s i 0-y p i 0)<=d.
