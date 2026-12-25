(* A check of the statement: the notion of multiplier is not empty. The number 1 is always one (translations). *)
From Coq Require Import Reals Lra. From Coquelicot Require Import Coquelicot. Require Import Statement15 Mult2 Question2. Open Scope R_scope.
Definition k_ (c:R) : R->R := fun _ => c.
Definition translation := Mv (k_ 1) (k_ 0) (k_ 1) (k_ 0) (k_ 1) (k_ 0) (k_ 0) (k_ 0) (k_ 0) (k_ 0) (k_ 0) (k_ 0).
Definition rien := Mv (k_ 0) (k_ 0) (k_ 0) (k_ 0) (k_ 0) (k_ 0) (k_ 0) (k_ 0) (k_ 0) (k_ 0) (k_ 0) (k_ 0).
Lemma dk c t : is_derive (k_ c) t 0. Proof. apply (is_derive_const (V:=R_NormedModule)). Qed.
Theorem un_est_multiplicateur m1 m2 m3 q T : multiplier m1 m2 m3 q T 1 0.
Proof. exists translation,rien. split; [|split; [|split]].
 - intro t. constructor; cbn [x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3 translation]; unfold k_ at 2; try rewrite dacc0; try apply dk; unfold k_; rewrite dacc0; apply dk.
 - intro t. constructor; cbn [x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3 rien]; unfold k_ at 2; try rewrite dacc0; try apply dk; unfold k_; rewrite dacc0; apply dk.
 - exists 0. intros [[H _] _]. cbn in H. unfold k_ in H. lra.
 - unfold times_per_period. cbn [x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3 translation rien]. unfold k_. repeat split; ring. Qed.
(* and 2 is not a multiplier of the orbit that was found *)
Theorem deux_non : exists (q:motion)(T:R), 0<T /\ (forall t, newton 8 12 15 q t) /\ at_rest q 0 /\ multiplier 8 12 15 q T 1 0 /\ ~multiplier 8 12 15 q T 2 0.
Proof. destruct question_2 as [q [T [h1 [h2 [h3 [_ [_ [[c1 [c2 [_ [_ M]]]] _]]]]]]]]. exists q,T. repeat (split; [assumption|]). split. apply un_est_multiplicateur. intro H. destruct (M 2 0 H) as [E _]. lra. Qed.
