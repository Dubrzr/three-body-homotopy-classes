(* Question 7 of Hristov, Hristova, Montgomery and Trettel (arXiv:2612.31057), for three equal masses.
   The motion p starts at rest and ends in a triple collision, after exactly k alignments. For j > k the article gives to "the j-th alignment of p" the size 0.
   The theorem: when the start of s tends to the start of p, the size of the triangle at the j-th alignment of s tends to 0. *)
From Coq Require Import Reals List Lra Lia. From Coquelicot Require Import Coquelicot. Require Import Statement7. Require Trois Entree Aux7 Q7 Equi7 Tube7. Open Scope R_scope.
Definition fr (m:motion) : Trois.mouvement := Trois.Mv (x m) (y m) (vx m) (vy m).
Definition en (m:Trois.mouvement) : motion := Motion (Trois.X m) (Trois.Y m) (Trois.U m) (Trois.V m).
Theorem question_7 : forall (p:motion) (A T:R) (k:nat), A<0<T -> newton p A T -> at_rest p 0 -> ~aligned p 0 -> triple_collision p T -> has_exactly k (fun t => 0<t<T /\ aligned p t) ->
 forall j, (k<j)%nat -> forall e, 0<e -> exists d, 0<d /\
 forall (s:motion) (A' B' t:R), A'<0<B' -> newton s A' B' -> at_rest s 0 -> close_starts p s d -> t<B' -> is_alignment s j t -> size s t<e.
Proof. intros p A T k HA Np Rp Ap Cp Kp j Hj e e0. destruct (Q7.question_7 Tube7.tube_vrai7 (fr p) A T k Np (proj1 HA) (proj2 HA) Rp Ap Cp Kp j Hj e e0) as [d [d0 H]]. exists d. split; auto.
 intros s A' B' t HB Ns Rs Cs Ht Al. exact (H (fr s) A' B' t Ns (proj1 HB) (proj2 HB) Rs Cs Ht Al). Qed.
(* The hypotheses are not empty: three bodies dropped from an equilateral triangle fall together without any alignment (k = 0). *)
Definition equilateral : motion := en Equi7.equi.
Theorem equilateral_ok : newton equilateral (-Equi7.Tf) Equi7.Tf /\ 0<Equi7.Tf /\ at_rest equilateral 0 /\ ~aligned equilateral 0 /\ triple_collision equilateral Equi7.Tf /\ has_exactly 0 (fun t => 0<t<Equi7.Tf /\ aligned equilateral t).
Proof. pose proof Equi7.Tf_p as T0. split. exact Equi7.equi_newton. split. exact T0. split. exact Equi7.equi_arret. split. apply (Equi7.equi_naligne 0). lra. split. exact Equi7.equi_effondre.
 exists nil. split. constructor. split. reflexivity. intro t. split. intros []. intros [H1 H2]. apply (Equi7.equi_naligne t); [lra|exact H2]. Qed.
(* So, near the equilateral triangle, the first alignment, the second one, the hundredth one... are all as small as one likes. *)
Theorem near_equilateral : forall j, (0<j)%nat -> forall e, 0<e -> exists d, 0<d /\
 forall (s:motion) (A B t:R), A<0<B -> newton s A B -> at_rest s 0 -> close_starts equilateral s d -> t<B -> is_alignment s j t -> size s t<e.
Proof. intros j Hj e e0. destruct equilateral_ok as [h1 [h2 [h3 [h4 [h5 h6]]]]]. apply (question_7 equilateral (-Equi7.Tf) Equi7.Tf 0); auto. lra. Qed.
