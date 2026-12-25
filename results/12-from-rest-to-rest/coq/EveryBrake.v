(* FROM REST, ALONG EVERY WORD (EQUAL MASSES, ZERO ANGULAR MOMENTUM).

   Three equal masses are released without velocity. The motion is then symmetric in time, and if the three bodies are all at rest a second time
   it is periodic: they go back and forth between two triangles for ever (a "periodic brake orbit"). The first theorem says that the syzygies
   between the two rests can be prescribed, up to equal neighbours which erase each other. The second one prescribes an infinite sequence.
   The definitions of AllFamilies.v are used (motion, solution, syzygies, area, cancels, segment, detour); the new ones are below. *)
From Coq Require Import Reals ZArith List Arith Lia Lra. From Coquelicot Require Import Coquelicot.
Require Import AllFamilies.
Require Mouvement2 Perm2 Final2 Repos9 Reseau10 Reduit10 Freins13 FreinsInf13.
Import ListNotations. Open Scope R_scope.

(* the three velocities vanish at the time t *)
Definition at_rest (q : motion) (t : R) := forall i, body i -> U q i t = 0 /\ V q i t = 0.
(* every body is at the same place at the times t and t' *)
Definition same_places (q : motion) (t t' : R) := forall i, body i -> X q i t = X q i t' /\ Y q i t = Y q i t'.
(* the sign of the area of the triangle 123: the hemisphere of the shape sphere *)
Definition in_hemisphere (s : bool) (a : R) := if s then 0 < a else a < 0.

(* For every word u in the letters 1, 2, 3 (the empty word included), every hemisphere s and every N, there is a collision-free solution which is
   at rest at the times 0 and P and at no time in between, which comes back to its initial state after the time 2 P, which starts in the
   hemisphere s, and whose n syzygies between 0 and P, with n >= N, write a word that becomes u when equal neighbours are erased. *)
Definition every_word_between_two_rests := forall (u : list nat) (s : bool) (N : nat), (forall a, In a u -> body a) ->
  exists (q : motion) (P : R) (n : nat) (tau : Z -> R) (e : Z -> nat),
    solution q /\ 0 < P /\
    at_rest q 0 /\ at_rest q P /\ (forall t, 0 < t < P -> ~ at_rest q t) /\
    (forall t, same_places q (t + 2 * P) t) /\
    syzygies q tau e /\ tau (-1)%Z < 0 < tau 0%Z /\ tau (Z.of_nat n - 1)%Z < P < tau (Z.of_nat n) /\   (* tau 0, ..., tau (n-1) : the syzygies between 0 and P *)
    in_hemisphere s (area q 0) /\ (N <= n)%nat /\ cancels (segment e 0 n) u.

(* For every infinite sequence u of letters 1, 2, 3 and every hemisphere s, there is a collision-free solution which is at rest at the time 0, in the
   hemisphere s, and which follows u for ever: its first k n syzygies after the time 0 write a word that becomes u 0, ..., u (n-1), followed by a
   fixed tail of 135 letters, when equal neighbours are erased. If u has no two equal neighbours, the bodies are never all at rest again. *)
Definition every_infinite_word_from_rest := forall (u : nat -> nat) (s : bool), (forall i, body (u i)) ->
  exists (q : motion) (tau : Z -> R) (e : Z -> nat) (k : nat -> nat),
    solution q /\ at_rest q 0 /\ in_hemisphere s (area q 0) /\
    syzygies q tau e /\ tau (-1)%Z < 0 < tau 0%Z /\
    (forall n, (k n < k (S n))%nat) /\ (forall n, cancels (segment e 0 (k n)) (map u (seq 0 n) ++ rev detour)) /\
    ((forall i, u i <> u (S i)) -> forall t, t <> 0 -> ~ at_rest q t).

(* ------------------------------------- proofs : translation from Freins13.v and FreinsInf13.v, and the mirror ------------------------------------------- *)
Module M := Mouvement2.
Lemma tr_rest q t : Repos9.arret q t <-> at_rest (tr q) t.
Proof. unfold Repos9.arret, at_rest. split. intros [a [b c]] i [->|[->| ->]]; assumption. intro H. split; [|split]. exact (H 1%nat ltac:(now left)). exact (H 2%nat ltac:(right; now left)). exact (H 3%nat ltac:(right; now right)). Qed.
Lemma tr_same q t t' : Repos9.memes_places q t t' -> same_places (tr q) t t'. Proof. intros [a [b c]] i [->|[->| ->]]; assumption. Qed.
Lemma rl_cancels v u : Reduit10.rl v u -> cancels v u. Proof. induction 1; now constructor. Qed.
(* the image of a motion in a mirror *)
Definition mirror (q : motion) : motion := Motion (X q) (fun i t => - Y q i t) (U q) (fun i t => - V q i t).
Lemma mi_distance q i j t : distance (mirror q) i j t = distance q i j t. Proof. unfold distance. cbn [mirror X Y]. f_equal. ring. Qed.
Lemma mi_solution q : solution q -> solution (mirror q).
Proof.
 intros [N [I [L E]]]. split; [|split; [|split]].
 - intros t i Hi. destruct (N t i Hi) as [d0 [a1 [a2 [b1 b2]]]]. cbv zeta in *. split. rewrite mi_distance. exact d0. split. exact a1.
   split. exact (is_derive_opp (Y q i) t (V q i t) a2). split. refine (der_eq _ _ _ _ b1 _). rewrite !mi_distance. reflexivity.
   refine (der_eq _ _ _ _ (is_derive_opp (V q i) t _ b2) _). rewrite !mi_distance. cbn [mirror Y]. unfold opp; simpl. unfold Rdiv. ring.
 - intro t. destruct (I t) as [h1 h2]. unfold total in *. cbn [mirror U V]. lra.
 - intro t. pose proof (L t) as h. unfold total in *. cbn [mirror X Y U V]. lra.
 - intro t. pose proof (E t) as h. unfold total in *. rewrite !mi_distance. cbn [mirror U V]. replace ((- V q 1 t) ^ 2) with (V q 1 t ^ 2) by ring. replace ((- V q 2 t) ^ 2) with (V q 2 t ^ 2) by ring. replace ((- V q 3 t) ^ 2) with (V q 3 t ^ 2) by ring. exact h.
Qed.
Lemma mi_rest q t : at_rest (mirror q) t <-> at_rest q t.
Proof. unfold at_rest. cbn [mirror U V]. split; intros H i Hi; destruct (H i Hi) as [a b]; split; auto; lra. Qed.
Lemma mi_same q t t' : same_places q t t' -> same_places (mirror q) t t'. Proof. intros H i Hi. destruct (H i Hi) as [a b]. cbn [mirror X Y]. split; [exact a|]. now rewrite b. Qed.
Lemma mi_middle q j t : middle (mirror q) j t <-> middle q j t.
Proof. unfold middle. cbn [mirror X Y]. split; intros [B [s [H [a b]]]]; (split; [exact B|]); exists s; (split; [exact H|]); (split; [exact a|lra]). Qed.
Lemma mi_area q t : area (mirror q) t = - area q t. Proof. unfold area. cbn [mirror X Y]. ring. Qed.
Lemma mi_syzygies q tau e : syzygies q tau e -> syzygies (mirror q) tau e.
Proof.
 intros [a [b [c d]]]. split; [exact a|]. split. intro l. apply mi_middle, b. split. intros t j H. apply c, mi_middle, H.
 intros l t t' H H'. rewrite !mi_area. pose proof (d l t t' H H'). lra.
Qed.
Lemma segment_read (e : Z -> nat) v : (forall i, (i < length v)%nat -> e (Z.of_nat i) = nth i v 0%nat) -> segment e 0 (length v) = v.
Proof. intro H. unfold segment. apply (nth_ext _ _ 0%nat 0%nat). now rewrite map_length, seq_length. intros i Hi. rewrite map_length, seq_length in Hi.
 rewrite (nth_indep _ 0%nat (e (0 + Z.of_nat 0)%Z)) by (rewrite map_length, seq_length; exact Hi). rewrite (map_nth (fun j => e (0 + Z.of_nat j)%Z) (seq 0 (length v)) 0%nat i), seq_nth by exact Hi. rewrite <- H by exact Hi. f_equal. Qed.
Theorem from_rest_to_rest : every_word_between_two_rests.
Proof.
 intros u s N H. destruct (Freins13.entre_deux_arrets u N H) as [q [P [v [tau [e [S [P0 [R0 [R1 [R2 [T [T1 [T2 [T3 [T4 [T5 [T6 [A [NL [T7 R]]]]]]]]]]]]]]]]]]]].
 assert (C1 : solution (tr q)) by now apply tr_solution. assert (C2 : at_rest (tr q) 0) by now apply tr_rest. assert (C3 : at_rest (tr q) P) by now apply tr_rest.
 assert (C4 : forall t, 0 < t < P -> ~ at_rest (tr q) t) by (intros t Ht K; apply tr_rest in K; exact (R2 t Ht K)). assert (C5 : forall t, same_places (tr q) (t + 2 * P) t) by (intro t; apply tr_same, T).
 assert (C6 : syzygies (tr q) tau e) by now apply tr_syzygies. assert (C7 : cancels (segment e 0 (length v)) u) by (rewrite (segment_read e v T7); now apply rl_cancels). change (area (tr q) 0 <> 0) in A.
 assert (D : in_hemisphere s (area (tr q) 0) \/ in_hemisphere s (area (mirror (tr q)) 0)) by (rewrite mi_area; unfold in_hemisphere; destruct s; lra).
 destruct D as [D|D].
 - exists (tr q), P, (length v), tau, e. repeat (split; [assumption|]). exact C7.
 - exists (mirror (tr q)), P, (length v), tau, e. split; [now apply mi_solution|]. split; [exact P0|]. split; [now apply mi_rest|]. split; [now apply mi_rest|]. split; [intros t Ht K; apply (C4 t Ht); now apply mi_rest|].
   split; [intro t; now apply mi_same|]. split; [now apply mi_syzygies|]. repeat (split; [assumption|]). exact C7.
Qed.
Theorem from_rest_for_ever : every_infinite_word_from_rest.
Proof.
 intros u s H. destruct (FreinsInf13.de_l_arret_sans_fin u H) as [q [tau [e [k [S [R0 [A [T1 [T2 [T3 [T4 [T5 [K [C N]]]]]]]]]]]]]].
 assert (C1 : solution (tr q)) by now apply tr_solution. assert (C2 : at_rest (tr q) 0) by now apply tr_rest. assert (C3 : syzygies (tr q) tau e) by now apply tr_syzygies.
 assert (C4 : forall n, cancels (segment e 0 (k n)) (map u (seq 0 n) ++ rev detour)) by (intro n; apply rl_cancels; exact (C n)).
 assert (C5 : (forall i, u i <> u (Datatypes.S i)) -> forall t, t <> 0 -> ~ at_rest (tr q) t) by (intros Nd t Nt B; apply tr_rest in B; exact (N Nd t Nt B)). change (area (tr q) 0 <> 0) in A.
 assert (D : in_hemisphere s (area (tr q) 0) \/ in_hemisphere s (area (mirror (tr q)) 0)) by (rewrite mi_area; unfold in_hemisphere; destruct s; lra).
 destruct D as [D|D].
 - exists (tr q), tau, e, k. repeat (split; [assumption|]). exact C5.
 - exists (mirror (tr q)), tau, e, k. split; [now apply mi_solution|]. split; [now apply mi_rest|]. split; [exact D|]. split; [now apply mi_syzygies|]. split; [exact T5|]. split; [exact K|]. split; [exact C4|].
   intros Nd t Nt B. apply (C5 Nd t Nt). now apply mi_rest.
Qed.
Print Assumptions from_rest_to_rest.
Print Assumptions from_rest_for_ever.
