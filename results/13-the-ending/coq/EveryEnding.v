(* THE ENDING OF THE THREE-BODY PROBLEM, FROM REST (EQUAL MASSES, ZERO ANGULAR MOMENTUM).

   Three equal masses are released without velocity. What is seen most often in simulations is that, after a while, one of the bodies is expelled for
   ever and the two others stay together. The first theorem says that the whole story can be prescribed: any finite word of syzygies, up to
   equal neighbours which erase each other, and then the body that leaves. The second one says that no measurement of the starting triangle, however
   precise, is enough to foretell the ending: there are bounded motions, one for every infinite word, such that arbitrarily close to their starting
   triangle each of the three bodies can be the one that leaves.
   The definitions of AllFamilies.v are used (motion, solution, syzygies, middle, area, cancels, segment, detour), and two of EveryBrake.v:
     at_rest q t       :  the three velocities vanish at the time t
     in_hemisphere s a :  0 < a if s is true, a < 0 if s is false. *)
From Coq Require Import Reals ZArith List Arith Lia Lra. From Coquelicot Require Import Coquelicot.
Require Import AllFamilies EveryBrake.
Require Mouvement2 Perm2 Final2 Repos9 Reseau10 Reduit10 Sensible9 Borne9 Tour11 Fuite14 Fin14 FreinsInf13.
Import ListNotations. Open Scope R_scope.

(* From the time T on, the body k is expelled: the two others stay for ever at distance less than 1 from each other, the body k goes away from both
   at least like 6 + (11/10) (t - T), and it is never between them again. *)
Definition expelled (q : motion) (k : nat) (T : R) := forall t, T <= t ->
  distance q (nx k) (nx (nx k)) t < 1 /\
  6 + 11 / 10 * (t - T) <= distance q k (nx k) t /\ 6 + 11 / 10 * (t - T) <= distance q k (nx (nx k)) t /\
  ~ middle q k t.

(* The syzygies of q from the time 0 to the time tau (n-1) are at the times tau 0 < tau 1 < ... < tau (n-1), and e i is the body in the middle at the time tau i. *)
Definition first_syzygies (q : motion) (n : nat) (tau : nat -> R) (e : nat -> nat) :=
  0 < tau 0%nat /\
  (forall i, (S i < n)%nat -> tau i < tau (S i)) /\
  (forall i, (i < n)%nat -> middle q (e i) (tau i)) /\
  (forall t j, 0 <= t <= tau (n - 1)%nat -> middle q j t -> exists i, (i < n)%nat /\ tau i = t /\ e i = j).

Definition energy (q : motion) (t : R) := total (fun i => (U q i t ^ 2 + V q i t ^ 2) / 2) - total (fun i => 1 / distance q i (nx i) t).
(* the starting places of the two motions differ by at most eps, coordinate by coordinate *)
Definition starts_within (eps : R) (q q' : motion) := forall i, body i -> Rabs (X q i 0 - X q' i 0) <= eps /\ Rabs (Y q i 0 - Y q' i 0) <= eps.
Definition bounded_by (M : R) (q : motion) := forall t i, body i -> Rabs (X q i t) <= M /\ Rabs (Y q i t) <= M.

(* For every finite word u in the letters 1, 2, 3 (the empty word included), every hemisphere s and every body k, there is a collision-free solution
   which starts at rest in the hemisphere s, whose first n syzygies write a word that becomes u when equal neighbours are erased, and such that the
   body k is expelled from the n-th syzygy on. *)
Definition every_word_then_every_ending := forall (u : list nat) (s : bool) (k : nat), (forall a, In a u -> body a) -> body k ->
  exists (q : motion) (n : nat) (tau : nat -> R) (e : nat -> nat),
    solution q /\ at_rest q 0 /\ in_hemisphere s (area q 0) /\
    (0 < n)%nat /\ first_syzygies q n tau e /\ cancels (map e (seq 0 n)) u /\
    expelled q k (tau (n - 1)%nat).

(* For every infinite sequence u of letters 1, 2, 3 and every hemisphere s, there is a collision-free solution q of energy -1 which starts at rest in the
   hemisphere s, stays for ever in the square of side 2 M around the center of mass, M being the same for all sequences, and follows u for ever
   (its first kk n syzygies write a word that becomes u 0, ..., u (n-1), followed by a fixed tail of 135 letters). And for every eps > 0 and every body
   k there is a collision-free solution q', with the same energy, which starts at rest within eps of the starting triangle of q, and from which
   the body k is expelled. *)
Definition no_ending_can_be_foretold := exists M : R, forall (u : nat -> nat) (s : bool), (forall i, body (u i)) ->
  exists (q : motion) (tau : Z -> R) (e : Z -> nat) (kk : nat -> nat),
    solution q /\ at_rest q 0 /\ energy q 0 = -1 /\ in_hemisphere s (area q 0) /\ bounded_by M q /\
    syzygies q tau e /\ tau (-1)%Z < 0 < tau 0%Z /\
    (forall n, (kk n < kk (S n))%nat) /\ (forall n, cancels (segment e 0 (kk n)) (map u (seq 0 n) ++ rev detour)) /\
    forall eps, 0 < eps -> forall k, body k -> exists (q' : motion) (T : R),
      solution q' /\ at_rest q' 0 /\ energy q' 0 = -1 /\ starts_within eps q q' /\ 0 < T /\ expelled q' k T.

(* ------------------------------------------- proofs : translation from Fin14.v, and the mirror ------------------------------------------- *)
Module M := Mouvement2.
Lemma tr_px q i t : body i -> X (tr q) i t = Tour11.px q i t /\ Y (tr q) i t = Tour11.py q i t. Proof. intros [->|[->| ->]]; split; reflexivity. Qed.
Lemma tr_dist2 q i j t : body i -> body j -> distance (tr q) i j t = sqrt (Fuite14.dist2 q i j t).
Proof. intros Hi Hj. destruct (tr_px q i t Hi) as [a b]. destruct (tr_px q j t Hj) as [c d]. unfold distance, Fuite14.dist2. now rewrite a, b, c, d. Qed.
Lemma nx_others k : body k -> body (nx k) /\ body (nx (nx k)) /\ nx k <> k /\ nx (nx k) <> k /\ nx k <> nx (nx k).
Proof. intros [->|[->| ->]]; cbn; unfold body; repeat split; auto; discriminate. Qed.
Lemma sqrt_ge x y : 0 <= x -> x ^ 2 <= y -> x <= sqrt y. Proof. intros H K. rewrite <- (sqrt_pow2 x H). now apply sqrt_le_1_alt. Qed.
Lemma tr_expelled q k T : body k -> Fuite14.s_echappe q k T -> expelled (tr q) k T.
Proof.
 intros Hk H t Ht. destruct (H t Ht) as [N D]. destruct (nx_others k Hk) as [b1 [b2 [n1 [n2 n3]]]]. destruct (D (nx k) (nx (nx k)) b1 b2 n1 n2 n3) as [d1 d2]. destruct (D (nx (nx k)) (nx k) b2 b1 n2 n1 (not_eq_sym n3)) as [_ d3].
 assert (P : 0 <= 6 + 11 / 10 * (t - T)) by lra. rewrite !tr_dist2 by assumption. split; [|split; [|split]].
 - rewrite <- sqrt_1. apply sqrt_lt_1_alt. split; [|exact d1]. unfold Fuite14.dist2. pose proof (pow2_ge_0 (Tour11.px q (nx k) t - Tour11.px q (nx (nx k)) t)). pose proof (pow2_ge_0 (Tour11.py q (nx k) t - Tour11.py q (nx (nx k)) t)). lra.
 - now apply sqrt_ge.
 - now apply sqrt_ge.
 - intro K. apply N. now apply tr_middle.
Qed.
Lemma tr_energy q t : energy (tr q) t = M.energie 1 1 1 q t.
Proof.
 unfold energy, total. cbn [nx]. assert (E : distance (tr q) 3 1 t = M.D13 q t) by (unfold distance, M.D13, M.dist; f_equal; cbn; ring). rewrite E.
 change (distance (tr q) 1 2 t) with (M.D12 q t). change (distance (tr q) 2 3 t) with (M.D23 q t). unfold M.energie, M.cinetique, M.potentiel. cbn [tr U V]. unfold Rdiv. ring.
Qed.
Lemma tr_starts eps q q' : Sensible9.departs_voisins eps q q' -> starts_within eps (tr q) (tr q'). Proof. intros [a [b c]] i [->|[->| ->]]; assumption. Qed.
Lemma tr_bounded M0 q : (forall t, Borne9.borne_par M0 q t) -> bounded_by M0 (tr q). Proof. intros H t i Hi. destruct (H t) as [a [b c]]. destruct Hi as [->|[->| ->]]; assumption. Qed.
Lemma tr_first q m tau v : length v = S m -> 0 < tau 0%nat -> (forall i, (i < m)%nat -> tau i < tau (S i)) -> (forall i, (i <= m)%nat -> Perm2.type (nth i v 0%nat) q (tau i)) ->
  (forall t j, 0 <= t <= tau m -> Perm2.type j q t -> exists i, (i <= m)%nat /\ tau i = t /\ nth i v 0%nat = j) -> first_syzygies (tr q) (S m) tau (fun i => nth i v 0%nat).
Proof.
 intros L a b c d. split; [exact a|]. split; [intros i Hi; apply b; lia|]. split; [intros i Hi; apply tr_middle, c; lia|].
 intros t j Ht Hj. replace (S m - 1)%nat with m in Ht by lia. apply tr_middle in Hj. destruct (d t j Ht Hj) as [i [i1 [i2 i3]]]. exists i. repeat split; auto. lia.
Qed.
Lemma map_nth_seq (v : list nat) : map (fun i => nth i v 0%nat) (seq 0 (length v)) = v.
Proof. apply (nth_ext _ _ 0%nat 0%nat). now rewrite map_length, seq_length. intros i Hi. rewrite map_length, seq_length in Hi. rewrite (nth_indep _ 0%nat (nth 0 v 0%nat)) by (rewrite map_length, seq_length; exact Hi). rewrite (map_nth (fun j => nth j v 0%nat) (seq 0 (length v)) 0%nat i), seq_nth by exact Hi. reflexivity. Qed.
(* the mirror *)
Lemma mi_expelled q k T : expelled q k T -> expelled (mirror q) k T.
Proof. intros H t Ht. destruct (H t Ht) as [a [b [c d]]]. rewrite !mi_distance. repeat (split; [assumption|]). intro K. apply d. now apply mi_middle. Qed.
Lemma mi_first q n tau e : first_syzygies q n tau e -> first_syzygies (mirror q) n tau e.
Proof. intros [a [b [c d]]]. split; [exact a|]. split; [exact b|]. split; [intros i Hi; now apply mi_middle, c|]. intros t j Ht Hj. apply (d t j Ht). now apply mi_middle. Qed.
Lemma mi_energy q t : energy (mirror q) t = energy q t. Proof. unfold energy, total. rewrite !mi_distance. cbn [mirror U V]. f_equal. field. Qed.
Lemma mi_starts eps q q' : starts_within eps q q' -> starts_within eps (mirror q) (mirror q').
Proof. intros H i Hi. destruct (H i Hi) as [a b]. cbn [mirror X Y]. split; [exact a|]. replace (- Y q i 0 - - Y q' i 0) with (- (Y q i 0 - Y q' i 0)) by ring. now rewrite Rabs_Ropp. Qed.
Lemma mi_bounded M0 q : bounded_by M0 q -> bounded_by M0 (mirror q). Proof. intros H t i Hi. destruct (H t i Hi) as [a b]. cbn [mirror X Y]. rewrite Rabs_Ropp. now split. Qed.

Theorem every_word_and_every_ending : every_word_then_every_ending.
Proof.
 intros u s k Hu Hk. destruct (Fin14.ejection u k Hk Hu) as [q [tau [v [m [L [S [R0 [A [T1 [T2 [T3 [T4 [C E]]]]]]]]]]]]].
 assert (C1 : solution (tr q)) by now apply tr_solution. assert (C2 : at_rest (tr q) 0) by now apply tr_rest. pose proof (tr_first q m tau v L T1 T2 T3 T4) as C3. pose proof (tr_expelled q k _ Hk E) as C4.
 assert (C5 : cancels (map (fun i => nth i v 0%nat) (seq 0 (Datatypes.S m))) u) by (rewrite <- L, map_nth_seq; now apply tr_cancels). change (area (tr q) 0 <> 0) in A.
 assert (D : in_hemisphere s (area (tr q) 0) \/ in_hemisphere s (area (mirror (tr q)) 0)) by (rewrite mi_area; unfold in_hemisphere; destruct s; lra). assert (E1 : (Datatypes.S m - 1)%nat = m) by lia.
 destruct D as [D|D].
 - exists (tr q), (Datatypes.S m), tau, (fun i => nth i v 0%nat). rewrite E1. repeat (split; [first [assumption|lia]|]). exact C4.
 - exists (mirror (tr q)), (Datatypes.S m), tau, (fun i => nth i v 0%nat). rewrite E1. split; [now apply mi_solution|]. split; [now apply mi_rest|]. split; [exact D|]. split; [lia|]. split; [now apply mi_first|]. split; [exact C5|]. now apply mi_expelled.
Qed.
Theorem the_ending_cannot_be_foretold : no_ending_can_be_foretold.
Proof.
 destruct Fin14.imprevisible as [M0 H]. exists M0. intros u s Hu. destruct (H u Hu) as [q [tau [e [kk [S [R0 [En [A [T1 [T2 [T3 [T4 [T5 [K [C [B V]]]]]]]]]]]]]]]].
 assert (C1 : solution (tr q)) by now apply tr_solution. assert (C2 : at_rest (tr q) 0) by now apply tr_rest. assert (C3 : syzygies (tr q) tau e) by now apply tr_syzygies.
 assert (C4 : forall n, cancels (segment e 0 (kk n)) (map u (seq 0 n) ++ rev detour)) by (intro n; apply tr_cancels; exact (C n)). assert (C5 : energy (tr q) 0 = -1) by (rewrite tr_energy; exact En). pose proof (tr_bounded M0 q B) as C6. change (area (tr q) 0 <> 0) in A.
 assert (C7 : forall eps, 0 < eps -> forall k, body k -> exists (q' : motion) (T : R), solution q' /\ at_rest q' 0 /\ energy q' 0 = -1 /\ starts_within eps (tr q) q' /\ 0 < T /\ expelled q' k T).
 { intros eps He k Hk. destruct (V eps k He Hk) as [q' [T [S' [R' [En' [St [T0 Es]]]]]]]. exists (tr q'), T. split; [now apply tr_solution|]. split; [now apply tr_rest|]. split; [rewrite tr_energy; exact En'|]. split; [now apply tr_starts|]. split; [exact T0|]. now apply tr_expelled. }
 assert (D : in_hemisphere s (area (tr q) 0) \/ in_hemisphere s (area (mirror (tr q)) 0)) by (rewrite mi_area; unfold in_hemisphere; destruct s; lra).
 destruct D as [D|D].
 - exists (tr q), tau, e, kk. repeat (split; [assumption|]). exact C7.
 - exists (mirror (tr q)), tau, e, kk. split; [now apply mi_solution|]. split; [now apply mi_rest|]. split; [now rewrite mi_energy|]. split; [exact D|]. split; [now apply mi_bounded|]. split; [now apply mi_syzygies|]. split; [exact T5|]. split; [exact K|]. split; [exact C4|].
   intros eps He k Hk. destruct (C7 eps He k Hk) as [q' [T [S' [R' [En' [St [T0 Es]]]]]]]. exists (mirror q'), T. split; [now apply mi_solution|]. split; [now apply mi_rest|]. split; [now rewrite mi_energy|]. split; [now apply mi_starts|]. split; [exact T0|]. now apply mi_expelled.
Qed.
Print Assumptions every_word_and_every_ending.
Print Assumptions the_ending_cannot_be_foretold.
