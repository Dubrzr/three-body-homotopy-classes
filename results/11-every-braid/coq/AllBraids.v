(* EVERY BRAID ON THREE STRANDS, UP TO ROTATION, AT ZERO ANGULAR MOMENTUM (EQUAL MASSES).

   AllFamilies.v treats motions that repeat up to a rotation, every body coming back to its own place. Here the bodies may also have exchanged
   their places. The definitions of AllFamilies.v are used (newton, solution, syzygies, cancels...); the new ones are below. *)
From Coq Require Import Reals ZArith List Arith Lia Lra. From Coquelicot Require Import Coquelicot.
Require Import AllFamilies.
Require Mouvement2 Perm2 Final2 Reseau10 Reduit10 Boucle10 Reduit11 Tour11 Tresses11.
Import ListNotations. Open Scope R_scope.

(* a permutation of the bodies, given by the images of 1, 2, 3 *)
Definition perm := (nat * nat * nat)%type.
Definition is_perm (p : perm) := In p [(1,2,3); (2,3,1); (3,1,2); (2,1,3); (3,2,1); (1,3,2)]%nat.
Definition even_perm (p : perm) : bool := match p with (1,2,3)%nat | (2,3,1)%nat | (3,1,2)%nat => true | _ => false end.
Definition app_perm (p : perm) (i : nat) : nat := let '(a, b, c) := p in match i with 1%nat => a | 2%nat => b | _ => c end.

(* after the time P, body p(i) is where body i was, up to the rotation by the angle a *)
Definition turns_perm (q : motion) (P a : R) (p : perm) := forall t i, body i ->
  X q (app_perm p i) (t + P) = cos a * X q i t - sin a * Y q i t /\ Y q (app_perm p i) (t + P) = sin a * X q i t + cos a * Y q i t.

(* words read along a sequence e with e (l + n) = p (e l) : erase two equal neighbours, or start reading elsewhere, the letters already read
   coming back at the end renamed by p. No letter is ever added. *)
Inductive step_perm (p : perm) : list nat -> list nat -> Prop :=
 | erase_p : forall x a y, step_perm p (x ++ a :: a :: y) (x ++ y)
 | rotate_p : forall x y, step_perm p (x ++ y) (y ++ map (app_perm p) x).
Inductive reduces_perm (p : perm) : list nat -> list nat -> Prop :=
 | reduces_p_refl : forall v, reduces_perm p v v
 | reduces_p_step : forall v w u, step_perm p v w -> reduces_perm p w u -> reduces_perm p v u.

(* Every word u (the empty word included) and every permutation p whose parity is that of the length of u. *)
Definition every_braid_type_is_realized := forall (u : list nat) (p : perm) (N : nat), is_perm p -> Nat.even (length u) = even_perm p -> (forall a, In a u -> body a) ->
  exists (q : motion) (P a : R) (n : nat) (tau : Z -> R) (e : Z -> nat),
    solution q /\ 0 < P /\ turns_perm q P a p /\ syzygies q tau e /\
    (forall l, tau (l + Z.of_nat n)%Z = tau l + P) /\ (forall l, e (l + Z.of_nat n)%Z = app_perm p (e l)) /\
    (N <= n)%nat /\ reduces_perm p (segment e 0 n) u.

(* ------------------------------------- proof : translation from Tresses11.v ------------------------------------------- *)
Lemma tr_px q i t : body i -> X (tr q) i t = Tour11.px q i t. Proof. intros [->|[->| ->]]; reflexivity. Qed.
Lemma tr_py q i t : body i -> Y (tr q) i t = Tour11.py q i t. Proof. intros [->|[->| ->]]; reflexivity. Qed.
Lemma sg_app p i : Tour11.sg3 p i = app_perm p i. Proof. reflexivity. Qed.
Lemma perm_body p i : is_perm p -> body i -> body (app_perm p i).
Proof. unfold is_perm, body. simpl. intros H [->|[->| ->]]; repeat (destruct H as [<-|H]; [cbn; auto|]); destruct H. Qed.
Lemma tr_turns_perm q P a p : is_perm p -> Tour11.releve q P a (Tour11.sg3 p) -> turns_perm (tr q) P a p.
Proof. intros I H t i Hi. pose proof (perm_body p i I Hi) as B. rewrite !(tr_px q _ _ B), !(tr_py q _ _ B), !(tr_px q _ _ Hi), !(tr_py q _ _ Hi). exact (H t i Hi). Qed.
Lemma tr_reduces_perm p v u : Reduit11.se_reduit_p (Tour11.sg3 p) v u -> reduces_perm p v u.
Proof. induction 1 as [|u v w H _ IH]. constructor. eapply reduces_p_step; [|exact IH]. destruct H; constructor. Qed.
Lemma segment_lu (e : Z -> nat) v : (forall i, (i < length v)%nat -> e (Z.of_nat i) = nth i v 0%nat) -> segment e 0 (length v) = v.
Proof. intro H. unfold segment. apply (nth_ext _ _ 0%nat 0%nat). now rewrite map_length, seq_length. intros i Hi. rewrite map_length, seq_length in Hi.
 rewrite (nth_indep _ 0%nat (e (0 + Z.of_nat 0)%Z)) by (rewrite map_length, seq_length; exact Hi). rewrite (map_nth (fun j => e (0 + Z.of_nat j)%Z) (seq 0 (length v)) 0%nat i), seq_nth by exact Hi. rewrite <- H by exact Hi. f_equal. Qed.
Fixpoint pad (n : nat) : list nat := match n with O => [] | S n => 1%nat :: 1%nat :: pad n end.
Lemma pad_len n : length (pad n) = (2 * n)%nat. Proof. induction n; simpl in *; lia. Qed.
Lemma pad_in n a : In a (pad n) -> a = 1%nat. Proof. induction n as [|n IH]; simpl; intuition. Qed.
Lemma pad_ok p u n : reduces_perm p (u ++ pad n) u.
Proof. induction n as [|n IH]; cbn [pad]. rewrite app_nil_r. constructor. eapply reduces_p_step; [apply (erase_p p u 1%nat (pad n))|exact IH]. Qed.
Lemma red_trans p u v w : reduces_perm p u v -> reduces_perm p v w -> reduces_perm p u w. Proof. induction 1; auto. intro H1. eapply reduces_p_step; eauto. Qed.
Lemma red_len p u v : reduces_perm p u v -> (length v <= length u)%nat.
Proof. induction 1 as [|a b c H _ IH]. lia. destruct H; rewrite ?app_length in *; simpl in *; rewrite ?map_length in *; lia. Qed.
Theorem all_braid_types : every_braid_type_is_realized.
Proof.
 intros u p N I E H. assert (S6 : Boucle10.six p) by (unfold is_perm, Boucle10.six in *; simpl in *; intuition).
 assert (E' : Nat.even (length (u ++ pad N)) = Figures11.paire p). { rewrite app_length, pad_len, Nat.even_add, E. replace (Nat.even (2 * N)) with true. unfold is_perm in I. simpl in I. repeat (destruct I as [<-|I]; [reflexivity|]). destruct I. symmetry. apply Nat.even_spec. now exists N. }
 assert (H' : forall a, In a (u ++ pad N) -> a = 1%nat \/ a = 2%nat \/ a = 3%nat). { intros a Ha. apply in_app_or in Ha. destruct Ha as [Ha|Ha]. exact (H a Ha). left. exact (pad_in N a Ha). }
 destruct (Tresses11.toutes_les_tresses (u ++ pad N) p S6 E' H') as [q [P [a [v [tau [e [S [P0 [T [T1 [T2 [T3 [T4 [T5 [T6 [T7 R]]]]]]]]]]]]]]]].
 apply tr_reduces_perm in R. exists (tr q), P, a, (length v), tau, e. split; [now apply tr_solution|]. split; [exact P0|]. split; [now apply tr_turns_perm|]. split; [now apply tr_syzygies|]. split; [exact T2|]. split; [exact T6|].
 split. apply red_len in R. rewrite app_length, pad_len in R. lia. rewrite (segment_lu e v T7). exact (red_trans _ _ _ _ R (pad_ok p u N)).
Qed.
Print Assumptions all_braid_types.
