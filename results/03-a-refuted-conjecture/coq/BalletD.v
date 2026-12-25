(* THEOREME B. Masses 1, 1, 1/2 : un mouvement plan de Newton, periodique, de moment cinetique nul, dont les alignements sont exactement 1, 2, 1, 2, ... : le corps leger n'est jamais au milieu. *)
From Coq Require Import Reals ZArith Lra Lia List. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2.
Require Import Suite Flot Arc Point Bouts Certif BoutsOk Sym Enum Ballet ExisteD DonD.
Import ListNotations. Open Scope R_scope.
Lemma lamD : 0<BoutsOk.lam lx_. Proof. apply BoutsOk.lam0. exact C1_. Qed.
Theorem ballet_D : exists q P a tau, 0<P /\ solution_globale 1 1 (1/2) q /\ tourne q P a /\ (forall t, D12 q (t+P) = D12 q t /\ D13 q (t+P) = D13 q t /\ D23 q (t+P) = D23 q t) /\
  (forall n, tau n<tau (n+1)%Z) /\ (forall n, tau (n+4)%Z = tau n+P) /\ (forall n, type (sig [1;2;1;2]%nat n) q (tau n)) /\ (forall t k, type k q t -> exists n, tau n = t /\ sig [1;2;1;2]%nat n = k).
Proof. destruct existe as [x [v [T [yT [H1 [H2 [H3 H4]]]]]]]. exact (ballet (1/2) D1_ _ x v T yT [1;2;1]%nat lamD H1 H2 H3 H4). Qed.
Lemma sig_alt n : sig [1;2;1;2]%nat n = alternee 1 2 n.
Proof. unfold sig,alternee. change (Z.of_nat (length [1;2;1;2]%nat)) with 4%Z. pose proof (Z.mod_pos_bound n 4 ltac:(lia)) as B. pose proof (Z.div_mod n 4 ltac:(lia)) as D. set (r := (n mod 4)%Z) in *.
 assert (E: Z.even n = Z.even r). { rewrite D,Z.even_add,Z.even_mul. simpl. now destruct (Z.even r). } rewrite E. assert (C: r = 0%Z \/ r = 1%Z \/ r = 2%Z \/ r = 3%Z) by lia. destruct C as [->|[->|[->| ->]]]; reflexivity. Qed.
Theorem suite_1212 : exists q, solution_globale 1 1 (1/2) q /\ periodique q /\ realise q (alternee 1 2).
Proof. destruct ballet_D as [q [P [a [tau [P0 [S [_ [H [T1 [_ [T2 T3]]]]]]]]]]]. exists q. split; auto. split. now exists P. exists tau. split; auto. split. intro n. rewrite <- sig_alt. apply T2. intros t k Hk. destruct (T3 t k Hk) as [n [E1 E2]]. exists n. now rewrite <- sig_alt. Qed.
Corollary jamais_3 : exists q, solution_globale 1 1 (1/2) q /\ periodique q /\ forall t, ~ type 3 q t.
Proof. destruct suite_1212 as [q [S [P [tau [_ [_ H]]]]]]. exists q. split; auto. split; auto. intros t K. destruct (H t 3%nat K) as [n [_ E]]. unfold alternee in E. destruct (Z.even n); discriminate. Qed.
Print Assumptions suite_1212.
