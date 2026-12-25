(* THEOREME A. Trois masses egales : un mouvement plan de Newton, periodique, de moment cinetique nul, sans collision, dont les alignements sur une periode sont 1 2 3 3 2 3 3 2.
   En effacant les doublons, il reste 1 2 : c'est ce que la conjecture 1 de Montgomery (Blow-up, homotopy and existence for periodic solutions of the planar three-body problem) disait impossible. *)
From Coq Require Import Reals ZArith Lra Lia List. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2.
Require Import Suite Flot Arc Point Bouts Certif BoutsOk Sym Enum Ballet ExisteS DonS.
Import ListNotations. Open Scope R_scope.
Definition mot : list nat := [1;2;3;3;2;3;3;2]%nat.
Lemma lamS : 0<BoutsOk.lam lx_. Proof. apply BoutsOk.lam0. exact C1_. Qed.
(* q realise le mot w sur la periode P : apres le temps P le triangle revient, a une rotation pres (tourne, dans Ballet.v), donc les distances ont la periode P ;
   tau enumere tous les alignements dans l'ordre, et w donne leur type *)
Definition realise_mot (q:mouvement) (P:R) (w:list nat) := 0<P /\ (exists a, tourne q P a) /\ (forall t, D12 q (t+P) = D12 q t /\ D13 q (t+P) = D13 q t /\ D23 q (t+P) = D23 q t) /\
  exists tau:Z->R, (forall n, tau n<tau (n+1)%Z) /\ (forall n, tau (n+Z.of_nat (length w))%Z = tau n+P) /\ (forall n, type (sig w n) q (tau n)) /\ (forall t k, type k q t -> exists n, tau n = t /\ sig w n = k).
Theorem ballet_S : exists q P, solution_globale 1 1 1 q /\ realise_mot q P mot.
Proof. destruct existe as [x [v [T [yT [H1 [H2 [H3 H4]]]]]]]. destruct (ballet 1 D1_ _ x v T yT [1;2;3;3;2]%nat lamS H1 H2 H3 H4) as [q [P [a [tau [P0 [S [A [H R]]]]]]]]. exists q,P. split; auto. split; auto. split. now exists a. split; auto. exists tau. exact R. Qed.
(* effacement des doublons, sur un mot ecrit en cercle *)
Inductive reduit : list nat -> list nat -> Prop :=
 | r_fin w : reduit w w
 | r_double a x b w : reduit (a++b) w -> reduit (a++x::x::b) w
 | r_tourne x a w : reduit (a++[x]) w -> reduit (x::a) w.
Lemma mot_reduit : reduit mot [1;2]%nat.
Proof. unfold mot. apply (r_double [1;2]%nat 3%nat [2;3;3;2]%nat). simpl. apply (r_double [1]%nat 2%nat [3;3;2]%nat). simpl. apply (r_double [1]%nat 3%nat [2]%nat). simpl. apply r_fin. Qed.
(* la conjecture : aucun mouvement periodique (masses egales, moment cinetique nul) dont le mot se reduit a deux lettres differentes *)
Definition conjecture_1 := forall q P w i j, solution_globale 1 1 1 q -> realise_mot q P w -> i<>j -> ~ reduit w [i;j].
Theorem conjecture_1_fausse : ~ conjecture_1.
Proof. intro C. destruct ballet_S as [q [P [S R]]]. exact (C q P mot 1%nat 2%nat S R ltac:(discriminate) mot_reduit). Qed.
(* le meme mouvement, avec les definitions des theoremes 1 et 2 *)
Theorem suite_12332332 : exists q, solution_globale 1 1 1 q /\ periodique q /\ realise q (sig mot).
Proof. destruct ballet_S as [q [P [S [P0 [_ [H [tau [T1 [_ T2]]]]]]]]]. exists q. split; auto. split. now exists P. exists tau. auto. Qed.
Print Assumptions conjecture_1_fausse.
