(* RESULTAT VI. Trois corps de masses egales dans le plan, loi de Newton, moment cinetique nul, aucune collision, mouvements definis pour tout temps.
   A : une infinite de choregraphies, une pour chaque entier n >= 4, de suites d'alignements W(n), toutes differentes et dont aucune n'est la repetition d'un mot plus court.
   B : pour TOUTE suite bi-infinie (n_j) d'entiers >= 4, un mouvement dont la suite d'alignements est ... X(n_-1) s(X(n_0)) s(s(X(n_1))) ... *)
From Coq Require Import Reals ZArith Lra Lia List. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Mots6 Primitif6 Blc6 EnonceB6 EnonceA6 Atlas6.
Import ListNotations. Open Scope R_scope.
Theorem theoreme_A : forall n, (4<=n)%nat -> exists (q:mouvement) (P:R), solution_globale 1 1 1 q /\ choregraphie q P /\
 exists tau:Z->R, (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (122+16*n))%Z = tau l+P) /\ (forall l, type (sig (W_ n) l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ sig (W_ n) l = k).
Proof. intros n Hn. destruct atlas as [NP [NQ [TP [TQ [MP MQ]]]]]. exact (thA cP cQ NP NQ TP TQ tm6 tm6_0 MP MQ eq_refl S0 S1 S2 n Hn). Qed.
Theorem theoreme_B : forall n:Z->nat, (forall j, (4<=n j)%nat) -> exists (q:mouvement) (sigma:Z->nat) (d:Z->Z), solution_globale 1 1 1 q /\ realise q sigma /\
 d 0%Z = 0%Z /\ (forall j, d (j+1)%Z = (d j+Z.of_nat (length (X_ (n j))))%Z) /\ forall j i, (i<length (X_ (n j)))%nat -> sigma (d j+Z.of_nat i)%Z = nth i (map (sj j) (X_ (n j))) 0%nat.
Proof. intros n Hn. destruct atlas as [NP [NQ [TP [TQ [MP MQ]]]]]. exact (thB cP cQ NP NQ TP TQ tm6 tm6_0 MP MQ eq_refl S0 S1 S2 n Hn). Qed.
(* les mots W(n) : pas deux lettres voisines egales, pas de repetition d'un mot plus court, deux a deux differents (meme lus a partir d'une autre lettre) *)
Theorem theoreme_mots : (forall n l, sig (W_ n) l<>sig (W_ n) (l+1)%Z) /\ (forall n d, (forall l, sig (W_ n) (l+d)%Z = sig (W_ n) l) -> (Z.of_nat (length (W_ n))|d)%Z) /\ (forall n m k, (forall l, sig (W_ n) (l+k)%Z = sig (W_ m) l) -> n = m) /\ forall n, length (W_ n) = (3*(122+16*n))%nat.
Proof. split; [exact reduit_W|split; [exact primitif_W|split; [exact distincts_W|exact len_W]]]. Qed.
Print Assumptions theoreme_A.
Print Assumptions theoreme_B.
Print Assumptions theoreme_mots.
