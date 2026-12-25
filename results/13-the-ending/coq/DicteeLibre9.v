(* RESULTAT IX, suite : trois masses egales lachees sans vitesse, et une suite quelconque d'entiers dictee a l'avance.
   Le vocabulaire (solution_globale, type, arret, memes_places, aligne) est defini dans Mouvement2.v, Perm2.v, Final2.v et au debut de Repos9.v. *)
From Coq Require Import Reals ZArith Lra Lia List. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9 Listes9 Atlas9.
Open Scope R_scope.
(* total e k : somme des 265 + 16 e_j pour j de 0 a k *)
Fixpoint total (e:nat->nat) (k:nat) : nat := match k with O => (265+16*e O)%nat | S k => (total e k+(265+16*e (S k)))%nat end.
Lemma total_debut e k : debut e (S k) = total e k.
Proof. induction k as [|k IH]. cbn [debut total]. unfold mR,nF. lia. change (debut e (S (S k))) with (debut e (S k)+mR (e (S k)))%nat. rewrite IH. cbn [total]. unfold mR,nF. lia. Qed.
Lemma total_lt e a b : (a<b)%nat -> (total e a<total e b)%nat. Proof. intro H. induction b as [|b IH]. lia. cbn [total]. destruct (Nat.eq_dec a b) as [->|N]. lia. specialize (IH ltac:(lia)). lia. Qed.
Lemma mot_S e i : mot e (S i) = LB <-> exists k, S i = total e k.
Proof. rewrite mot_LB. split. - intros [[|k] K]. cbn in K. lia. exists k. now rewrite <- total_debut. - intros [k K]. exists (S k). now rewrite total_debut. Qed.
(* Pour toute suite infinie (e_k) d'entiers naturels, il existe une solution de la loi de Newton (masses 1, 1, 1), definie pour tout temps, sans collision,
   ou les trois corps sont a l'arret a l'instant 0. Soit tau_0 < tau_1 < ... la suite de tous ses alignements apres cet instant, et L_i le numero du corps
   alors au milieu. Le meme corps s'y retrouve deux fois de suite (L_(i+1) = L_i) exactement apres 265 + 16 e_0 alignements, puis 265 + 16 e_1 de plus,
   puis 265 + 16 e_2 de plus, et ainsi de suite. Si les corps s'arretent tous une seconde fois, meme un instant, alors la suite dictee est periodique :
   avec une suite qui ne l'est pas, le mouvement ne s'arrete donc plus jamais. *)
Theorem suites_dictees : forall e:nat->nat, exists (q:mouvement) (tau:nat->R) (L:nat->nat),
 solution_globale 1 1 1 q /\ arret q 0 /\ 0<tau 0%nat /\ (forall i, tau i<tau (S i)) /\ (forall t, 0<=t -> (aligne q t <-> exists i, tau i = t)) /\
 (forall i, type (L i) q (tau i)) /\ (forall i, L (S i) = L i <-> exists k, S i = total e k) /\
 ((exists t, 0<t /\ arret q t) -> exists p, (1<=p)%nat /\ forall j, e (j+p)%nat = e j).
Proof. intro e. destruct atlas9 as [NP [NF [NB [TP [TF [TB [HP [HF [HB HR]]]]]]]]]. set (ty := tyI (mot e)).
 assert (Hb: forall l, bon6 (ty l)) by (intro; apply tyI_bon; apply mot_bon). assert (Hc: forall l, comp6 (ty l) (ty (l+1)%Z)) by (intro; apply tyI_comp; [apply mot_0|apply mot_bon|apply mot_comp]).
 destruct (chaine_ex kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc) as [z [s HZ]].
 exists (mv 1 (Qo cP9 cF9 TP TF TB ty z s)),(tau TP TF TB ty s),(let_ kP9 kF9 ty).
 split. exact (Qo_glob kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
 split. { pose proof (arret_o kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 ty Hb Hc z s HZ 0%nat) as A. replace (mil TP TF TB ty s 0-mil TP TF TB ty s 0) with 0 in A by ring. apply A. reflexivity. intro l. apply (tyI_sym (mot e)). apply mot_0. }
 split. exact (tau_0 kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
 split. { intro i. pose proof (tau_S kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ i). pose proof tm9_0. lra. }
 split. exact (tau_tous kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
 split. exact (tau_type kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
 split. { intro i. rewrite (let_double kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 KP9 KF9 ty Hb Hc z s HZ i). unfold ty. rewrite tyI_n. apply mot_S. }
 intros [t [Ht A]]. destruct (arret_apres kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 KP9 KF9 ty Hb Hc z s HZ t Ht eq_refl A) as [l [l1 [l2 l3]]]. exact (deux_centres e l l1 l2 l3). Qed.
(* Pour toute liste finie e_0, ..., e_K, il existe un tel mouvement periodique : a l'arret aux instants 0 et P, il repasse par les memes places apres la duree 2P,
   et entre ces deux arrets ses alignements se groupent de la meme facon, en paquets de 265 + 16 e_0, puis 265 + 16 e_1, ..., puis 265 + 16 e_K. *)
Theorem listes_dictees : forall (e:nat->nat) (K:nat), exists (q:mouvement) (P:R) (tau:nat->R) (L:nat->nat),
 solution_globale 1 1 1 q /\ 0<P /\ (forall t, memes_places q (t+2*P) t) /\ arret q 0 /\ arret q P /\ 0<tau 0%nat /\ (forall i, tau i<tau (S i)) /\ tau (total e K-1)%nat<P /\
 (forall t, 0<=t<=P -> (aligne q t <-> exists i, (i<total e K)%nat /\ tau i = t)) /\ (forall i, type (L i) q (tau i)) /\
 (forall i, (S i<total e K)%nat -> (L (S i) = L i <-> exists k, (k<K)%nat /\ S i = total e k)).
Proof. intros e K. destruct atlas9 as [NP [NF [NB [TP [TF [TB [HP [HF [HB HR]]]]]]]]]. set (M := total e K). assert (M1: (1<=M)%nat) by (unfold M; destruct K; cbn [total]; lia).
 assert (wM: mot e M = LB). { apply mot_LB. exists (S K). now rewrite total_debut. } set (ty := tyP (mot e) M).
 assert (Hb: forall l, bon6 (ty l)) by (intro; apply tyP_bon; apply mot_bon). assert (Hc: forall l, comp6 (ty l) (ty (l+1)%Z)) by (intro; apply tyP_comp; auto using mot_0,mot_bon,mot_comp).
 destruct (chaine_ex kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc) as [z [s HZ]].
 assert (y0: forall l, ty (2*Z.of_nat 0-l)%Z = rv6 (ty l)) by (intro l; apply tyP_sym; auto using mot_0). assert (yM: forall l, ty (2*Z.of_nat M-l)%Z = rv6 (ty l)) by (intro l; apply tyP_symM; auto using mot_0).
 assert (t0: ty (Z.of_nat 0) = LB) by (unfold ty; rewrite tyP_i by lia; apply mot_0). assert (tM: ty (Z.of_nat M) = LB) by (unfold ty; rewrite tyP_i by lia; exact wM).
 pose proof (arret_o kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 ty Hb Hc z s HZ 0%nat t0 y0) as A0. pose proof (arret_o kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 ty Hb Hc z s HZ M tM yM) as AM.
 replace (mil TP TF TB ty s 0-mil TP TF TB ty s 0) with 0 in A0 by ring. set (P := mil TP TF TB ty s M-mil TP TF TB ty s 0) in *.
 pose proof (tau_S kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as TS. pose proof (tau_0 kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as T0. pose proof tm9_0 as t9.
 set (ta := tau TP TF TB ty s) in *. assert (Tl: forall a b, (a<b)%nat -> ta a<ta b). { intros a b H. induction b as [|b IH]. lia. pose proof (TS b). destruct (Nat.eq_dec a b) as [->|N]. lra. specialize (IH ltac:(lia)). lra. }
 assert (EP: P = (ta (M-1)%nat+ta M)/2). { unfold P,ta,tau. unfold mil at 1. replace (S (M-1)) with M by lia. replace (Z.of_nat (S M)) with (Z.of_nat M+1)%Z by lia. field. }
 assert (P1: ta (M-1)%nat<P<ta M) by (rewrite EP; pose proof (Tl (M-1)%nat M ltac:(lia)); lra).
 assert (Pp: 0<P). { destruct (Nat.eq_dec (M-1) 0) as [e0|e0]. rewrite e0 in P1. lra. pose proof (Tl 0%nat (M-1)%nat ltac:(lia)). lra. }
 pose proof (Qo_sol kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as So. set (f := Qo cP9 cF9 TP TF TB ty z s) in *.
 assert (Bf: forall t, bon (f t)) by (intro t; apply (So (t-1) (t+1)); lra). assert (n0: nul (f 0)) by (apply arret_nul; auto). assert (nP: nul (f P)) by (apply arret_nul; auto).
 assert (per: forall t, f (t+2*P) = f t). { intro t. replace (t+2*P) with (P+(t+P)) by ring. rewrite (sym_arret f _ So nP). replace (P-(t+P)) with (0-t) by ring. rewrite <- (sym_arret f _ So n0). f_equal. ring. }
 exists (mv 1 f),P,ta,(let_ kP9 kF9 ty). split. exact (Qo_glob kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
 split. exact Pp. split. { intro t. unfold memes_places; cbn [mv x1 y1 x2 y2 x3 y3]. rewrite per. repeat split. } split. exact A0. split. exact AM. split. exact T0. split. { intro i. pose proof (TS i). lra. } split. apply P1. split.
 { intros t Ht. unfold f. rewrite (tau_tous kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ t) by lra. fold ta. split; [|intros [i [_ E]]; now exists i]. intros [i E]. exists i. split; auto. destruct (Nat.lt_ge_cases i M) as [q|q]; auto. exfalso. destruct (Nat.eq_dec i M) as [->|N]. lra. pose proof (Tl M i ltac:(lia)). lra. }
 split. exact (tau_type kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
 intros i Hi. rewrite (let_double kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 KP9 KF9 ty Hb Hc z s HZ i). unfold ty. rewrite tyP_i by lia. rewrite mot_S. split.
 - intros [k Hk]. exists k. split; auto. destruct (Nat.lt_ge_cases k K) as [q|q]; auto. exfalso. destruct (Nat.eq_dec k K) as [->|N]. fold M in Hk. lia. pose proof (total_lt e K k ltac:(lia)). fold M in H. lia.
 - intros [k [_ Hk]]. now exists k. Qed.
Print Assumptions suites_dictees.
Print Assumptions listes_dictees.
