(* RESULTAT IX, suite : trois masses egales lachees sans vitesse, une suite d'entiers dictee a l'avance, et des mouvements qui restent bornes sans jamais se repeter.
   C'est la question 3 de arXiv 2612.31057 (18 decembre 2026) : « Are there bounded aperiodic brake orbits? ». Vocabulaire : Mouvement2.v, Perm2.v, Final2.v, debut de Repos9.v et de Borne9.v. *)
From Coq Require Import Reals ZArith Lra Lia List. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9 Listes9 Atlas9 DicteeLibre9 Atlas9b Borne9.
Open Scope R_scope.
Definition se_repete (e:nat->nat) := exists p, (1<=p)%nat /\ forall j, e (j+p)%nat = e j.
(* Il existe une borne M, la meme pour toutes les suites, telle que : pour toute suite infinie (e_k) d'entiers naturels, il existe une solution de la loi de Newton
   (masses 1, 1, 1), definie pour tout temps, sans collision, a l'arret a l'instant 0, dont toutes les coordonnees restent entre -M et M, et dont les alignements apres
   l'instant 0 se groupent en paquets de 265 + 16 e_0, puis 265 + 16 e_1, puis 265 + 16 e_2, ... Si les trois corps sont a l'arret a un autre instant, la suite se repete. *)
Theorem suites_bornees : exists M:R, forall e:nat->nat, exists (q:mouvement) (tau:nat->R) (L:nat->nat),
 solution_globale 1 1 1 q /\ arret q 0 /\ (forall t, borne_par M q t) /\ 0<tau 0%nat /\ (forall i, tau i<tau (S i)) /\ (forall t, 0<=t -> (aligne q t <-> exists i, tau i = t)) /\
 (forall i, type (L i) q (tau i)) /\ (forall i, L (S i) = L i <-> exists k, S i = total e k) /\ ((exists t, t<>0 /\ arret q t) -> se_repete e).
Proof. destruct atlas9b as [NP [NF [NB [TP [TF [TB [TM [HP [HF [HB [HR [UP [UF UB]]]]]]]]]]]]]. set (d := /IZR (2^12)). assert (d0: 0<d) by (apply Rinv_0_lt_compat,IZR_lt; reflexivity).
 exists (2*(1+Cb d TM)). intro e. set (ty := tyI (mot e)).
 assert (Hb: forall l, bon6 (ty l)) by (intro; apply tyI_bon; apply mot_bon). assert (Hc: forall l, comp6 (ty l) (ty (l+1)%Z)) by (intro; apply tyI_comp; [apply mot_0|apply mot_bon|apply mot_comp]).
 destruct (chaine_ex kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc) as [z [s HZ]].
 set (Q0 := Qo cP9 cF9 TP TF TB ty z s).
 pose proof (Qo_sol kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as So. fold Q0 in So.
 assert (Bf: forall t, bon (Q0 t)) by (intro t; apply (So (t-1) (t+1)); lra).
 assert (A0: arret (mv 1 Q0) 0). { pose proof (arret_o kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 ty Hb Hc z s HZ 0%nat) as A. replace (mil TP TF TB ty s 0-mil TP TF TB ty s 0) with 0 in A by ring. apply A. reflexivity. intro l. apply (tyI_sym (mot e)). apply mot_0. }
 assert (N0: nul (Q0 0)) by (apply arret_nul; auto).
 exists (mv 1 Q0),(tau TP TF TB ty s),(let_ kP9 kF9 ty).
 split. exact (Qo_glob kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
 split. exact A0.
 split. exact (borneG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 d TM d0 basP basF UP UF UB ty Hb Hc z s HZ N0).
 split. exact (tau_0 kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
 split. { intro i. pose proof (tau_S kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ i). pose proof tm9_0. lra. }
 split. exact (tau_tous kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
 split. exact (tau_type kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
 split. { intro i. rewrite (let_double kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 KP9 KF9 ty Hb Hc z s HZ i). unfold ty. rewrite tyI_n. apply mot_S. }
 intros [t [Ht A]]. assert (P: exists u, 0<u /\ arret (mv 1 Q0) u).
 { destruct (Rlt_le_dec 0 t) as [q|q]. now exists t. exists (-t). split. lra. apply nul_arret. pose proof (sym_arret Q0 0 So N0 (-t)) as Sy. replace (0- -t) with t in Sy by ring. rewrite Rplus_0_l in Sy. rewrite Sy. pose proof (arret_nul Q0 t (Bf t) A) as N. now rewrite nul_trv. }
 destruct P as [u [Hu Au]]. destruct (arret_apres kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 KP9 KF9 ty Hb Hc z s HZ u Hu eq_refl Au) as [l [l1 [l2 l3]]]. exact (deux_centres e l l1 l2 l3). Qed.
(* un mouvement qui se repete apres une duree T repasse par l'arret a l'instant T *)
Lemma periode_arret q T : solution_globale 1 1 1 q -> arret q 0 -> (forall t, memes_places q (t+T) t) -> arret q T.
Proof. intros So [[a1 b1] [[a2 b2] [a3 b3]]] Me. assert (Nw: forall t, newton 1 1 1 q t) by (intro t; apply (so_n _ _ _ _ _ (So (t-1)) t); lra).
 assert (D: forall (g v:R->R), (forall t, is_derive g t (v t)) -> (forall t, g (t+T) = g t) -> v T = v 0).
 { intros g v Hg Pe. assert (E: is_derive g 0 (v T)). { apply (is_derive_ext (fun t => g (t+T))). exact Pe. evar_last. apply (is_derive_comp g (fun t => t+T) 0 (v (0+T)) 1). apply Hg. auto_derive; auto. unfold scal; simpl; unfold mult; simpl. rewrite Rplus_0_l. ring. }
   rewrite <- (is_derive_unique _ _ _ E). exact (is_derive_unique _ _ _ (Hg 0)). }
 unfold arret. rewrite (D (x1 q) (vx1 q)),(D (y1 q) (vy1 q)),(D (x2 q) (vx2 q)),(D (y2 q) (vy2 q)),(D (x3 q) (vx3 q)),(D (y3 q) (vy3 q)); try (intro t; apply (Nw t)); try (intro t; apply (Me t)). auto. Qed.
(* Question 3 : il existe un mouvement sans collision, defini pour tout temps, qui part de l'arret, reste borne, ne se repete jamais, et n'est a l'arret a aucun autre instant. *)
Theorem borne_et_non_periodique : exists (q:mouvement) (M:R), solution_globale 1 1 1 q /\ arret q 0 /\ (forall t, borne_par M q t) /\
 (forall t, t<>0 -> ~arret q t) /\ (forall T, T<>0 -> ~forall t, memes_places q (t+T) t).
Proof. destruct suites_bornees as [M H]. destruct (H (fun k => match k with O => 1%nat | _ => O end)) as [q [tau [L [So [A0 [Bo [_ [_ [_ [_ [_ Pe]]]]]]]]]]]. exists q,M. split; auto. split; auto. split; auto.
 assert (NP: forall t, t<>0 -> ~arret q t). { intros t Ht A. destruct (Pe ltac:(now exists t)) as [p [p1 E]]. specialize (E O). destruct p as [|p]; [lia|]. cbn in E. discriminate. }
 split; auto. intros T HT Me. apply (NP T HT). now apply periode_arret. Qed.
Print Assumptions suites_bornees.
Print Assumptions borne_et_non_periodique.
