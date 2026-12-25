(* RESULTAT IX : trois masses egales lachees sans vitesse, une infinite de mouvements periodiques sans collision.
   Le vocabulaire (solution_globale, arret, memes_places, aligne) est defini dans Mouvement2.v, Final2.v et au debut de Repos9.v. *)
From Coq Require Import Reals ZArith Lra Lia List. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Final2 Repos9 Chemin9 Atlas9.
Open Scope R_scope.
(* Pour tout entier n, trois masses egales a 1 suivent la loi de Newton pour tout temps, sans collision ;
   elles sont toutes les trois a l'arret a l'instant 0 et a l'instant P, et jamais entre les deux ;
   chaque corps repasse par les memes places apres la duree 2P ;
   entre ces deux arrets, les trois corps sont alignes exactement 265+16n fois. *)
Theorem chutes_libres_periodiques : forall n:nat, exists (q:mouvement) (P:R),
 solution_globale 1 1 1 q /\ 0<P /\ (forall t, memes_places q (t+2*P) t) /\ arret q 0 /\ arret q P /\ (forall t, 0<t<P -> ~arret q t) /\
 exists tau:nat->R, 0<tau 0%nat /\ (forall i, tau i<tau (S i)) /\ tau (264+16*n)%nat<P /\ forall t, 0<=t<=P -> (aligne q t <-> exists i, (i<265+16*n)%nat /\ tau i = t).
Proof. intro n. destruct atlas9 as [NP [NF [NB [TP [TF [TB [HP [HF [HB HR]]]]]]]]].
 pose proof (chute_n kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 KP9 KF9 n) as H.
 replace (mR n) with (265+16*n)%nat in H by (unfold mR,nF; lia). replace (265+16*n-1)%nat with (264+16*n)%nat in H by lia. exact H. Qed.
Print Assumptions chutes_libres_periodiques.
