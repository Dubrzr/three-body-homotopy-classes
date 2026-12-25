(* TOUTES LES TRESSES DE TROIS ASTRES, CENTRE COMPRIS. Trois masses egales dans le plan, loi de Newton, energie -1, moment cinetique minuscule, aucune collision.
   Pour TOUTE suite finie u de 1, 2, 3 et TOUT echange de places p de meme parite que la longueur de u, il existe un entier D tel que, pour TOUT entier k, un mouvement
   se retrouve exactement, au bout d'un temps P, a un echange des trois corps pres (le corps p i ayant pris la place du corps i), avec une suite d'alignements qui devient u
   quand on efface les doublons, une fois retire un detour fixe f de 135 lettres, et des cotes qui ont tourne en tout de (D+6k) demi-tours.
   Juste avant le premier alignement compte, le triangle 123 tourne toujours dans le meme sens (aire negative). *)
From Coq Require Import Reals ZArith Lra Lia List Bool Arith. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Arc Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Vols6 Point6 Real9 Chemin9 Atlas9 Miroir10 Boucle10 Reseau10 Tour10 Reduit10 Infini10 Atlas10 Reduit11 Tour11 Figures11 Mots11 Atlas11 EtatJ ReseauJ MaillonJ ChaineJ BoucleJ LapT AssembleJ AtlasJP AtlasJF AtlasJY AtlasJZ AtlasJK. Require Import Reduit10 Reduit11.
Import ListNotations. Open Scope R_scope.
Theorem vraies_tresses : forall (u:list nat) (p:et3), six p -> Nat.even (length u) = paire p -> (forall a, In a u -> a = 1%nat \/ a = 2%nat \/ a = 3%nat) ->
 exists D:Z, forall k:Z, exists (j:R) (q:mouvement) (P:R) (v:list nat) (tau:Z->R) (e:Z->nat), Rabs j<=/IZR (2^100) /\ mouvj j q /\ 0<P /\ (forall t i, lt2 i -> px q (sg3 p i) (t+P) = px q i t /\ py q (sg3 p i) (t+P) = py q i t) /\ is_RInt (vang q) 0 P (IZR (D+6*k)*PI) /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (length v))%Z = tau l+P) /\ (forall l, type (e l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ e l = k) /\ (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\ (forall t, tau (-1)%Z<t<tau 0%Z -> sens q t<0) /\
 (forall l, e (l+Z.of_nat (length v))%Z = sg3 p (e l)) /\ (forall i, (i<length v)%nat -> e (Z.of_nat i) = nth i v 0%nat) /\ rl v (f_++u++map (sg3 p) (List.rev f_)).
Proof. destruct atlasPJ as [mP HP]. destruct atlasFJ as [NF [TF [hF [mF HF]]]]. destruct atlasBJ as [NB [TB [hB [mB HB]]]]. destruct atlasYJ as [NY [TY [hY [mY HY]]]]. destruct atlasZJ as [NZ [TZ [hZ [mZ HZ]]]]. destruct atlasKJ as [NK [TK [hK [mK HK]]]].
 exact (tresses_angle NF NY NZ NK NB TF TY TZ TK TB hF hY hZ hK hB mP mF mY mZ mK mB HP HF HB HY HZ HK). Qed.
Print Assumptions vraies_tresses.
