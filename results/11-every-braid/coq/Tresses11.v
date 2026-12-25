(* TOUTES LES TRESSES DE TROIS ASTRES, A UNE ROTATION PRES. Trois masses egales dans le plan, loi de Newton, moment cinetique nul, aucune collision.
   Pour TOUTE suite finie u de 1, 2, 3 et TOUT echange de places p des trois corps, de meme parite que la longueur de u, il existe un mouvement qui, au bout d'un temps P,
   se retrouve identique a lui-meme a une rotation pres, le corps p i ayant pris la place du corps i, et dont la suite d'alignements devient u quand on efface les doublons. *)
From Coq Require Import Reals ZArith Lra Lia List Bool Arith. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Arc Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Vols6 Point6 Real9 Chemin9 Atlas9 Miroir10 Boucle10 Reseau10 Tour10 Reduit10 Infini10 Atlas10 Reduit11 Tour11 Figures11 Mots11 Atlas11.
Import ListNotations. Open Scope R_scope.
Lemma lkK_ok : Mots11.lkK = map kK (seq 0 nK). Proof. vm_compute. reflexivity. Qed.
Theorem toutes_les_tresses : forall (u:list nat) (p:et3), six p -> Nat.even (length u) = paire p -> (forall a, In a u -> a = 1%nat \/ a = 2%nat \/ a = 3%nat) ->
 exists (q:mouvement) (P a:R) (v:list nat) (tau:Z->R) (e:Z->nat), solution_globale 1 1 1 q /\ 0<P /\ releve q P a (sg3 p) /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (length v))%Z = tau l+P) /\ (forall l, type (e l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ e l = k) /\
 (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\
 (forall l, e (l+Z.of_nat (length v))%Z = sg3 p (e l)) /\ (forall i, (i<length v)%nat -> e (Z.of_nat i) = nth i v 0%nat) /\ se_reduit_p (sg3 p) v u.
Proof. destruct atlas9 as [NP [NF [NB [TP [TF [TB [HP [HF [HB _]]]]]]]]]. destruct atlasY as [NY [TY HY]]. destruct atlasZ as [NZ [TZ HZ]]. destruct atlasK as [NK [TK HK]].
 exact (reseau_perm kP9 kF9 kY kZ kK nP nF nY nZ nK cP9 cF9 cY cZ cK NP NF NY NZ NK NB TP TF TY TZ TK TB tm9 tm9_0 HP HF HB HY HZ HK eq_refl eq_refl eq_refl S0 S1 SY SZ eq_refl SK bl f_ mots_ok (fun a Ha => proj1 (fin_ok a Ha)) (fun a Ha => proj2 (fin_ok a Ha)) ex ex_ok (fun p Hp => proj1 (ex_noms p Hp)) (fun p Hp => proj2 (ex_noms p Hp)) f_ne). Qed.
Print Assumptions toutes_les_tresses.
