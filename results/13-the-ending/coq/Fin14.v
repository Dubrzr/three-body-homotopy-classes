(* In English: the hypotheses of Ejection14.v and Imprevu14.v are discharged with the certified flights. *)
(* Les deux theoremes, avec tous les vols controles par le calcul. *)
From Coq Require Import Reals ZArith Lra Lia List Bool Arith. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Num Suite Flot Code Arc Sym Ballet Code6 Depart6 Vol6 Fam6 Lien6 Appli6 Norm6 Forme6 Vols6 Point6 Real9 Chemin9 Repos9 Borne9 Sensible9 Don9 Atlas9 Atlas9b Atlas9c Miroir10 Boucle10 Reseau10 Reduit10 Atlas10 Reduit11 Tour11 Figures11 Mots11 Atlas11.
Require Import Evade14 Fuite14 Choix14 Ejection14 Voisin14 Imprevu14 AtlasYZ14 AtlasE Sortie14. Require FreinsInf13. Import ListNotations. Open Scope R_scope.
Lemma LE_ : map kE (seq 0 nE) = lkE. Proof. vm_compute. reflexivity. Qed.
Lemma HF_ z : bx z -> crit (S6 (cE_ nE z)). Proof. exact (derniere_boite z). Qed.
Theorem ejection : forall (u:list nat)(k:nat), lettre k -> (forall a, In a u -> lettre a) -> exists (q:mouvement)(tau:nat->R)(v:list nat)(m:nat), length v = S m /\ solution_globale 1 1 1 q /\ arret q 0 /\ sens q 0<>0 /\ 0<tau 0%nat /\
 (forall i, (i<m)%nat -> tau i<tau (S i)) /\ (forall i, (i<=m)%nat -> type (nth i v 0%nat) q (tau i)) /\ (forall t j, 0<=t<=tau m -> type j q t -> exists i, (i<=m)%nat /\ tau i = t /\ nth i v 0%nat = j) /\ rl v u /\ s_echappe q k (tau m).
Proof. destruct atlas9 as [NP [NF [NB [TP [TF [TB [HP [HF [HB HR]]]]]]]]]. destruct atlasY as [NY [TY HY]]. destruct atlasZ as [NZ [TZ HZ]]. destruct atlasK as [NK [TK HK]]. destruct atlasE as [NE [TE HE]].
 exact (ejection_ nE kE cE_ NE TE HE eq_refl LE_ HF_ NP NF NY NZ NK NB TP TF TY TZ TK TB HP HF HB HR HY HZ HK). Qed.
Theorem imprevisible : exists M:R, forall u:nat->nat, (forall i, lettre (u i)) -> exists (q:mouvement) (tau:Z->R) (e:Z->nat) (kk:nat->nat), solution_globale 1 1 1 q /\ arret q 0 /\ energie 1 1 1 q 0 = -1 /\ sens q 0<>0 /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, type (e l) q (tau l)) /\ (forall t j, type j q t -> exists l, tau l = t /\ e l = j) /\ (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\ tau (-1)%Z<0<tau 0%Z /\
 (forall n, (kk n<kk (S n))%nat) /\ (forall n, rl (FreinsInf13.segm e (kk n)) (map u (seq 0 n)++List.rev f_)) /\ (forall t, borne_par M q t) /\
 forall (eps:R)(k:nat), 0<eps -> lettre k -> exists (q':mouvement)(T:R), solution_globale 1 1 1 q' /\ arret q' 0 /\ energie 1 1 1 q' 0 = -1 /\ departs_voisins eps q q' /\ 0<T /\ s_echappe q' k T.
Proof. destruct atlas9c as [NP [NF [NB [TP [TF [TB [TM [a [b [HP [HF [HB [HR [UP [UF [UB AF]]]]]]]]]]]]]]]]. destruct atlasYb as [NY [TY [BY [HY UY]]]]. destruct atlasZb as [NZ [TZ [BZ [HZ UZ]]]]. destruct atlasK as [NK [TK HK]]. destruct atlasE as [NE [TE HE]].
 set (TM' := Rmax TM (Rmax BY BZ)). assert (m1: TM<=TM') by apply Rmax_l. assert (m2: BY<=TM') by (eapply Rle_trans; [apply Rmax_l|apply Rmax_r]). assert (m3: BZ<=TM') by (eapply Rle_trans; [apply Rmax_r|apply Rmax_r]).
 assert (d0: 0</IZR (2^12)) by (apply Rinv_0_lt_compat,IZR_lt; reflexivity).
 exact (imprevu nE kE cE_ NE TE HE eq_refl LE_ HF_ NP NF NY NZ NK NB TP TF TY TZ TK TB HP HF HB HR HY HZ HK (/IZR (2^12)) TM' a b d0 (fun i Hi z Hz => basP i z Hi Hz) (fun i Hi z Hz => basF i z Hi Hz) (fun i Hi z Hz => basY i z Hi Hz) (fun i Hi z Hz => basZ i z Hi Hz)
   (fun i t Hi Ht => Rle_trans _ _ _ (UP i t Hi Ht) m1) (fun i t Hi Ht => Rle_trans _ _ _ (UF i t Hi Ht) m1) (fun i t Hi Ht => Rle_trans _ _ _ (UY i t Hi Ht) m2) (fun i t Hi Ht => Rle_trans _ _ _ (UZ i t Hi Ht) m3) (fun t Ht => Rle_trans _ _ _ (UB t Ht) m1) AF). Qed.
