(* In English: from rest, along every finite word u, to the escape of any body k. The boxes and flights of the excursion are hypotheses here (HE);
   Fin14.v replaces them by the certified ones. *)
(* De l'arret, le long de n'importe quelle suite u, jusqu'a l'ejection de n'importe quel corps k. *)
From Coq Require Import Reals ZArith Lra Lia List Bool Arith. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Arc Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Vols6 Point6 Real9 Chemin9 Repos9 Atlas9 Miroir10 Boucle10 Reseau10 Reduit10 Atlas10 Reduit11 Tour11 Figures11 Mots11 Atlas11.
Require Import Evade14 Fini14 Chaine14 Fuite14 Choix14. Import ListNotations. Open Scope R_scope.
Definition couple_ks : list nat := [2%nat].
Lemma T2_ : tous2 couple_ks. Proof. intros k [<-|[]]; right; now left. Qed.
Lemma lkK_eq : Mots11.lkK = map kK (seq 0 nK). Proof. vm_compute. reflexivity. Qed.
Section E.
Variables (nE:nat)(kE:nat->nat)(cE:nat->v4->v4)(NE:nat->v4->v4->R->i5->R)(TE:nat->R->R).
Hypotheses (HE:forall i, (i<nE)%nat -> maillon tm9 (kE i) (cE i) (cE (S i)) (NE i) (TE i))(BE:cE 0%nat = cP9 0%nat)(LE:map kE (seq 0 nE) = lkE)(HF:forall z, bx z -> crit (S6 (cE nE z))).
Variables (NP NF NY NZ NK:nat->v4->v4->R->i5->R)(NB:v4->v4->R->i5->R)(TP TF TY TZ TK:nat->R->R)(TB:R->R).
Hypotheses (HP:forall i, (i<nP)%nat -> maillon tm9 (kP9 i) (cP9 i) (cP9 (S i)) (NP i) (TP i))(HFr:forall i, (i<nF)%nat -> maillon tm9 (kF9 i) (cF9 i) (cF9 (S i)) (NF i) (TF i))
 (HB:maillon tm9 3 (cF9 nF) (rC (cF9 nF)) NB TB)(HR:retourne tm9 3 (cF9 nF) (rC (cF9 nF)) NB TB)
 (HY:forall i, (i<nY)%nat -> maillon tm9 (kY i) (cY i) (cY (S i)) (NY i) (TY i))(HZ:forall i, (i<nZ)%nat -> maillon tm9 (kZ i) (cZ i) (cZ (S i)) (NZ i) (TZ i))(HK:forall i, (i<nK)%nat -> maillon tm9 (kK i) (cK i) (cK (S i)) (NK i) (TK i)).
Definition MT := mot kP9 kF9 kY kZ kK nP nF nY nZ nK cP9 cF9 cY cZ cK NP NF NY NZ NK NB TP TF TY TZ TK TB.
Definition LFl := suite kF9 cF9 NF TF nF. Definition Al := List.rev (map rvl LFl). Definition LEl := suite kE cE NE TE nE.
Lemma MTa a : forall m b, MT m (a++b) = MT m a++MT (fin_m m a) b.
Proof. induction a as [|x a IH]; intros m b. reflexivity. cbn [app]. unfold MT in *. cbn [mot fin_m]. now rewrite IH,app_assoc. Qed.
Lemma MTk bs m : map lk (MT m bs) = motk lkP lkF lkY lkZ Mots11.lkK m bs. Proof. rewrite lkK_eq. exact (lk_mot kP9 kF9 kY kZ kK nP nF nY nZ nK cP9 cF9 cY cZ cK NP NF NY NZ NK NB TP TF TY TZ TK TB bs m). Qed.
Lemma MTc bs m : chem tm9 (base cP9 m) (MT m bs) (base cP9 (fin_m m bs)).
Proof. exact (mot_ok kP9 kF9 kY kZ kK nP nF nY nZ nK cP9 cF9 cY cZ cK NP NF NY NZ NK NB TP TF TY TZ TK TB tm9 HP HFr HB HY HZ HK eq_refl eq_refl eq_refl S0 S1 SY SZ eq_refl SK bs m). Qed.
Lemma cLF : chem tm9 (cP9 0%nat) LFl (cF9 nF). Proof. exact (chem_suite tm9 kF9 cF9 NF TF nF HFr). Qed.
Lemma cAl : chem tm9 (rC (cF9 nF)) Al (cP9 0%nat). Proof. pose proof (chem_rvl tm9 LFl _ _ cLF) as q. rewrite S0 in q. exact q. Qed.
Lemma cLE : chem tm9 (cP9 0%nat) LEl (cE nE). Proof. pose proof (chem_suite tm9 kE cE NE TE nE HE) as q. rewrite BE in q. exact q. Qed.
Lemma kAl : map lk Al = List.rev (map rk lkF). Proof. unfold Al. rewrite lk_rvl. unfold LFl. now rewrite lk_suite. Qed.
Lemma kLE : map lk LEl = lkE. Proof. unfold LEl. now rewrite lk_suite. Qed.
Lemma nZ_n : (0<nF)%nat. Proof. unfold nF. lia. Qed.
Lemma Al0 : Al<>[]. Proof. intro E. apply (f_equal (@length _)) in E. unfold Al,LFl,suite in E. rewrite rev_length,!map_length,seq_length in E. pose proof nZ_n. simpl in E. lia. Qed.
(* le chemin entier *)
Definition HH_ (u:list nat)(k:nat) : list lien := Al++MT false (blocs u k)++LEl.
Lemma HH_c u k : lettre k -> (forall a, In a u -> lettre a) -> chem tm9 (rC (cF9 nF)) (HH_ u k) (cE nE).
Proof. intros Hk H. apply (chem_app tm9 _ _ (cP9 0%nat)). exact cAl. apply (chem_app tm9 _ _ (cP9 0%nat)). pose proof (MTc (blocs u k) false) as q. rewrite (proj1 (blocs_ok u k Hk H)) in q. exact q. exact cLE. Qed.
Lemma HH_k u k : map lk (HH_ u k) = kchemin u k. Proof. unfold HH_,kchemin. rewrite !map_app,kAl,kLE,MTk. reflexivity. Qed.
Lemma HH_0 u k : HH_ u k<>[]. Proof. unfold HH_. intro E. apply app_eq_nil in E. exact (Al0 (proj1 E)). Qed.
Theorem ejection_ : forall (u:list nat)(k:nat), lettre k -> (forall a, In a u -> lettre a) -> exists (q:mouvement)(tau:nat->R)(v:list nat)(m:nat), length v = S m /\ solution_globale 1 1 1 q /\ arret q 0 /\ sens q 0<>0 /\ 0<tau 0%nat /\
 (forall i, (i<m)%nat -> tau i<tau (S i)) /\ (forall i, (i<=m)%nat -> type (nth i v 0%nat) q (tau i)) /\ (forall t j, 0<=t<=tau m -> type j q t -> exists i, (i<=m)%nat /\ tau i = t /\ nth i v 0%nat = j) /\ rl v u /\ s_echappe q k (tau m).
Proof. intros u k Hk Hu. pose proof (HH_c u k Hk Hu) as CH. pose proof (HH_0 u k) as H0. destruct (existe_f tm9 (cF9 nF) (cE nE) NB TB (HH_ u k) HB CH) as [z [s HS]].
 destruct (mouvement_f tm9 (cF9 nF) (cE nE) NB TB (HH_ u k) tm9_0 HB HR CH H0 HF couple_ks z s T2_ HS) as [q [Q [tau [_ [_ [_ [F1 [F2 [F3 [F4 [F5 [F6 [F7 F8]]]]]]]]]]]]].
 exists q,tau,(lu (HH_ u k) couple_ks),(length (HH_ u k)). split. apply lu_len. repeat (split; [assumption|]). unfold lu. rewrite HH_k in *. change (im3 couple_ks) with (1,3,2)%nat in *. destruct (lecture_f u k Hk Hu) as [L1 [a [c L2]]]. split. exact L1. rewrite L2 in F8. exact F8. Qed.
End E.
