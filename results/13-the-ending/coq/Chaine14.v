(* In English: finitely many boxes, seen as an infinite chain whose other links are constant. The unique solution of the chain that starts at rest gives,
   through Fini14.v, a motion that leaves rest, follows a prescribed finite list of flights, and then loses one body for ever (fuite_). *)
(* Une chaine finie de boites, completee par des maillons constants, et le mouvement qui part de l'arret, suit la chaine, puis perd un corps pour toujours. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Repos9 Miroir10 Boucle10 Reseau10.
Require Import Evade14 Fini14. Import ListNotations. Open Scope R_scope.
(* ---- chaine ou l'on demande seulement que chaque maillon soit contractant ---- *)
Section Chaine.
Variable X:Type. Variables next prev:X->X. Hypotheses (NP:forall p, next (prev p) = p)(PN:forall p, prev (next p) = p).
Variable NN:X->v4->v4->R->i5->R. Hypothesis HC : forall p, contr (NN p).
Notation TX := (TX X next prev NN).
Lemma TX1c u : bo1 _ u -> bo1 _ (TX u). Proof. intros H [p i]. unfold Point6.TX. destruct i; apply HC; auto using ZZ_bx; apply H. Qed.
Lemma TX2c u v de : bo1 _ u -> bo1 _ v -> 0<=de -> (forall i, Rabs (u i-v i)<=de) -> forall i, Rabs (TX u i-TX v i)<=63/64*de.
Proof. intros Hu Hv d0 H [p i]. unfold Point6.TX. destruct i; apply HC; auto using ZZ_bx; try apply Hu; try apply Hv; try (intros [| | |]; unfold ZZ; apply H); apply H. Qed.
Theorem chaine_c : exists z s, solch X next NN z s.
Proof. destruct (fixe _ TX TX1c TX2c) as [u [B F]]. exists (ZZ X u),(fun p => u (p,F5)). constructor. intro p; now apply ZZ_bx. intro p; apply B.
 intros p i. pose proof (F (p,i)) as f1. pose proof (F (next p,i)) as f2. unfold Point6.TX in f1,f2. rewrite PN in f2. destruct i; cbn [own]; auto. Qed.
Lemma solch_fix_c z s : solch X next NN z s -> bo1 _ (co6 X z s) /\ forall q, TX (co6 X z s) q = co6 X z s q.
Proof. intros [a b c]. split. intros [p [| | | |]]; simpl; auto; apply a. intros [p i]. unfold Point6.TX. rewrite !ZZ_co. pose proof (c p i) as c1. pose proof (c (prev p) i) as c2. rewrite NP in c2. destruct i; cbn [co6 own] in *; auto. Qed.
Theorem chaine_c_unique z s z' s' : solch X next NN z s -> solch X next NN z' s' -> (forall p, z p = z' p) /\ forall p, s p = s' p.
Proof. intros H H'. destruct (solch_fix_c z s H) as [a b]. destruct (solch_fix_c z' s' H') as [a' b']. pose proof (fixe_unique _ TX TX2c _ _ a a' b b') as E. split; intro p. apply functional_extensionality. intros [| | |]. exact (E (p,F1)). exact (E (p,F2)). exact (E (p,F3)). exact (E (p,F4)). exact (E (p,F5)). Qed.
End Chaine.
(* deux chaines qui coincident longtemps ont des points tres proches *)
Section Pr.
Variables NN NN':Z->v4->v4->R->i5->R. Hypothesis HC : forall p, contr (NN p). Variables (z z':Z->v4)(s s':Z->R).
Hypotheses (HZ:solch Z (fun l => l+1)%Z NN z s)(HZ':solch Z (fun l => l+1)%Z NN' z' s').
Lemma pas_proche_c l de : NN l = NN' l -> 0<=de -> (forall i, Rabs (z l i-z' l i)<=de) -> (forall i, Rabs (z (l+1)%Z i-z' (l+1)%Z i)<=de) -> Rabs (s l-s' l)<=de ->
 forall i, Rabs (own (z l) (z (l+1)%Z) (s l) i-own (z' l) (z' (l+1)%Z) (s' l) i)<=63/64*de.
Proof. intros E d0 D1 D2 D3 i. destruct HZ as [a b d]. destruct HZ' as [a' b' d']. rewrite <- d,<- d',<- E. destruct (HC l) as [L _]. apply L; auto. Qed.
Lemma proche_c n : (forall l, (Z.abs l<=Z.of_nat n)%Z -> NN l = NN' l) -> forall j, (j<=n)%nat -> forall l, (Z.abs l<=Z.of_nat (n-j))%Z -> (forall i, Rabs (z l i-z' l i)<=2*(63/64)^j) /\ Rabs (s l-s' l)<=2*(63/64)^j.
Proof. intros E. induction j as [|j IH]; intros Hj l Hl.
 - destruct HZ as [a b d]. destruct HZ' as [a' b' d']. simpl pow. split. intro i. pose proof (a l i) as q. pose proof (a' l i) as q'. apply Rabs_le_between in q,q'. apply Rabs_le. lra. pose proof (b l) as q. pose proof (b' l) as q'. apply Rabs_le_between in q,q'. apply Rabs_le. lra.
 - assert (p0: 0<=2*(63/64)^j) by (pose proof (pow_lt (63/64) j ltac:(lra)); lra). destruct (IH ltac:(lia) l ltac:(lia)) as [a1 b1]. destruct (IH ltac:(lia) (l+1)%Z ltac:(lia)) as [a2 _]. destruct (IH ltac:(lia) (l-1)%Z ltac:(lia)) as [a3 b3].
   pose proof (pas_proche_c l _ (E l ltac:(lia)) p0 a1 a2 b1) as q. pose proof (pas_proche_c (l-1)%Z _ (E (l-1)%Z ltac:(lia)) p0 a3 ltac:(replace (l-1+1)%Z with l by lia; exact a1) b3) as q'. replace (l-1+1)%Z with l in q' by lia.
   replace (2*(63/64)^S j) with (63/64*(2*(63/64)^j)) by (simpl; ring). split; [|exact (q F5)]. intros [| | |]. exact (q F1). exact (q F2). exact (q' F3). exact (q' F4). Qed.
End Pr.
Lemma contr_0 : contr (fun _ _ _ _ => 0).
Proof. constructor. - intros. rewrite Rminus_diag_eq,Rabs_R0 by reflexivity. lra. - intros. rewrite Rabs_R0. lra. Qed.
Lemma contr_rN N : contr N -> contr (rN N).
Proof. intros [L IN]. constructor. - intros z z' t u u' s de Hz Hz' Ht Hu Hu' Hs d0 D1 D2 D3 i. unfold rN. apply L; auto using sw_bx; intros [| | |]; unfold sw; auto. - intros z z' t Hz Hz' Ht i. unfold rN. apply IN; auto using sw_bx. Qed.
Lemma rk_rk' k : rk (rk k) = k. Proof. destruct k as [|[|[|k]]]; reflexivity. Qed.
Lemma rN_rN' N : rN (rN N) = N.
Proof. apply functional_extensionality; intro z. apply functional_extensionality; intro z'. apply functional_extensionality; intro t. apply functional_extensionality; intro i. unfold rN. rewrite !sw_sw. now destruct i. Qed.
Lemma rvl_rvl' a : rvl (rvl a) = a. Proof. destruct a as [k g d N T]. unfold rvl. cbn [lk lg ld lN lT]. now rewrite rk_rk',!rC_rC,rN_rN'. Qed.
Lemma RR_rC' c z : RR (rC c z) = c (sw z). Proof. unfold rC. apply RR_RR. Qed.
Section Fu.
Variables (tm:R)(cE cF:v4->v4)(NB:v4->v4->R->i5->R)(TB:R->R)(H:list lien).
Hypotheses (t0m:0<tm)(ML:maillon tm 3 cE (rC cE) NB TB)(RL:retourne tm 3 cE (rC cE) NB TB)(CH:chem tm (rC cE) H cF)(H0:H<>[])(HF:forall z, bx z -> crit (S6 (cF z))).
Definition LBf := Li 3 cE (rC cE) NB TB.
Definition dm := Li 1 cE cE (fun _ _ _ _ => 0) (fun _ => tm).
Notation m := (length H).
(* l'arret au rang 0, la liste H, des maillons constants ; avant l'arret, la meme chose a l'envers *)
Definition at_ (l:Z) : lien := match l with Z0 => LBf | Zpos p => nth (Nat.pred (Pos.to_nat p)) H dm | Zneg p => rvl (nth (Nat.pred (Pos.to_nat p)) H dm) end.
Lemma at_p i : at_ (Z.of_nat (S i)) = nth i H dm. Proof. cbn [Z.of_nat at_]. now rewrite SuccNat2Pos.id_succ. Qed.
Lemma at_n i : at_ (-Z.of_nat (S i)) = rvl (nth i H dm). Proof. cbn [Z.of_nat Z.opp at_]. now rewrite SuccNat2Pos.id_succ. Qed.
Lemma cas3 l : l = 0%Z \/ (exists i, l = Z.of_nat (S i)) \/ exists i, l = (-Z.of_nat (S i))%Z.
Proof. destruct (Z.eq_dec l 0) as [E|N]; auto. right. destruct (Z_lt_dec 0 l). left. exists (Z.to_nat (l-1)). lia. right. exists (Z.to_nat (-l-1)). lia. Qed.
Lemma m1 : (0<m)%nat. Proof. destruct H; [congruence|simpl; lia]. Qed.
Lemma nHb i : (i<m)%nat -> bonl tm (nth i H dm) /\ (i = 0%nat -> lg (nth i H dm) = rC cE) /\ ((S i<m)%nat -> ld (nth i H dm) = lg (nth (S i) H dm)) /\ (S i = m -> ld (nth i H dm) = cF).
Proof. exact (chem_nth tm dm H _ _ CH i). Qed.
Lemma nth_c i : contr (lN (nth i H dm)).
Proof. destruct (Nat.lt_ge_cases i m) as [L|L]. apply (nHb i L). rewrite nth_overflow by exact L. exact contr_0. Qed.
Lemma HCl l : contr (lN (at_ l)).
Proof. destruct (cas3 l) as [->|[[i ->]|[i ->]]]. exact (proj1 ML). rewrite at_p. apply nth_c. rewrite at_n. cbn [rvl lN]. apply contr_rN,nth_c. Qed.
Lemma at_sym l : l<>0%Z -> at_ (-l)%Z = rvl (at_ l).
Proof. intro N. destruct (cas3 l) as [->|[[i ->]|[i ->]]]. congruence. rewrite at_n,at_p. reflexivity. rewrite Z.opp_involutive,at_p,at_n. now rewrite rvl_rvl'. Qed.
Notation nx := (fun l => l+1)%Z. Notation pv := (fun l => l-1)%Z.
Lemma npz' l : (l-1+1 = l)%Z. Proof. lia. Qed. Lemma pnz' l : (l+1-1 = l)%Z. Proof. lia. Qed.
Notation Sol := (solch Z nx (fun l => lN (at_ l))).
Lemma existe_f : exists z s, Sol z s. Proof. exact (chaine_c Z nx pv pnz' (fun l => lN (at_ l)) HCl). Qed.
Section S.
Variables (z:Z->v4)(s:Z->R). Hypothesis HS : Sol z s.
Lemma vol_0 : vol tm 3 (cE (z 0%Z)) (rC cE (z 1%Z)) (TB (s 0%Z)).
Proof. destruct ML as [_ F]. pose proof HS as [a b c]. apply F; auto. intro i. exact (c 0%Z i). Qed.
Lemma z_symf : (forall l, z l = sw (z (1-l)%Z)) /\ forall l, s l = s (-l)%Z.
Proof. apply (chaine_c_unique Z nx pv npz' (fun l => lN (at_ l)) HCl z s (fun l => sw (z (1-l)%Z)) (fun l => s (-l)%Z) HS).
 pose proof HS as [a b c]. constructor; auto. intro l. now apply sw_bx. intros l i. set (k := (-l)%Z). replace (1-(l+1))%Z with k by (unfold k; lia). replace (1-l)%Z with (k+1)%Z by (unfold k; lia).
 assert (El: l = (-k)%Z) by (unfold k; lia). destruct (Z.eq_dec k 0) as [K|K].
 - assert (l0: l = 0%Z) by lia. rewrite l0 at 1. cbn [at_ lN LBf]. rewrite K. change (0+1)%Z with 1%Z. apply RL; auto using sw_bx. pose proof vol_0 as V.
   apply vol_rev in V. rewrite RR_rC' in V. cbn [rk] in V. replace (RR (cE (z 0%Z))) with (rC cE (sw (z 0%Z))) in V by (unfold rC; now rewrite sw_sw). exact V.
 - rewrite El at 1. rewrite (at_sym k K). cbn [lN rvl]. unfold rN. rewrite !sw_sw. rewrite c. rewrite <- (own_sw (z k) (z (k+1)%Z)). now destruct i. Qed.
(* la suite des vols, a partir du vol central *)
Definition wn (i:nat) : v4 := match i with O => cE (z 0%Z) | S j => if Nat.ltb j m then lg (nth j H dm) (z (Z.of_nat (S j))) else cF (z (Z.of_nat (S j))) end.
Definition kn' (i:nat) : nat := lk (at_ (Z.of_nat i)). Definition Tn (i:nat) : R := lT (at_ (Z.of_nat i)) (s (Z.of_nat i)).
Lemma vol_n i : (i<S m)%nat -> vol tm (kn' i) (wn i) (wn (S i)) (Tn i).
Proof. pose proof m1 as m1'. pose proof HS as [a b c]. destruct i as [|j]; intro L; unfold kn',Tn,wn.
 - rewrite (proj2 (Nat.ltb_lt 0 m) m1'). destruct (nHb 0 m1') as [_ [q _]]. rewrite q by reflexivity. exact vol_0.
 - rewrite (proj2 (Nat.ltb_lt j m)) by lia. rewrite at_p. destruct (nHb j ltac:(lia)) as [[_ F] [_ [q1 q2]]]. assert (E: (if Nat.ltb (S j) m then lg (nth (S j) H dm) (z (Z.of_nat (S (S j)))) else cF (z (Z.of_nat (S (S j))))) = ld (nth j H dm) (z (Z.of_nat (S j)+1)%Z)).
   { replace (Z.of_nat (S (S j))) with (Z.of_nat (S j)+1)%Z by lia. destruct (Nat.ltb (S j) m) eqn:q. apply Nat.ltb_lt in q. now rewrite q1. apply Nat.ltb_ge in q. now rewrite q2 by lia. }
   rewrite E. apply F; auto. intro i. pose proof (c (Z.of_nat (S j)) i) as C. cbv beta in C. rewrite at_p in C. exact C. Qed.
Lemma kn2 i : lt2 (kn' i).
Proof. destruct (Nat.lt_ge_cases i (S m)) as [L|L]. apply (vol_n i L). unfold kn'. destruct i as [|j]. lia. rewrite at_p,nth_overflow by lia. now left. Qed.
Lemma Tn1 i : tm<=Tn i.
Proof. destruct (Nat.lt_ge_cases i (S m)) as [L|L]. apply (vol_n i L). unfold Tn. destruct i as [|j]. lia. rewrite at_p,nth_overflow by lia. cbn [lT dm]. lra. Qed.
Lemma wn1 : wn 1 = RR (wn 0).
Proof. unfold wn. rewrite (proj2 (Nat.ltb_lt 0 m) m1). destruct (nHb 0 m1) as [_ [q _]]. rewrite q by reflexivity. unfold rC. do 2 f_equal. change (Z.of_nat 1) with 1%Z. exact (eq_sym (proj1 z_symf 0%Z)). Qed.
Lemma crn : crit (S6 (wn (S m))).
Proof. unfold wn. rewrite (proj2 (Nat.ltb_ge m m)) by lia. apply HF. apply HS. Qed.
Lemma kn_deb i : (i<=S m)%nat -> deb6 kn' i = firstn i (3%nat::map lk H).
Proof. induction i as [|i IH]; intro L. reflexivity. cbn [deb6]. rewrite IH by lia. assert (E: kn' i = nth i (3%nat::map lk H) 0%nat). { unfold kn'. destruct i as [|j]. reflexivity. rewrite at_p. cbn [nth]. rewrite (nth_indep _ 0%nat (lk dm)) by (rewrite map_length; lia). now rewrite map_nth. }
 rewrite E. assert (Lk: (i<length (3%nat::map lk H))%nat) by (cbn [length]; rewrite map_length; lia). clear -Lk. revert Lk. generalize (3%nat::map lk H) as l. induction i as [|i IH]; intros l K; destruct l as [|x l]; simpl in K; try lia. reflexivity. cbn [firstn nth app]. f_equal. apply IH. lia. Qed.
Theorem suite_f : exists (G:R->etat) (c a:R), (forall A B, sol 1 G A B) /\ G 0 = S6 (cE (z 0%Z)) /\ nul (G (TB (s 0%Z)/2)) /\ (forall l, (l<=S m)%nat -> exists c a, c^2+a^2 = 1 /\ G (tt6 Tn l) = rot c a (act (firstn l (3%nat::map lk H)) (S6 (wn l)))) /\
 (forall l t, (l<S m)%nat -> tt6 Tn l<t<tt6 Tn (S l) -> aire (G t)<>0) /\ c^2+a^2 = 1 /\ forall t, tt6 Tn (S m)<=t -> exists y, G t = rot c a (act (3%nat::map lk H) y) /\ parti y (6+11/10*(t-tt6 Tn (S m))).
Proof. destruct (globale_f wn kn' Tn tm (S m) t0m kn2 Tn1 vol_n ltac:(lia) eq_refl wn1 crn) as [G [c [a [G1 [G2 [G3 [G4 [G5 [G6 G7]]]]]]]]].
 exists G,c,a. split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [|split; [exact G5|split; [exact G6|]]].
 - intros l L. destruct (G4 l L) as [c1 [a1 [e1 e2]]]. exists c1,a1. split; auto. rewrite e2,Pm_act,kn_deb by exact L. reflexivity.
 - intros t Ht. destruct (G7 t Ht) as [y [e1 e2]]. exists y. split; auto. rewrite e1,Pm_act,kn_deb by lia. rewrite firstn_all2; [reflexivity|]. cbn [length]. rewrite map_length. lia. Qed.
End S.
End Fu.
