(* RESULTAT IX, suite : le nombre N(k) de mouvements periodiques partis de l'arret qui ont k alignements entre deux arrets consecutifs croit au moins exponentiellement le long des k = 265 + 578 m : N(265 + 578 m) >= 2^m.
   Vocabulaire : Mouvement2.v, Perm2.v, Final2.v, debut de Repos9.v. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9 Listes9 Atlas9 DicteeLibre9 Atlas9b Borne9 Bornes9 Sensible9.
Open Scope R_scope.
(* le mot de bits b_0 b_1 b_2 ... donne la suite 0, puis (1,2) si b_i est faux et (2,1) si b_i est vrai *)
Definition code (b:nat->bool) (j:nat) : nat := match j with O => 0%nat | S j => if Bool.eqb (Nat.even j) (b (Nat.div2 j)) then 2%nat else 1%nat end.
Lemma code_1 b j : (1<=j)%nat -> (1<=code b j<=2)%nat. Proof. destruct j as [|j]. lia. intros _. cbn [code]. destruct (Bool.eqb _ _); lia. Qed.
Lemma code_paire b i : (code b (2*i+1)+code b (2*i+2) = 3)%nat.
Proof. replace (2*i+1)%nat with (S (2*i)) by lia. replace (2*i+2)%nat with (S (S (2*i))) by lia. cbn [code]. rewrite Nat.even_mul,Nat.div2_double. replace (Nat.even (S (2*i))) with false by (symmetry; rewrite Nat.even_succ,Nat.odd_mul; reflexivity). rewrite Nat.div2_succ_double. cbn [Nat.even orb]. destruct (b i); reflexivity. Qed.
Lemma code_lu b i : code b (2*i+1) = if b i then 2%nat else 1%nat.
Proof. replace (2*i+1)%nat with (S (2*i)) by lia. cbn [code]. rewrite Nat.even_mul,Nat.div2_double. cbn [Nat.even orb]. destruct (b i); reflexivity. Qed.
Lemma total_pair b m : total (code b) (2*m) = (265+578*m)%nat.
Proof. induction m as [|m IH]. reflexivity. replace (2*S m)%nat with (S (S (2*m))) by lia. cbn [total]. rewrite IH. pose proof (code_paire b m) as C. replace (2*m+1)%nat with (S (2*m)) in C by lia. replace (2*m+2)%nat with (S (S (2*m))) in C by lia. lia. Qed.
(* les m premiers bits se lisent sur les places des doublons *)
Lemma lecture m b b' : (forall x, (exists k, (k<2*m)%nat /\ x = total (code b) k) <-> exists k, (k<2*m)%nat /\ x = total (code b') k) -> forall i, (i<m)%nat -> b i = b' i.
Proof. intros H. assert (T: forall k, (k<2*m)%nat -> total (code b) k = total (code b') k).
 { assert (K: forall c d, (forall x, (exists k, (k<2*m)%nat /\ x = total (code c) k) -> exists k, (k<2*m)%nat /\ x = total (code d) k) -> forall k, (k<2*m)%nat -> (forall j, (j<k)%nat -> total (code c) j = total (code d) j) -> (total (code d) k<=total (code c) k)%nat).
   { intros c d F k Hk Q. destruct (F (total (code c) k) ltac:(now exists k)) as [j [j1 j2]]. destruct (Nat.lt_ge_cases j k) as [q|q]. pose proof (total_lt (code c) j k q) as h. rewrite (Q j q) in h. lia. destruct (Nat.eq_dec j k) as [->|n]. lia. pose proof (total_lt (code d) k j ltac:(lia)). lia. }
   intro k. induction k as [k IH] using lt_wf_ind. intro Hk. pose proof (K b b' (fun x => proj1 (H x)) k Hk (fun j q => IH j q ltac:(lia))). pose proof (K b' b (fun x => proj2 (H x)) k Hk (fun j q => eq_sym (IH j q ltac:(lia)))). lia. }
 intros i Hi. pose proof (T (2*i)%nat ltac:(lia)) as a. pose proof (T (S (2*i)) ltac:(lia)) as c. cbn [total] in c. rewrite a in c. assert (E: code b (S (2*i)) = code b' (S (2*i))) by lia. replace (S (2*i)) with (2*i+1)%nat in E by lia. rewrite !code_lu in E. destruct (b i),(b' i); auto; discriminate. Qed.
(* lu depuis l'autre bout, le premier paquet compte au moins 281 alignements, et non 265 *)
Lemma autre_bout m b : (1<=m)%nat -> (281<=265+578*m-total (code b) (2*m-1))%nat.
Proof. intro H. rewrite <- (total_pair b m). replace (2*m)%nat with (S (2*m-1)) at 1 by lia. cbn [total]. pose proof (code_1 b (S (2*m-1)) ltac:(lia)). lia. Qed.
(* les positions des vols qui passent par l'arret, dans une periode *)
Section Lb.
Variables (e:nat->nat) (K:nat). Hypotheses (e0:e 0%nat = 0%nat)(e1:forall j, (1<=j)%nat -> (1<=e j)%nat).
Notation M := (debut e (S K)).
Notation ty := (tyP (mot e) M).
Lemma db1 : debut e 1 = 265%nat. Proof. cbn [debut]. rewrite e0. unfold mR,nF. lia. Qed.
Lemma ecart_db j j' : (1<=j)%nat -> (j<j')%nat -> (debut e j+281<=debut e j')%nat.
Proof. intros H H'. pose proof (debut_lt e j j' H') as q. pose proof (e1 j H). unfold mR,nF in q. lia. Qed.
Lemma wMe : mot e M = LB. Proof. apply mot_LB. now exists (S K). Qed.
Lemma M1e : (1<=M)%nat. Proof. pose proof (debut_lt e 0 (S K) ltac:(lia)) as q. pose proof (mR1 (e 0%nat)). lia. Qed.
Lemma ty_bas (x:nat) : (x<=M)%nat -> (ty (Z.of_nat x) = LB <-> exists j, x = debut e j).
Proof. intro H. rewrite (tyP_i (mot e) (debut e (S K)) M1e x H). apply mot_LB. Qed.
Lemma ty_haut (x:nat) : (M<=x<=2*M)%nat -> (ty (Z.of_nat x) = LB <-> exists j, (2*M-x)%nat = debut e j).
Proof. intro H. rewrite (tyP_i2 (mot e) (eq_refl) M M1e wMe x H). rewrite rv_eq_LB. apply mot_LB. Qed.
(* pas deux vols LB a distance 265 loin des bouts *)
Lemma pas265 (x:nat) : (265<=x)%nat -> (x+265<2*M)%nat -> ty (Z.of_nat x) = LB -> ty (Z.of_nat (x+265)) = LB -> (x+265<2*M-265)%nat -> False.
Proof. intros H1 H2 A B H3. pose proof db1 as d1. assert (P: forall j, (265<=debut e j)%nat -> (1<=j)%nat) by (intros [|j] h; [cbn in h; lia|lia]).
 destruct (Nat.le_gt_cases (x+265) M) as [q|q].
 - apply ty_bas in A; [|lia]. apply ty_bas in B; [|lia]. destruct A as [j Hj]. destruct B as [j' Hj']. assert (j1: (1<=j)%nat) by (apply P; lia). destruct (Nat.lt_trichotomy j j') as [r|[r|r]]. pose proof (ecart_db j j' j1 r). lia. subst j'. lia. pose proof (debut_lt e j' j r). lia.
 - apply ty_haut in B; [|lia]. destruct B as [j' Hj']. destruct (Nat.le_gt_cases M x) as [q'|q'].
   + apply ty_haut in A; [|lia]. destruct A as [j Hj]. assert (j1: (1<=j')%nat) by (apply P; lia). destruct (Nat.lt_trichotomy j' j) as [r|[r|r]]. pose proof (ecart_db j' j j1 r). lia. subst j'. lia. pose proof (debut_lt e j j' r). lia.
   + apply ty_bas in A; [|lia]. destruct A as [j Hj]. assert (j1: (1<=j)%nat) by (apply P; lia). assert (j1': (1<=j')%nat) by (apply P; lia).
     assert (r: (j<S K)%nat). { destruct (Nat.lt_trichotomy j (S K)) as [r|[r|r]]; auto. subst j. lia. pose proof (debut_lt e (S K) j r). lia. }
     pose proof (ecart_db j (S K) j1 r). lia. Qed.
End Lb.
(* Soit m un entier et b une suite de bits. Il existe un mouvement de trois masses egales, solution de la loi de Newton pour tout temps, sans collision, d'energie -1, a l'arret aux instants 0 et P et
   jamais entre les deux, qui repasse par les memes places apres la duree 2P, avec exactement 265 + 578 m alignements entre ces deux arrets consecutifs. Entre ces arrets, le meme corps se retrouve au
   milieu deux fois de suite exactement apres total e 0, total e 1, ..., total e (2m-1) alignements, ou e = code b : e_0 = 0, et (e_(2i+1), e_(2i+2)) vaut (2,1) si le bit b_i est vrai, (1,2) sinon.
   Consequence, tiree a la main : N(265 + 578 m) >= 2^m. Les arrets sont exactement les multiples de P. Une similitude, un miroir, un echange des corps, un decalage ou un renversement du temps envoie donc
   la liste des places des doublons entre 0 et P sur elle-meme ou sur la liste lue depuis l'autre bout. Le premier paquet compte 265 alignements depuis un bout, au moins 281 depuis l'autre
   (autre_bout) : le mouvement dit par quel bout lire, et la liste donne les m premiers bits (lecture). Les 2^m mots de m bits donnent donc 2^m mouvements differents. *)
Theorem croissance_exponentielle : forall (m:nat) (b:nat->bool), exists (q:mouvement) (P:R) (tau:nat->R) (L:nat->nat),
 solution_globale 1 1 1 q /\ arret q 0 /\ energie 1 1 1 q 0 = -1 /\ 0<P /\ arret q P /\ (forall t, 0<t<P -> ~arret q t) /\ (forall t, memes_places q (t+2*P) t) /\
 0<tau 0%nat /\ (forall i, tau i<tau (S i)) /\ tau (264+578*m)%nat<P /\ (forall t, 0<=t<=P -> (aligne q t <-> exists i, (i<265+578*m)%nat /\ tau i = t)) /\ (forall i, type (L i) q (tau i)) /\
 (forall i, (S i<265+578*m)%nat -> (L (S i) = L i <-> exists k, (k<2*m)%nat /\ S i = total (code b) k)).
Proof. intros m b. destruct atlas9 as [NP [NF [NB [TP [TF [TB [HP [HF [HB HR]]]]]]]]]. set (e := code b). assert (e0: e 0%nat = 0%nat) by reflexivity. assert (e1: forall j, (1<=j)%nat -> (1<=e j)%nat) by (intros j Hj; apply (code_1 b j Hj)).
 set (M := debut e (S (2*m))). assert (MV: M = (265+578*m)%nat) by (unfold M; rewrite total_debut; apply total_pair). assert (wM: mot e M = LB) by apply wMe. assert (M1: (1<=M)%nat) by (rewrite MV; lia). set (ty := tyP (mot e) M).
 assert (Hb: forall l, bon6 (ty l)) by (intro; apply tyP_bon; apply mot_bon). assert (Hc: forall l, comp6 (ty l) (ty (l+1)%Z)) by (intro; apply tyP_comp; auto using mot_0,mot_bon,mot_comp).
 destruct (chaine_ex kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc) as [z [s HZ]].
 assert (y0: forall l, ty (2*Z.of_nat 0-l)%Z = rv6 (ty l)) by (intro l; apply tyP_sym; auto using mot_0). assert (yM: forall l, ty (2*Z.of_nat M-l)%Z = rv6 (ty l)) by (intro l; apply tyP_symM; auto using mot_0).
 assert (t0: ty (Z.of_nat 0) = LB) by (unfold ty; rewrite tyP_i by lia; apply mot_0). assert (tM: ty (Z.of_nat M) = LB) by (unfold ty; rewrite tyP_i by lia; exact wM).
 pose proof (arret_o kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 ty Hb Hc z s HZ 0%nat t0 y0) as A0. pose proof (arret_o kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 ty Hb Hc z s HZ M tM yM) as AM.
 replace (mil TP TF TB ty s 0-mil TP TF TB ty s 0) with 0 in A0 by ring. set (P := mil TP TF TB ty s M-mil TP TF TB ty s 0) in *.
 pose proof (tau_S kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as TS. pose proof (tau_0 kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as T0. pose proof tm9_0 as t9.
 set (ta := tau TP TF TB ty s) in *. assert (Tl: forall a b, (a<b)%nat -> ta a<ta b). { intros a' b' H. induction b' as [|b' IH]. lia. pose proof (TS b'). destruct (Nat.eq_dec a' b') as [->|n]. lra. specialize (IH ltac:(lia)). lra. }
 assert (EP: P = (ta (M-1)%nat+ta M)/2). { unfold P,ta,tau. unfold mil at 1. replace (S (M-1)) with M by lia. replace (Z.of_nat (S M)) with (Z.of_nat M+1)%Z by lia. field. }
 assert (P1: ta (M-1)%nat<P<ta M) by (rewrite EP; pose proof (Tl (M-1)%nat M ltac:(lia)); lra).
 assert (Pp: 0<P). { pose proof (Tl 0%nat (M-1)%nat ltac:(lia)). lra. }
 pose proof (Qo_sol kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as So. set (f := Qo cP9 cF9 TP TF TB ty z s) in *.
 assert (Bf: forall t, bon (f t)) by (intro t; apply (So (t-1) (t+1)); lra). assert (n0: nul (f 0)) by (apply arret_nul; auto). assert (nP: nul (f P)) by (apply arret_nul; auto).
 assert (per: forall t, f (t+2*P) = f t). { intro t. replace (t+2*P) with (P+(t+P)) by ring. rewrite (sym_arret f _ So nP). replace (P-(t+P)) with (0-t) by ring. rewrite <- (sym_arret f _ So n0). f_equal. ring. }
 (* pas d'arret entre les deux *)
 assert (NA: forall t, 0<t<P -> ~arret (mv 1 f) t).
 { intros t Ht A. set (x := mil TP TF TB ty s 0+t). assert (Nx: nul (Qz cP9 cF9 TP TF TB ty z s x)) by (apply (arret_nul f t); [apply Bf|exact A]).
   pose proof (mil0 kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as m0. pose proof (tziG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as TI.
   pose proof (tz_leG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as TL. set (tzz := tz TP TF TB ty s) in *.
   destruct (decoupe tzz tm9 tm9_0 TI x) as [l Lx]. assert (z0: tzz 0%Z = 0) by reflexivity.
   assert (l0: (0<=l)%Z). { destruct (Z_le_dec 0 l) as [q|q]; auto. exfalso. pose proof (TL (l+1)%Z 0%Z ltac:(lia)) as q'. unfold x in Lx. lra. }
   pose proof (ecart kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ x l Nx l0 Lx 0) as E. fold tzz in E. replace (l+1+Z.of_nat 0)%Z with (l+1)%Z in E by lia. replace (l-Z.of_nat 0)%Z with l in E by lia.
   destruct (centre_LB kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 KP9 KF9 ty Hb Hc z s HZ x l Nx l0 Lx) as [l2 l3].
   assert (l1: l<>0%Z). { intros ->. unfold x,mil in E. fold tzz in E. change (Z.of_nat 0) with 0%Z in E. change (0+1)%Z with 1%Z in E. lra. }
   assert (lM: (l<Z.of_nat M)%Z). { destruct (Z_lt_le_dec l (Z.of_nat M)) as [q|q]; auto. exfalso. pose proof (TL _ _ q) as q1. pose proof (TL (Z.of_nat M+1)%Z (l+1)%Z ltac:(lia)) as q2. unfold P,mil in Ht. unfold x,mil in E. fold tzz in Ht,E. lra. }
   set (n := Z.to_nat l). assert (ln: l = Z.of_nat n) by lia. rewrite ln in l2,l3. assert (nM: (n<M)%nat) by lia. pose proof (db1 e e0) as d1.
   destruct (proj1 (ty_bas e (2*m) e0 n ltac:(fold M; lia)) l2) as [j Hj]. assert (n265: (265<=n)%nat). { destruct j as [|j]. cbn in Hj. lia. destruct (Nat.eq_dec j 0) as [->|jn]. lia. pose proof (debut_lt e 1 (S j) ltac:(lia)). lia. }
   assert (u265: ty (Z.of_nat 265) = LB) by (apply (ty_bas e (2*m) e0 265); [fold M; lia|exists 1%nat; now symmetry]).
   assert (v1: ty (Z.of_nat (2*n)) = LB). { replace (Z.of_nat (2*n)) with (Z.of_nat n+Z.of_nat n)%Z by lia. apply (proj2 (l3 n)). replace (Z.of_nat n-Z.of_nat n)%Z with (Z.of_nat 0) by lia. exact t0. }
   assert (v2: ty (Z.of_nat (2*n-265)) = LB). { replace (Z.of_nat (2*n-265)) with (Z.of_nat n+Z.of_nat (n-265))%Z by lia. apply (proj2 (l3 (n-265)%nat)). replace (Z.of_nat n-Z.of_nat (n-265))%Z with (Z.of_nat 265) by lia. exact u265. }
   (* 2n est a distance au moins 265 du bout 2M *)
   assert (v3: (2*n<2*M-265)%nat). { destruct (Nat.lt_ge_cases (2*n) (2*M-265)) as [q|q]; auto. exfalso. destruct (proj1 (ty_haut e (2*m) e0 (2*n) ltac:(fold M; lia)) v1) as [j' Hj']. fold M in Hj'. destruct j' as [|j']. change (debut e 0) with 0%nat in Hj'. lia. destruct (Nat.eq_dec j' 0) as [->|jn]. lia. pose proof (debut_lt e 1 (S j') ltac:(lia)). lia. }
   apply (pas265 e (2*m) e0 e1 (2*n-265)); fold M; try lia. exact v2. replace (2*n-265+265)%nat with (2*n)%nat by lia. exact v1. }
 exists (mv 1 f),P,ta,(let_ kP9 kF9 ty). split. exact (Qo_glob kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ). split. exact A0.
 split. { apply ene_energie; [apply Bf|exact n0|]. apply (eneQ kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ). }
 split. exact Pp. split. exact AM. split. exact NA. split. { intro t. unfold memes_places; cbn [mv x1 y1 x2 y2 x3 y3]. rewrite per. repeat split. }
 split. exact T0. split. { intro i. pose proof (TS i). lra. } split. { replace (264+578*m)%nat with (M-1)%nat by lia. apply P1. } rewrite <- MV. split.
 { intros t Ht. unfold f. rewrite (tau_tous kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ t) by lra. fold ta. split; [|intros [i [_ E]]; exists i; exact E]. intros [i E]. exists i. split; auto. destruct (Nat.lt_ge_cases i M) as [q|q]; auto. exfalso. destruct (Nat.eq_dec i M) as [->|n]. lra. pose proof (Tl M i ltac:(lia)). lra. }
 split. exact (tau_type kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
 intros i Hi. rewrite (let_double kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 KP9 KF9 ty Hb Hc z s HZ i). unfold ty. rewrite tyP_i by lia. rewrite mot_S. split.
 - intros [k Hk]. exists k. split; auto. destruct (Nat.lt_ge_cases k (2*m)) as [q|q]; auto. exfalso. rewrite <- total_debut in Hk. destruct (Nat.eq_dec k (2*m)) as [->|n]. fold M in Hk. lia. pose proof (debut_lt e (S (2*m)) (S k) ltac:(lia)). fold M in H. lia.
 - intros [k [_ Hk]]. now exists k. Qed.
Print Assumptions croissance_exponentielle.
