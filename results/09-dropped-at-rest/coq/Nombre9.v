(* RESULTAT IX, suite : le nombre N(k) de mouvements periodiques partis de l'arret qui ont k alignements entre deux arrets consecutifs n'est pas borne.
   Vocabulaire : Mouvement2.v, Perm2.v, Final2.v, debut de Repos9.v. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9 Listes9 Atlas9 DicteeLibre9 Atlas9b Borne9 Bornes9 Sensible9.
Open Scope R_scope.
Definition paire (a b j:nat) : nat := match j with O => a | _ => b end.
Lemma debut_p a b k : (2<=k)%nat -> (265+16*a+(265+16*b)<=debut (paire a b) k)%nat.
Proof. intro H. induction k as [|k IH]. lia. cbn [debut]. destruct (Nat.eq_dec k 1) as [->|N]. cbn [debut paire]. unfold mR,nF. lia. specialize (IH ltac:(lia)). lia. Qed.
(* Soit N un entier. Pour chaque a < N, il existe un mouvement de trois masses egales, solution de la loi de Newton pour tout temps, sans collision, d'energie -1, a l'arret aux instants 0 et P et
   jamais entre les deux, qui repasse par les memes places apres la duree 2P, avec exactement 530 + 32 N alignements entre ces deux arrets consecutifs. Entre ces arrets, le meme corps se retrouve au
   milieu deux fois de suite une seule fois : apres 265 + 16 a alignements. Dans l'autre sens du temps, a partir de P, c'est apres 265 + 16 (2N-a). Pour a = 0, ..., N-1, ces nombres sont tous
   differents. Consequence, tiree a la main : ces N mouvements sont differents, meme a une similitude, un miroir, un echange des corps, un decalage ou un renversement du temps pres, puisque les
   arrets sont exactement les multiples de P. Donc N(530 + 32 N) >= N. *)
Theorem nombre_non_borne : forall N a:nat, (a<N)%nat -> exists (q:mouvement) (P:R) (tau:nat->R) (L:nat->nat),
 solution_globale 1 1 1 q /\ arret q 0 /\ energie 1 1 1 q 0 = -1 /\ 0<P /\ arret q P /\ (forall t, 0<t<P -> ~arret q t) /\ (forall t, memes_places q (t+2*P) t) /\
 0<tau 0%nat /\ (forall i, tau i<tau (S i)) /\ tau (529+32*N)%nat<P /\ (forall t, 0<=t<=P -> (aligne q t <-> exists i, (i<530+32*N)%nat /\ tau i = t)) /\ (forall i, type (L i) q (tau i)) /\
 (forall i, (S i<530+32*N)%nat -> (L (S i) = L i <-> S i = (265+16*a)%nat)).
Proof. intros N a aN. destruct atlas9 as [NP [NF [NB [TP [TF [TB [HP [HF [HB HR]]]]]]]]]. set (b := (2*N-a)%nat). set (e := paire a b). set (M := (530+32*N)%nat).
 assert (D1: debut e 1 = (265+16*a)%nat) by (cbn [debut e paire]; unfold mR,nF; lia). assert (D2: debut e 2 = M) by (cbn [debut e paire]; unfold M,b,mR,nF; lia). assert (D3: forall k, (2<=k)%nat -> (M<=debut e k)%nat) by (intros k Hk; pose proof (debut_p a b k Hk); unfold e,M,b in *; lia).
 assert (wM: mot e M = LB) by (apply mot_LB; exists 2%nat; now rewrite D2). set (ty := tyP (mot e) M). assert (M1: (1<=M)%nat) by (unfold M; lia).
 assert (LBs: forall l:nat, (l<=M)%nat -> (mot e l = LB <-> l = 0%nat \/ l = (265+16*a)%nat \/ l = M)). { intros l Hl. rewrite mot_LB. split. - intros [k Hk]. destruct k as [|[|k]]. left. exact Hk. right; left. now rewrite Hk. right; right. pose proof (D3 (S (S k)) ltac:(lia)). lia. - intros [->|[->| ->]]. now exists 0%nat. exists 1%nat. now rewrite D1. exists 2%nat. now rewrite D2. }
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
 assert (Pp: 0<P). { pose proof (Tl 0%nat (M-1)%nat ltac:(unfold M; lia)). lra. }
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
   assert (K: l = Z.of_nat (265+16*a)). { replace l with (Z.of_nat (Z.to_nat l)) in l2 by lia. unfold ty in l2. rewrite tyP_i in l2 by lia. apply LBs in l2; [|lia]. lia. }
   pose proof (l3 (265+16*a)%nat) as W. rewrite K in W. replace (Z.of_nat (265+16*a)-Z.of_nat (265+16*a))%Z with (Z.of_nat 0) in W by lia. replace (Z.of_nat (265+16*a)+Z.of_nat (265+16*a))%Z with (Z.of_nat (530+32*a)) in W by lia.
   apply (proj2 W) in t0. unfold ty in t0. rewrite tyP_i in t0 by (unfold M; lia). apply LBs in t0; [|unfold M; lia]. unfold M in t0. lia. }
 exists (mv 1 f),P,ta,(let_ kP9 kF9 ty). split. exact (Qo_glob kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ). split. exact A0.
 split. { apply ene_energie; [apply Bf|exact n0|]. apply (eneQ kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ). }
 split. exact Pp. split. exact AM. split. exact NA. split. { intro t. unfold memes_places; cbn [mv x1 y1 x2 y2 x3 y3]. rewrite per. repeat split. }
 split. exact T0. split. { intro i. pose proof (TS i). lra. } split. { replace (529+32*N)%nat with (M-1)%nat by (unfold M; lia). apply P1. } fold M. split.
 { intros t Ht. unfold f. rewrite (tau_tous kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ t) by lra. fold ta. split; [|intros [i [_ E]]; exists i; exact E]. intros [i E]. exists i. split; auto. destruct (Nat.lt_ge_cases i M) as [q|q]; auto. exfalso. destruct (Nat.eq_dec i M) as [->|n]. lra. pose proof (Tl M i ltac:(lia)). lra. }
 split. exact (tau_type kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
 intros i Hi. rewrite (let_double kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 KP9 KF9 ty Hb Hc z s HZ i). unfold ty. rewrite tyP_i by lia. rewrite LBs by lia. lia. Qed.
Print Assumptions nombre_non_borne.
