(* RESULTAT IX, suite : aussi pres qu'on veut du depart de chacun des mouvements dictes de DicteeLibre9.v, a la meme energie, il y a un depart a l'arret dont le mouvement est periodique,
   et un autre dont le mouvement ne se repete jamais. Vocabulaire : Mouvement2.v, Perm2.v, Final2.v, debut de Repos9.v et de Borne9.v, Sensible9.v. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Mouvement2 Perm2 Final2 Suites2 Suite Flot Code Arc Point Bouts Sym Ballet Code6 Depart6 Vol6 Fam6 Lien6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9 Listes9 Don9 Atlas9 DicteeLibre9 Atlas9b Borne9 Bornes9 Atlas9c Voisin9 Sensible9.
Import ListNotations. Open Scope R_scope.
Lemma debut_grand e k : (k<=debut e k)%nat. Proof. induction k as [|k IH]. lia. cbn [debut]. pose proof (mR1 (e k)). lia. Qed.
Lemma types_egaux2 e K l : (Z.abs l<=Z.of_nat (debut e (S K)))%Z -> tyI (mot e) l = tyP (mot e) (debut e (S K)) l.
Proof. intro H. set (M := debut e (S K)) in *. assert (w0: mot e 0 = LB) by reflexivity. assert (wM: mot e M = LB) by (apply mot_LB; now exists (S K)). assert (M1: (1<=M)%nat) by (pose proof (debut_grand e (S K)); unfold M; lia).
 assert (P: forall k:nat, (k<=M)%nat -> tyI (mot e) (Z.of_nat k) = tyP (mot e) M (Z.of_nat k)) by (intros k Hk; rewrite tyI_n,(tyP_i (mot e) M M1 k Hk); reflexivity).
 destruct (Z_le_dec 0 l) as [q|q]. replace l with (Z.of_nat (Z.to_nat l)) by lia. apply P. lia. replace l with (-Z.of_nat (Z.to_nat (-l)))%Z by lia. rewrite (tyP_sym (mot e) w0 M M1 wM). rewrite tyI_sym by reflexivity. now rewrite P by lia. Qed.
(* la suite e jusqu'au rang N, puis 1, puis des 0 : elle ne se repete pas *)
Definition coupe (e:nat->nat) (N j:nat) := if Nat.leb j N then e j else if Nat.eqb j (S N) then 1%nat else 0%nat.
Lemma coupe_ok e N j : (j<=N)%nat -> e j = coupe e N j. Proof. intro H. unfold coupe. now rewrite (proj2 (Nat.leb_le j N) H). Qed.
Lemma coupe_np e N : ~se_repete (coupe e N).
Proof. intros [p [p1 H]]. specialize (H (S N)). unfold coupe in H. rewrite (proj2 (Nat.leb_gt (S N+p) N)),(proj2 (Nat.leb_gt (S N) N)),Nat.eqb_refl,(proj2 (Nat.eqb_neq (S N+p) (S N))) in H by lia. discriminate. Qed.
Lemma debut_egal e e' N : (forall k, (k<=N)%nat -> e k = e' k) -> forall k, (k<=S N)%nat -> debut e k = debut e' k.
Proof. intros E k. induction k as [|k IH]; intro H. reflexivity. cbn [debut]. now rewrite IH,E by lia. Qed.
Lemma mot_egal e e' N : (forall k, (k<=N)%nat -> e k = e' k) -> forall l, (l<=N)%nat -> mot e l = mot e' l.
Proof. intros E l H. unfold mot. destruct (pos_ok e l) as [A B]. destruct (pos e l) as [k i]. cbn [fst snd] in *. pose proof (debut_grand e k). assert (kN: (k<=N)%nat) by lia.
 assert (l = (debut e' k+i)%nat) as -> by (rewrite <- (debut_egal e e' N E k) by lia; exact B). rewrite pos_uni by (rewrite <- E by lia; exact A). now rewrite E by lia. Qed.
Lemma types_egaux3 e e' N l : (forall k, (k<=N)%nat -> e k = e' k) -> (Z.abs l<=Z.of_nat N)%Z -> tyI (mot e) l = tyI (mot e') l.
Proof. intros E H. unfold tyI. destruct (Z.leb 0 l) eqn:q; [apply Z.leb_le in q|apply Z.leb_gt in q; f_equal]; apply (mot_egal e e' N E); lia. Qed.
(* Il existe une borne M telle que, pour toute suite infinie (e_k) d'entiers naturels, il existe un mouvement q de trois masses egales, solution de la loi de Newton pour tout temps, sans collision,
   d'energie -1, a l'arret a l'instant 0, qui reste entre -M et M et dont les alignements se groupent en paquets de 265 + 16 e_0, puis 265 + 16 e_1, ... ; s'il est a l'arret a un autre instant, la
   suite se repete. De plus, pour tout eps > 0, il existe deux autres mouvements, sans collision, d'energie -1 et a l'arret a l'instant 0, dont les departs different de celui de q d'au plus eps
   (chaque coordonnee de chaque corps). L'un est periodique : de nouveau a l'arret a l'instant P, il repasse par les memes places apres la duree 2P. L'autre reste entre -M et M, ne s'arrete plus
   jamais et ne se repete jamais. *)
Theorem entremeles : exists M:R, forall e:nat->nat, exists (q:mouvement) (tau:nat->R) (L:nat->nat),
 solution_globale 1 1 1 q /\ arret q 0 /\ energie 1 1 1 q 0 = -1 /\ (forall t, borne_par M q t) /\ 0<tau 0%nat /\ (forall i, tau i<tau (S i)) /\ (forall t, 0<=t -> (aligne q t <-> exists i, tau i = t)) /\
 (forall i, type (L i) q (tau i)) /\ (forall i, L (S i) = L i <-> exists k, S i = total e k) /\ ((exists t, t<>0 /\ arret q t) -> se_repete e) /\
 (forall eps:R, 0<eps -> exists (q':mouvement) (P:R),
 solution_globale 1 1 1 q' /\ arret q' 0 /\ energie 1 1 1 q' 0 = -1 /\ 0<P /\ arret q' P /\ (forall t, memes_places q' (t+2*P) t) /\ departs_voisins eps q q') /\
 (forall eps:R, 0<eps -> exists q':mouvement,
 solution_globale 1 1 1 q' /\ arret q' 0 /\ energie 1 1 1 q' 0 = -1 /\ (forall t, borne_par M q' t) /\ (forall t, t<>0 -> ~arret q' t) /\ (forall T, T<>0 -> ~forall t, memes_places q' (t+T) t) /\
 departs_voisins eps q q').
Proof. destruct atlas9c as [NP [NF [NB [TP [TF [TB [TM [a [b [HP [HF [HB [HR [UP [UF [UB AF]]]]]]]]]]]]]]]]. set (d := /IZR (2^12)). assert (d0: 0<d) by (apply Rinv_0_lt_compat,IZR_lt; reflexivity).
 exists (2*(1+Cb d TM)). intro e. set (ty := tyI (mot e)).
 assert (Hb: forall l, bon6 (ty l)) by (intro; apply tyI_bon; apply mot_bon). assert (Hc: forall l, comp6 (ty l) (ty (l+1)%Z)) by (intro; apply tyI_comp; [apply mot_0|apply mot_bon|apply mot_comp]).
 destruct (chaine_ex kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc) as [z [s HZ]]. assert (t0: ty (Z.of_nat 0) = LB) by reflexivity.
 pose proof (Qo_sol kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as So. set (f := Qo cP9 cF9 TP TF TB ty z s) in *.
 assert (Bf: forall t, bon (f t)) by (intro t; apply (So (t-1) (t+1)); lra).
 assert (A0: arret (mv 1 f) 0). { pose proof (arret_o kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 ty Hb Hc z s HZ 0%nat) as A. replace (mil TP TF TB ty s 0-mil TP TF TB ty s 0) with 0 in A by ring. apply A. reflexivity. intro l. apply (tyI_sym (mot e)). apply mot_0. }
 assert (n0: nul (f 0)) by (apply arret_nul; auto).
 set (Q := Qz cP9 cF9 TP TF TB ty z s). pose proof (QsG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as SQ. fold Q in SQ.
 assert (Q00: Q 0 = S6 (cF9 nF (z 0%Z))). { destruct (QokG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as [_ [E _]]. unfold Q. rewrite E. unfold Wz. change 0%Z with (Z.of_nat 0). rewrite t0. reflexivity. }
 pose proof (sain_G kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ 0%Z) as Sa. unfold Wz in Sa. change 0%Z with (Z.of_nat 0) in Sa. rewrite t0 in Sa. cbn [gau] in Sa. change (Z.of_nat 0) with 0%Z in Sa.
 assert (Mil: forall ty' s', ty' 0%Z = LB -> mil TP TF TB ty' s' 0 = (a+b*s' 0%Z)/2). { intros ty' s' E. unfold mil. change (Z.of_nat 0) with 0%Z. rewrite tzSG,tz0G,E. cbn [Tt]. rewrite AF. field. }
 assert (TM0: 0<=TM). { pose proof (tziG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ 0%Z) as q. rewrite tzSG,tz0G in q. change 0%Z with (Z.of_nat 0) in q. rewrite t0 in q. cbn [Tt] in q. pose proof tm9_0. destruct HZ as [_ hs _]. pose proof (UB _ (hs (Z.of_nat 0))). lra. }
 (* un arret a un autre instant : la suite se repete *)
 assert (Arr: forall e0 z0 s0 (H0:forall l, bon6 (tyI (mot e0) l)) (H1:forall l, comp6 (tyI (mot e0) l) (tyI (mot e0) (l+1)%Z)), solch Z (fun l => l+1)%Z (fun l => Nt NP NF NB (tyI (mot e0) l)) z0 s0 -> forall t, t<>0 -> arret (mv 1 (Qo cP9 cF9 TP TF TB (tyI (mot e0)) z0 s0)) t -> se_repete e0).
 { intros e0 z0 s0 H0 H1 HZ0 t Ht A. pose proof (Qo_sol kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 (tyI (mot e0)) H0 H1 z0 s0 HZ0) as So0. set (g := Qo cP9 cF9 TP TF TB (tyI (mot e0)) z0 s0) in *. assert (Bg: forall t, bon (g t)) by (intro u; apply (So0 (u-1) (u+1)); lra).
   assert (Ag: arret (mv 1 g) 0). { pose proof (arret_o kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 (tyI (mot e0)) H0 H1 z0 s0 HZ0 0%nat) as B. replace (mil TP TF TB (tyI (mot e0)) s0 0-mil TP TF TB (tyI (mot e0)) s0 0) with 0 in B by ring. apply B. reflexivity. intro l. apply (tyI_sym (mot e0)). apply mot_0. }
   assert (V: exists u, 0<u /\ arret (mv 1 g) u). { destruct (Rlt_le_dec 0 t) as [q|q]. exists t. split; [exact q|exact A]. exists (-t). split. clear - q Ht. lra. apply nul_arret. pose proof (sym_arret g 0 So0 (arret_nul g 0 (Bg 0) Ag) (-t)) as Sy. replace (0- -t) with t in Sy by ring. rewrite Rplus_0_l in Sy. rewrite Sy. pose proof (arret_nul g t (Bg t) A) as K. rewrite nul_trv by exact K. exact K. }
   destruct V as [u [Hu Au]]. destruct (arret_apres kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 KP9 KF9 (tyI (mot e0)) H0 H1 z0 s0 HZ0 u Hu eq_refl Au) as [l [l1 [l2 l3]]]. exact (deux_centres e0 l l1 l2 l3). }
 (* deux suites de vols qui coincident jusqu'au rang N donnent des departs voisins *)
 assert (Key: forall eps, 0<eps -> exists N, forall ty' (Hb':forall l, bon6 (ty' l)) (Hc':forall l, comp6 (ty' l) (ty' (l+1)%Z)) z' s', solch Z (fun l => l+1)%Z (fun l => Nt NP NF NB (ty' l)) z' s' -> ty' 0%Z = LB -> (forall l, (Z.abs l<=Z.of_nat N)%Z -> ty l = ty' l) ->
   departs_voisins eps (mv 1 f) (mv 1 (Qo cP9 cF9 TP TF TB ty' z' s'))).
 { intros eps He.
 destruct (dep_cont Q TM TM0 SQ (eps/4) ltac:(lra)) as [e1 [e10 He1]]. destruct (S6_proche P_ (posF9 nF) (z 0%Z) Sa e1 e10) as [e2 [e20 He2]]. destruct (sol_proche Q (mil TP TF TB ty s 0) SQ (eps/4) ltac:(lra)) as [e3 [e30 He3]].
 set (x := Rmin e2 (e3/(Rabs b+1))). pose proof (Rabs_pos b) as b0. assert (x0: 0<x) by (unfold x; apply Rmin_pos; auto; apply Rdiv_lt_0_compat; lra). destruct (petit2 x x0) as [N HN].
 exists N. intros ty' Hb' Hc' z' s' HZ' t0' Eg. set (f' := Qo cP9 cF9 TP TF TB ty' z' s').
 set (Q' := Qz cP9 cF9 TP TF TB ty' z' s'). pose proof (QsG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty' Hb' Hc' z' s' HZ') as SQ'. fold Q' in SQ'.
 assert (Q00': Q' 0 = S6 (cF9 nF (z' 0%Z))). { destruct (QokG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty' Hb' Hc' z' s' HZ') as [_ [E _]]. unfold Q'. rewrite E. unfold Wz. rewrite t0'. reflexivity. }
 destruct (proche kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB ty ty' Hb z z' s s' HZ HZ' N Eg N (Nat.le_refl N) 0%Z ltac:(lia)) as [D1 D2].
 assert (xa: x<=e2) by apply Rmin_l. assert (xb: x<=e3/(Rabs b+1)) by apply Rmin_r.
 assert (Dq: forall p c, Rabs (Q 0 p c-Q' 0 p c)<=e1). { intros p c. rewrite Q00,Q00'. apply He2. intro i. pose proof (D1 i). lra. }
 set (mu := mil TP TF TB ty s 0) in *. set (mu' := mil TP TF TB ty' s' 0).
 assert (Dm: Rabs (mu-mu')<e3). { unfold mu,mu'. rewrite !Mil by auto. replace ((a+b*s 0%Z)/2-(a+b*s' 0%Z)/2) with (b*(s 0%Z-s' 0%Z)/2) by field. unfold Rdiv. rewrite !Rabs_mult,(Rabs_right (/2)) by lra. assert (Rabs (s 0%Z-s' 0%Z)<e3/(Rabs b+1)) by lra.
   assert (h: Rabs b*Rabs (s 0%Z-s' 0%Z)<=(Rabs b+1)*(e3/(Rabs b+1))) by (apply Rmult_le_compat; try apply Rabs_pos; lra). replace ((Rabs b+1)*(e3/(Rabs b+1))) with e3 in h by (field; lra). lra. }
 assert (mu0: 0<=mu'<=TM). { pose proof (mil0 kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty' Hb' Hc' z' s' HZ') as q. fold mu' in q. split. lra. assert (2*mu' = TB (s' 0%Z)) by (unfold mu'; rewrite Mil by auto; rewrite AF; field). destruct HZ' as [_ hs _]. pose proof (UB _ (hs 0%Z)). lra. }
 assert (V: forall p c, Rabs (f 0 p c-f' 0 p c)<=eps/2). { intros p c. unfold f,f',Qo. fold mu mu' Q Q'. rewrite !Rplus_0_r. replace (Q mu p c-Q' mu' p c) with ((Q mu p c-Q mu' p c)+(Q mu' p c-Q' mu' p c)) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (He3 mu' Dm p c). pose proof (He1 Q' SQ' Dq mu' mu0 p c). lra. }
 assert (L: forall al be:R, Rabs al<=2 -> Rabs be<=2 -> forall c, Rabs ((al*f 0 A3 c+be*f 0 A2 c)/(2+1)-(al*f' 0 A3 c+be*f' 0 A2 c)/(2+1))<=eps).
 { intros al be ha hb c. replace ((al*f 0 A3 c+be*f 0 A2 c)/(2+1)-(al*f' 0 A3 c+be*f' 0 A2 c)/(2+1)) with ((al*(f 0 A3 c-f' 0 A3 c)+be*(f 0 A2 c-f' 0 A2 c))/3) by field. unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/3)) by lra.
   pose proof (Rabs_triang (al*(f 0 A3 c-f' 0 A3 c)) (be*(f 0 A2 c-f' 0 A2 c))) as T. rewrite !Rabs_mult in T. pose proof (V A3 c). pose proof (V A2 c). assert (Rabs al*Rabs (f 0 A3 c-f' 0 A3 c)<=2*(eps/2)) by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs be*Rabs (f 0 A2 c-f' 0 A2 c)<=2*(eps/2)) by (apply Rmult_le_compat; auto using Rabs_pos). lra. }
 assert (r: forall r:R, r = 1 \/ r = -1 \/ r = 1+1 \/ r = -2 -> Rabs r<=2) by (intros r [->|[->|[->| ->]]]; unfold Rabs; destruct (Rcase_abs _); lra).
 unfold departs_voisins; cbn [mv x1 y1 x2 y2 x3 y3]. repeat split; apply L; apply r; auto. }
 exists (mv 1 f),(tau TP TF TB ty s),(let_ kP9 kF9 ty). split. exact (Qo_glob kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ). split. exact A0.
 split. { apply ene_energie; [apply Bf|exact n0|]. apply (eneQ kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ). }
 split. exact (borneG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 d TM d0 basP basF UP UF UB ty Hb Hc z s HZ n0).
 split. exact (tau_0 kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
 split. { intro i. pose proof (tau_S kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ i). pose proof tm9_0. lra. }
 split. exact (tau_tous kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
 split. exact (tau_type kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
 split. { intro i. rewrite (let_double kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 KP9 KF9 ty Hb Hc z s HZ i). unfold ty. rewrite tyI_n. apply mot_S. }
 split. { intros [t [Ht A]]. exact (Arr e z s Hb Hc HZ t Ht A). }
 split.
 - (* le mouvement periodique : la liste e_0, ..., e_N *)
 intros eps He. destruct (Key eps He) as [N KN].
 set (m := debut e (S N)). pose proof (debut_grand e (S N)) as mN. fold m in mN. assert (m1: (1<=m)%nat) by lia. assert (wm: mot e m = LB) by (apply mot_LB; now exists (S N)). set (ty' := tyP (mot e) m).
 assert (Hb': forall l, bon6 (ty' l)) by (intro; apply tyP_bon; apply mot_bon). assert (Hc': forall l, comp6 (ty' l) (ty' (l+1)%Z)) by (intro; apply tyP_comp; auto using mot_0,mot_bon,mot_comp).
 destruct (chaine_ex kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty' Hb' Hc') as [z' [s' HZ']].
 assert (y0: forall l, ty' (2*Z.of_nat 0-l)%Z = rv6 (ty' l)) by (intro l; apply tyP_sym; auto using mot_0). assert (yM: forall l, ty' (2*Z.of_nat m-l)%Z = rv6 (ty' l)) by (intro l; apply tyP_symM; auto using mot_0).
 assert (t0n: ty' (Z.of_nat 0) = LB) by (unfold ty'; rewrite tyP_i by lia; apply mot_0). assert (t0': ty' 0%Z = LB) by exact t0n. assert (tM: ty' (Z.of_nat m) = LB) by (unfold ty'; rewrite tyP_i by lia; exact wm).
 pose proof (arret_o kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 ty' Hb' Hc' z' s' HZ' 0%nat t0n y0) as A0'. pose proof (arret_o kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 ty' Hb' Hc' z' s' HZ' m tM yM) as AM.
 replace (mil TP TF TB ty' s' 0-mil TP TF TB ty' s' 0) with 0 in A0' by ring. set (P := mil TP TF TB ty' s' m-mil TP TF TB ty' s' 0) in *.
 assert (Pp: 0<P). { pose proof (tz_leG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty' Hb' Hc' z' s' HZ') as TL. pose proof (tziG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty' Hb' Hc' z' s' HZ') as TI. pose proof tm9_0. unfold P,mil.
   pose proof (TI (Z.of_nat 0)) as i1. pose proof (TL (Z.of_nat 0+1)%Z (Z.of_nat m) ltac:(lia)) as i2. pose proof (TI (Z.of_nat m)) as i3. lra. }
 pose proof (Qo_sol kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty' Hb' Hc' z' s' HZ') as So'. set (f' := Qo cP9 cF9 TP TF TB ty' z' s') in *.
 assert (Bf': forall t, bon (f' t)) by (intro t; apply (So' (t-1) (t+1)); lra). assert (n0': nul (f' 0)) by (apply arret_nul; auto). assert (nP: nul (f' P)) by (apply arret_nul; auto).
 assert (per: forall t, f' (t+2*P) = f' t). { intro t. replace (t+2*P) with (P+(t+P)) by ring. rewrite (sym_arret f' _ So' nP). replace (P-(t+P)) with (0-t) by ring. rewrite <- (sym_arret f' _ So' n0'). f_equal. ring. }
 exists (mv 1 f'),P. split. exact (Qo_glob kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty' Hb' Hc' z' s' HZ'). split. exact A0'.
 split. { apply ene_energie; [apply Bf'|exact n0'|]. apply (eneQ kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty' Hb' Hc' z' s' HZ'). }
 split. exact Pp. split. exact AM. split. { intro t. unfold memes_places; cbn [mv x1 y1 x2 y2 x3 y3]. rewrite per. repeat split. }
 apply KN; auto. intros l Hl. apply types_egaux2. fold m. lia.
 - (* le mouvement qui ne se repete pas : la suite coupee apres le rang N *)
 intros eps He. destruct (Key eps He) as [N KN]. set (e' := coupe e N). set (ty' := tyI (mot e')).
 assert (Hb': forall l, bon6 (ty' l)) by (intro; apply tyI_bon; apply mot_bon). assert (Hc': forall l, comp6 (ty' l) (ty' (l+1)%Z)) by (intro; apply tyI_comp; [apply mot_0|apply mot_bon|apply mot_comp]).
 destruct (chaine_ex kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty' Hb' Hc') as [z' [s' HZ']]. assert (t0': ty' 0%Z = LB) by reflexivity.
 pose proof (Qo_sol kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty' Hb' Hc' z' s' HZ') as So'. pose proof (fun t Ht A => coupe_np e N (Arr e' z' s' Hb' Hc' HZ' t Ht A)) as NA. fold ty' in NA. set (f' := Qo cP9 cF9 TP TF TB ty' z' s') in *.
 assert (Bf': forall t, bon (f' t)) by (intro t; apply (So' (t-1) (t+1)); lra).
 assert (A0': arret (mv 1 f') 0). { pose proof (arret_o kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 ty' Hb' Hc' z' s' HZ' 0%nat) as A. replace (mil TP TF TB ty' s' 0-mil TP TF TB ty' s' 0) with 0 in A by ring. apply A. reflexivity. intro l. apply (tyI_sym (mot e')). apply mot_0. }
 assert (n0': nul (f' 0)) by (apply arret_nul; auto). pose proof (Qo_glob kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty' Hb' Hc' z' s' HZ') as Gl'. fold f' in Gl'.
 exists (mv 1 f'). split. exact Gl'. split. exact A0'.
 split. { apply ene_energie; [apply Bf'|exact n0'|]. apply (eneQ kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty' Hb' Hc' z' s' HZ'). }
 split. exact (borneG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 d TM d0 basP basF UP UF UB ty' Hb' Hc' z' s' HZ' n0').
 split. exact NA. split. { intros T HT Me. apply (NA T HT). apply periode_arret; [exact Gl'|exact A0'|exact Me]. }
 apply KN; auto. intros l Hl. apply (types_egaux3 e e' N); [intros k Hk; now apply coupe_ok|exact Hl]. Qed.
Print Assumptions entremeles.
