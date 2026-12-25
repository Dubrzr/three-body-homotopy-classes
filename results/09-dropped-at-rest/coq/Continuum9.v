(* RESULTAT IX, suite : les mouvements de Bornes9.v (partis de l'arret, sans collision, bornes, qui ne se repetent jamais) forment une infinite non denombrable,
   meme quand on ne distingue pas deux triangles de depart semblables. Vocabulaire : Mouvement2.v, Perm2.v, Final2.v, debut de Repos9.v et de Borne9.v. *)
From Coq Require Import Reals ZArith Lra Lia List Cantor ConstructiveEpsilon Classical FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9 Listes9 Atlas9 DicteeLibre9 Atlas9b Borne9 Bornes9.
Import ListNotations. Open Scope R_scope.
(* decider une proposition : consequence de l'axiome de la borne superieure et du tiers exclu, deja utilises *)
Lemma decide (P:Prop) : {P}+{~P}.
Proof. set (E := fun x => x = 0 \/ (P /\ x = 1)). assert (B: bound E) by (exists 1; intros x [->|[_ ->]]; lra). assert (N: exists x, E x) by (exists 0; now left).
 destruct (completeness E B N) as [m [U L]]. destruct (Rlt_dec m 1) as [a|a]. right. intro p. assert (1<=m) by (apply U; right; auto). lra.
 left. apply NNPP. intro n. assert (m<=0). { apply L. intros x [->|[p _]]; [lra|contradiction]. } lra. Qed.
(* deux enumerations croissantes d'un meme ensemble sont egales *)
Lemma enum_un (a b:nat->R) : (forall i, a i<a (S i)) -> (forall i, b i<b (S i)) -> (forall t, (exists i, a i = t) <-> (exists i, b i = t)) -> forall i, a i = b i.
Proof. intros Ha Hb E. assert (M: forall c:nat->R, (forall i, c i<c (S i)) -> forall i j, (i<j)%nat -> c i<c j). { intros c Hc i j H. induction j as [|j IH]. lia. specialize (Hc j). destruct (Nat.eq_dec i j) as [->|n]; auto. specialize (IH ltac:(lia)). lra. }
 assert (K: forall c d:nat->R, (forall i, c i<c (S i)) -> (forall i, d i<d (S i)) -> (forall t, (exists i, c i = t) -> (exists i, d i = t)) -> forall i, (forall j, (j<i)%nat -> c j = d j) -> d i<=c i).
 { intros c d Hc Hd F i Q. destruct (F (c i) ltac:(now exists i)) as [j Hj]. destruct (Nat.lt_ge_cases j i) as [q|q]. exfalso. pose proof (M c Hc j i q). rewrite (Q j q) in H. lra. destruct (Nat.eq_dec i j) as [->|n]. lra. pose proof (M d Hd i j ltac:(lia)). lra. }
 intro i. induction i as [i IH] using lt_wf_ind. pose proof (K a b Ha Hb (fun t H => proj1 (E t) H) i IH). pose proof (K b a Hb Ha (fun t H => proj2 (E t) H) i (fun j H => eq_sym (IH j H))). lra. Qed.
(* la suite e se lit sur le mouvement *)
Definition decrit (f:R->etat) (e:nat->nat) := (forall A B, sol 1 f A B) /\ nul (f 0) /\ exists (tau:nat->R) (L:nat->nat), 0<tau 0%nat /\ (forall i, tau i<tau (S i)) /\
 (forall t, 0<=t -> (aligne (mv 1 f) t <-> exists i, tau i = t)) /\ (forall i, type (L i) (mv 1 f) (tau i)) /\ (forall i, L (S i) = L i <-> exists k, S i = total e k).
Lemma total_un e e' : (forall i, (exists k, S i = total e k) <-> exists k, S i = total e' k) -> forall k, e k = e' k.
Proof. intro H. assert (P: forall e k, exists i, total e k = S i) by (intros g k; exists (total g k-1)%nat; destruct k; cbn [total]; lia).
 assert (T: forall k, total e k = total e' k). { intro k. apply INR_eq. apply (enum_un (fun k => INR (total e k)) (fun k => INR (total e' k))); try (intro i; apply lt_INR,total_lt; lia).
   intro t. split; intros [i Hi]. destruct (P e i) as [j Hj]. destruct (proj1 (H j) ltac:(now exists i)) as [l Hl]. exists l. now rewrite <- Hi,Hj,Hl. destruct (P e' i) as [j Hj]. destruct (proj2 (H j) ltac:(now exists i)) as [l Hl]. exists l. now rewrite <- Hi,Hj,Hl. }
 intros [|k]. specialize (T 0%nat). cbn [total] in T. lia. pose proof (T k). pose proof (T (S k)) as T'. cbn [total] in T'. lia. Qed.
Lemma meme_suite f g e e' c s : decrit f e -> decrit g e' -> c^2+s^2 = 1 -> g 0 = rot c s (f 0) -> forall k, e k = e' k.
Proof. intros [Sf [Nf [ta [L [t0 [ti [tt [ty tl]]]]]]]] [Sg [Ng [ta' [L' [t0' [ti' [tt' [ty' tl']]]]]]]] cs E.
 assert (G: forall t, g t = rot c s (f t)). { intro t. pose proof (Rabs_pos t). pose proof (Rle_abs t). pose proof (Rle_abs (-t)). rewrite Rabs_Ropp in *. apply (unicite g (fun t => rot c s (f t)) (-(Rabs t+1)) (Rabs t+1) 0); auto; try lra. now apply sol_rot. }
 assert (Bf: forall t, bon (f t)) by (intro t; apply (Sf (t-1) (t+1)); lra). assert (Bg: forall t, bon (g t)) by (intro t; apply (Sg (t-1) (t+1)); lra).
 assert (Ty: forall k t, type k (mv 1 f) t <-> type k (mv 1 g) t). { intros k t. rewrite !type_typ by (auto; lra). rewrite G. symmetry. now apply typ_rot. }
 assert (Pos: forall (a:nat->R), 0<a 0%nat -> (forall i, a i<a (S i)) -> forall i, 0<a i) by (intros a a0 Ha i; induction i as [|i IH]; auto; specialize (Ha i); lra).
 assert (T: forall i, ta i = ta' i). { apply enum_un; auto. intro t. split; intros [i Hi].
   - assert (p: 0<t) by (rewrite <- Hi; now apply Pos). apply tt'; [lra|]. destruct (proj2 (tt t ltac:(lra)) ltac:(now exists i)) as [k Hk]. exists k. now apply Ty.
   - assert (p: 0<t) by (rewrite <- Hi; now apply Pos). apply tt; [lra|]. destruct (proj2 (tt' t ltac:(lra)) ltac:(now exists i)) as [k Hk]. exists k. now apply Ty. }
 assert (LL: forall i, L i = L' i). { intro i. pose proof (ty i) as a. pose proof (ty' i) as b. rewrite <- T in b. apply Ty in b. apply type_typ in a; auto; try lra. apply type_typ in b; auto; try lra. exact (typ_unique _ _ _ (Bf _) a b). }
 apply total_un. intro i. rewrite <- tl,<- tl',!LL. tauto. Qed.
(* deux triangles a l'arret de memes cotes et de meme aire signee sont images l'un de l'autre par une rotation *)
Definition inv4 (y:etat) := (y A3 CG,y A2 CG,y A1 CG,aire y).
Lemma tourne y y' : bon y -> bon y' -> nul y -> nul y' -> inv4 y = inv4 y' -> exists c s, c^2+s^2 = 1 /\ y' = rot c s y.
Proof. intros [B [s1 [s2 _]]] [B' [s1' [s2' _]]] N N' E. unfold inv4,aire in E. injection E as g3 g2 g1 ar. destruct (B A3) as [p3 e3]. destruct (B A2) as [p2 e2]. destruct (B A1) as [p1 e1]. destruct (B' A3) as [q3 f3]. destruct (B' A2) as [q2 f2]. destruct (B' A1) as [q1 f1].
 rewrite <- g3 in f3. rewrite <- g2 in f2. rewrite <- g1 in f1. rewrite s1,s2 in e1. rewrite s1',s2' in f1.
 set (a := y A3 CX) in *. set (b := y A3 CY) in *. set (c := y A2 CX) in *. set (d := y A2 CY) in *. set (a' := y' A3 CX) in *. set (b' := y' A3 CY) in *. set (c' := y' A2 CX) in *. set (d' := y' A2 CY) in *.
 assert (Q: forall G X Y:R, 0<G -> G^2*X = 1 -> G^2*Y = 1 -> X = Y). { intros G X Y G0 h h'. apply Rmult_eq_reg_l with (G^2). lra. apply Rgt_not_eq,pow_lt; auto. }
 pose proof (Q _ _ _ p3 e3 f3) as n3. pose proof (Q _ _ _ p2 e2 f2) as n2. pose proof (Q _ _ _ p1 e1 f1) as n1. assert (ps_: a*c+b*d = a'*c'+b'*d') by lra.
 assert (N0: 0<a^2+b^2). { apply Rmult_lt_reg_l with (y A3 CG^2). apply pow_lt; auto. rewrite e3. lra. } set (n := a^2+b^2) in *.
 exists ((a*a'+b*b')/n),((a*b'-b*a')/n). split. { transitivity (n*(a'^2+b'^2)/(n*n)). unfold n; field. fold n; lra. rewrite <- n3. field. lra. }
 assert (R1: (a*a'+b*b')/n*a-(a*b'-b*a')/n*b = a') by (transitivity (a'*(a^2+b^2)/n); [field; lra|fold n; field; lra]). assert (R2: (a*b'-b*a')/n*a+(a*a'+b*b')/n*b = b') by (transitivity (b'*(a^2+b^2)/n); [field; lra|fold n; field; lra]).
 assert (R3: (a*a'+b*b')/n*c-(a*b'-b*a')/n*d = c') by (transitivity ((a'*(a*c+b*d)-b'*(a*d-b*c))/n); [field; lra|rewrite ps_,ar; transitivity (c'*(a'^2+b'^2)/n); [field; lra|rewrite <- n3; field; lra]]).
 assert (R4: (a*b'-b*a')/n*c+(a*a'+b*b')/n*d = d') by (transitivity ((b'*(a*c+b*d)+a'*(a*d-b*c))/n); [field; lra|rewrite ps_,ar; transitivity (d'*(a'^2+b'^2)/n); [field; lra|rewrite <- n3; field; lra]]).
 destruct (N A3) as [u3 v3]. destruct (N A2) as [u2 v2]. destruct (N A1) as [u1 v1]. destruct (N' A3) as [u3' v3']. destruct (N' A2) as [u2' v2']. destruct (N' A1) as [u1' v1'].
 et; unfold rot; rewrite ?u1,?u2,?u3,?v1,?v2,?v3,?s1,?s2; fold a b c d; try (now symmetry); try (rewrite ?u1',?u2',?u3',?v1',?v2',?v3'; ring).
 - rewrite s1'. fold a' c'. rewrite <- R1 at 1. rewrite <- R3. ring. - rewrite s2'. fold b' d'. rewrite <- R2 at 1. rewrite <- R4. ring. Qed.
(* argument de la diagonale *)
Lemma diagonale (U:nat->R*R*R*R) : exists e, ~se_repete e /\ forall f, decrit f e -> forall n, inv4 (f 0) <> U n.
Proof. set (P := fun n k => exists f e, decrit f e /\ inv4 (f 0) = U n /\ e (S n) = k).
 set (v := fun n => match decide (exists k, P n k) with left H => S (proj1_sig (constructive_indefinite_ground_description_nat (P n) (fun k => decide (P n k)) H)) | right _ => 1%nat end).
 assert (V: forall n k, P n k -> v n <> k). { intros n k H. unfold v. destruct (decide (exists k, P n k)) as [q|q]; [|exfalso; apply q; now exists k]. destruct (constructive_indefinite_ground_description_nat (P n) (fun k => decide (P n k)) q) as [k0 H0]. cbn [proj1_sig].
   destruct H as [f [e [D [I <-]]]]. destruct H0 as [g [e' [D' [I' <-]]]]. pose proof D as [Sf [Nf _]]. pose proof D' as [Sg [Ng _]].
   destruct (tourne (f 0) (g 0)) as [c [s [cs E]]]; auto; try (rewrite I,I'; auto). apply (Sf (-1) 1); lra. apply (Sg (-1) 1); lra. rewrite (meme_suite f g e e' c s D D' cs E (S n)). lia. }
 assert (V1: forall n, (1<=v n)%nat) by (intro n; unfold v; destruct (decide _); lia).
 exists (fun i => match i with O => O | S n => v n end). split. - intros [p [p1 H]]. specialize (H O). cbn in H. destruct p as [|p]; [lia|]. cbn in H. pose proof (V1 p). lia.
 - intros f D n I. apply (V n (v n)); auto. exists f,(fun i => match i with O => O | S n => v n end). auto. Qed.
Lemma existe_f : exists M:R, forall e:nat->nat, exists f, decrit f e /\ solution_globale 1 1 1 (mv 1 f) /\ ene (f 0) = -1 /\ (forall t, borne_par M (mv 1 f) t) /\ ((exists t, t<>0 /\ arret (mv 1 f) t) -> se_repete e).
Proof. destruct atlas9b as [NP [NF [NB [TP [TF [TB [TM [HP [HF [HB [HR [UP [UF UB]]]]]]]]]]]]]. set (d := /IZR (2^12)). assert (d0: 0<d) by (apply Rinv_0_lt_compat,IZR_lt; reflexivity).
 exists (2*(1+Cb d TM)). intro e. set (ty := tyI (mot e)).
 assert (Hb: forall l, bon6 (ty l)) by (intro; apply tyI_bon; apply mot_bon). assert (Hc: forall l, comp6 (ty l) (ty (l+1)%Z)) by (intro; apply tyI_comp; [apply mot_0|apply mot_bon|apply mot_comp]).
 destruct (chaine_ex kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc) as [z [s HZ]].
 set (Q0 := Qo cP9 cF9 TP TF TB ty z s).
 pose proof (Qo_sol kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as So. fold Q0 in So.
 assert (Bf: forall t, bon (Q0 t)) by (intro t; apply (So (t-1) (t+1)); lra).
 assert (A0: arret (mv 1 Q0) 0). { pose proof (arret_o kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 ty Hb Hc z s HZ 0%nat) as A. replace (mil TP TF TB ty s 0-mil TP TF TB ty s 0) with 0 in A by ring. apply A. reflexivity. intro l. apply (tyI_sym (mot e)). apply mot_0. }
 assert (N0: nul (Q0 0)) by (apply arret_nul; auto).
 exists Q0. split. { split. exact So. split. exact N0. exists (tau TP TF TB ty s),(let_ kP9 kF9 ty).
  split. exact (tau_0 kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
  split. { intro i. pose proof (tau_S kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ i). pose proof tm9_0. lra. }
  split. exact (tau_tous kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
  split. exact (tau_type kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
  intro i. rewrite (let_double kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 KP9 KF9 ty Hb Hc z s HZ i). unfold ty. rewrite tyI_n. apply mot_S. }
 split. exact (Qo_glob kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
 split. apply (eneQ kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ).
 split. exact (borneG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 d TM d0 basP basF UP UF UB ty Hb Hc z s HZ N0).
 intros [t [Ht A]]. assert (P: exists u, 0<u /\ arret (mv 1 Q0) u).
 { destruct (Rlt_le_dec 0 t) as [q|q]. now exists t. exists (-t). split. lra. apply nul_arret. pose proof (sym_arret Q0 0 So N0 (-t)) as Sy. replace (0- -t) with t in Sy by ring. rewrite Rplus_0_l in Sy. rewrite Sy. pose proof (arret_nul Q0 t (Bf t) A) as N. now rewrite nul_trv. }
 destruct P as [u [Hu Au]]. destruct (arret_apres kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 KP9 KF9 ty Hb Hc z s HZ u Hu eq_refl Au) as [l [l1 [l2 l3]]]. exact (deux_centres e l l1 l2 l3). Qed.
(* les trois cotes du triangle de depart, et les six ordres possibles de trois nombres *)
Definition cotes (q:mouvement) := (D12 q 0,D13 q 0,D23 q 0).
Definition ordres (t:R*R*R) := match t with (a,b,c) => [(a,b,c);(a,c,b);(b,a,c);(b,c,a);(c,a,b);(c,b,a)] end.
Definition aire2 (a b c:R) := a^2*b^2-((c^2-a^2-b^2)/2)^2.
Definition deux (t:R*R*R) := match t with (a,b,c) => [(/b,/a,/c,sqrt (aire2 a b c));(/b,/a,/c,-sqrt (aire2 a b c))] end.
Lemma inv4_deux f : bon (f 0) -> In (inv4 (f 0)) (deux (cotes (mv 1 f))).
Proof. intro B. destruct (dis 1 ltac:(lra) f 0 B) as [d13 [d12 d23]]. destruct B as [B [s1 [s2 _]]]. unfold cotes. rewrite d13,d12,d23. cbn [deux In]. rewrite !Rinv_inv. unfold inv4.
 destruct (B A3) as [p3 e3]. destruct (B A2) as [p2 e2]. destruct (B A1) as [p1 e1]. set (g3 := f 0 A3 CG) in *. set (g2 := f 0 A2 CG) in *. set (g1 := f 0 A1 CG) in *.
 assert (Q: forall G X:R, 0<G -> G^2*X = 1 -> (/G)^2 = X) by (intros G X G0 h; apply Rmult_eq_reg_l with (G^2); [rewrite h; field; lra|apply Rgt_not_eq,pow_lt; auto]).
 assert (E: aire2 (/g2) (/g3) (/g1) = Rsqr (aire (f 0))). { unfold aire2,aire,Rsqr. rewrite (Q _ _ p3 e3),(Q _ _ p2 e2),(Q _ _ p1 e1),s1,s2. field. }
 rewrite E,sqrt_Rsqr_abs. unfold Rabs. destruct (Rcase_abs (aire (f 0))). right. left. now rewrite Ropp_involutive. now left. Qed.
(* Il existe une borne M telle que, pour toute suite T_0, T_1, T_2, ... de triplets de nombres, on trouve un mouvement de trois masses egales, solution de la loi de Newton pour tout temps,
   sans collision, a l'arret a l'instant 0, d'energie -1, dont les coordonnees restent entre -M et M, qui n'est a l'arret a aucun autre instant et ne se repete jamais,
   et dont le triangle de depart n'a pour cotes, dans aucun ordre, aucun des triplets T_n. Autrement dit, aucune liste ne contient tous ces triangles de depart.
   (A energie -1, deux triangles a l'arret semblables sont egaux : la liste ne peut donc pas non plus les contenir tous a une similitude pres.) *)
Theorem non_denombrable : exists M:R, forall T:nat->R*R*R, exists q:mouvement, solution_globale 1 1 1 q /\ arret q 0 /\ energie 1 1 1 q 0 = -1 /\ (forall t, borne_par M q t) /\
 (forall t, t<>0 -> ~arret q t) /\ (forall P, P<>0 -> ~forall t, memes_places q (t+P) t) /\ forall n, ~In (cotes q) (ordres (T n)).
Proof. destruct existe_f as [M H]. exists M. intro T. set (li := fun n => flat_map deux (ordres (T n))). set (U := fun m => let (n,r) := Cantor.of_nat m in nth r (li n) (0,0,0,0)).
 destruct (diagonale U) as [e [Ne De]]. destruct (H e) as [f [D [Gl [En [Bo Pe]]]]]. exists (mv 1 f). pose proof D as [So [N0 _]]. assert (B0: bon (f 0)) by (apply (So (-1) 1); lra). assert (A0: arret (mv 1 f) 0) by now apply nul_arret.
 assert (NP: forall t, t<>0 -> ~arret (mv 1 f) t) by (intros t Ht A; apply Ne,Pe; now exists t).
 split; auto. split; auto. split. { destruct (dis 1 ltac:(lra) f 0 B0) as [d13 [d12 d23]]. destruct A0 as [[a b] [[a' b'] [a'' b'']]]. unfold energie,cinetique,potentiel. rewrite a,b,a',b',a'',b'',d12,d13,d23. unfold ene in En. destruct (N0 A3) as [u3 v3]. destruct (N0 A2) as [u2 v2]. destruct (N0 A1) as [u1 v1]. rewrite u1,u2,u3,v1,v2,v3 in En. unfold Rdiv. rewrite !Rinv_inv. lra. }
 split; auto. split; auto. split. { intros P HP Me. apply (NP P HP). now apply periode_arret. }
 intros n I. assert (J: In (inv4 (f 0)) (li n)) by (apply in_flat_map; exists (cotes (mv 1 f)); split; auto; now apply inv4_deux).
 destruct (In_nth _ _ (0,0,0,0) J) as [r [_ Hr]]. apply (De f D (Cantor.to_nat (n,r))). unfold U. rewrite Cantor.cancel_of_to. now symmetry. Qed.
Print Assumptions non_denombrable.
