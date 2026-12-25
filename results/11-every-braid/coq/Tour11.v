(* Une liste fermee de maillons qui s'emboitent, sans rien demander aux renumerotations : au bout d'un tour, le mouvement se repete a une rotation pres et a un echange de places pres. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 Boucle10 Reseau10.
Import ListNotations. Open Scope R_scope.
(* position du corps i *)
Definition px (q:mouvement) (i:nat) : R->R := match i with 1%nat => x1 q | 2%nat => x2 q | _ => x3 q end.
Definition py (q:mouvement) (i:nat) : R->R := match i with 1%nat => y1 q | 2%nat => y2 q | _ => y3 q end.
(* un temps P plus tard, le corps s i est a la place du corps i, a la rotation d'angle a pres *)
Definition releve (q:mouvement) (P a:R) (s:nat->nat) := forall t i, lt2 i -> px q (s i) (t+P) = cos a*px q i t-sin a*py q i t /\ py q (s i) (t+P) = sin a*px q i t+cos a*py q i t.
Definition pX (y:etat) (i:nat) : R := match i with 1%nat => (1*y A3 CX+(-1)*y A2 CX)/(2+1) | 2%nat => (1*y A3 CX+(1+1)*y A2 CX)/(2+1) | _ => ((-2)*y A3 CX+(-1)*y A2 CX)/(2+1) end.
Definition pY (y:etat) (i:nat) : R := match i with 1%nat => (1*y A3 CY+(-1)*y A2 CY)/(2+1) | 2%nat => (1*y A3 CY+(1+1)*y A2 CY)/(2+1) | _ => ((-2)*y A3 CY+(-1)*y A2 CY)/(2+1) end.
Lemma px_mv Q i t : px (mv 1 Q) i t = pX (Q t) i. Proof. destruct i as [|[|[|i]]]; reflexivity. Qed.
Lemma py_mv Q i t : py (mv 1 Q) i t = pY (Q t) i. Proof. destruct i as [|[|[|i]]]; reflexivity. Qed.
Lemma px_rot c s y i : pX (rot c s y) i = c*pX y i-s*pY y i. Proof. destruct i as [|[|[|i]]]; unfold pX,pY,rot; field. Qed.
Lemma py_rot c s y i : pY (rot c s y) i = s*pX y i+c*pY y i. Proof. destruct i as [|[|[|i]]]; unfold pX,pY,rot; field. Qed.
Lemma tau_lt2 k j : lt2 k -> lt2 j -> lt2 (tau k j). Proof. unfold lt2. intros [->|[->| ->]] [->|[->| ->]]; cbn; auto. Qed.
Lemma im_lt2 ks j : tous2 ks -> lt2 j -> lt2 (im ks j). Proof. intros H J. induction ks as [|k r IH]; cbn [im]; auto. apply tau_lt2. apply H; now left. apply IH. intros x Hx; apply H; now right. Qed.
Lemma pm_pos k y j : lt2 k -> bon y -> lt2 j -> pX (pm k y) (tau k j) = pX y j /\ pY (pm k y) (tau k j) = pY y j.
Proof. intros Hk [_ [h1 [h2 _]]] Hj. destruct Hk as [->|[->| ->]]; destruct Hj as [->|[->| ->]]; cbn [tau pX pY pm ng]; rewrite ?h1,?h2; split; field. Qed.
Lemma act_pos ks y j : tous2 ks -> bon y -> lt2 j -> pX (act ks y) (im ks j) = pX y j /\ pY (act ks y) (im ks j) = pY y j.
Proof. intros H B J. induction ks as [|k r IH]; cbn [act im]; auto. assert (Hr: tous2 r) by (intros x Hx; apply H; now right). destruct (IH Hr) as [i1 i2]. destruct (pm_pos k (act r y) (im r j) ltac:(apply H; now left) (act_bon r y B) (im_lt2 r j Hr J)) as [e1 e2]. rewrite e1,e2. auto. Qed.
Section B.
Variables (tm:R)(L:list lien)(c:v4->v4). Hypotheses (t0m:0<tm)(HL:chem tm c L c)(L0:L<>[]).
Definition d0 : lien := Li 0 c c (fun _ _ _ _ => 0) (fun _ => 0).
Definition n := length L.
Lemma n0 : (0<n)%nat. Proof. unfold n. destruct L; [congruence|simpl; lia]. Qed.
Definition rg (l:Z) : nat := Z.to_nat (l mod Z.of_nat n).
Lemma rg_lt l : (rg l<n)%nat. Proof. unfold rg. pose proof n0. pose proof (Z.mod_pos_bound l (Z.of_nat n) ltac:(lia)). lia. Qed.
Lemma rg_per l : rg (l+Z.of_nat n)%Z = rg l. Proof. unfold rg. f_equal. rewrite <- (Z_mod_plus_full l 1 (Z.of_nat n)). f_equal. lia. Qed.
Lemma rg_S l : ((S (rg l)<n)%nat /\ rg (l+1)%Z = S (rg l)) \/ (S (rg l) = n /\ rg (l+1)%Z = 0%nat).
Proof. unfold rg. pose proof n0 as M. pose proof (Z.mod_pos_bound l (Z.of_nat n) ltac:(lia)) as B. pose proof (Z.div_mod l (Z.of_nat n) ltac:(lia)) as D. destruct (Z.eq_dec (l mod Z.of_nat n) (Z.of_nat n-1)) as [E|E].
 - right. split. lia. replace ((l+1) mod Z.of_nat n)%Z with 0%Z. reflexivity. apply (Z.mod_unique _ _ (l/Z.of_nat n+1)). left; lia. lia.
 - left. replace ((l+1) mod Z.of_nat n)%Z with (l mod Z.of_nat n+1)%Z. split; lia. apply (Z.mod_unique _ _ (l/Z.of_nat n)). left; lia. lia. Qed.
Lemma rg_nat i : (i<n)%nat -> rg (Z.of_nat i) = i. Proof. intro H. unfold rg. rewrite Z.mod_small by lia. apply Nat2Z.id. Qed.
Definition at_ (l:Z) : lien := nth (rg l) L d0.
Lemma at_per l : at_ (l+Z.of_nat n)%Z = at_ l. Proof. unfold at_. now rewrite rg_per. Qed.
Lemma at_bon l : bonl tm (at_ l). Proof. apply (chem_nth tm d0 L c c HL (rg l) (rg_lt l)). Qed.
Lemma at_suiv l : ld (at_ l) = lg (at_ (l+1)%Z).
Proof. unfold at_. destruct (chem_nth tm d0 L c c HL (rg l) (rg_lt l)) as [_ [_ [h1 h2]]]. destruct (rg_S l) as [[a b]|[a b]]; rewrite b.
 - apply h1. exact a. - rewrite h2 by exact a. symmetry. apply (chem_nth tm d0 L c c HL 0%nat n0). reflexivity. Qed.
Lemma HM l : maillon tm (lk (at_ l)) (lg (at_ l)) (lg (at_ (l+1)%Z)) (lN (at_ l)) (lT (at_ l)). Proof. rewrite <- at_suiv. apply at_bon. Qed.
Notation nx := (fun l => l+1)%Z. Notation pv := (fun l => l-1)%Z.
Lemma npz l : (l-1+1 = l)%Z. Proof. lia. Qed. Lemma pnz l : (l+1-1 = l)%Z. Proof. lia. Qed.
Notation Sol := (solch Z nx (fun l => lN (at_ l))).
Lemma existe : exists z s, Sol z s.
Proof. exact (chaine Z nx pv pnz tm (fun l => lk (at_ l)) (fun l => lg (at_ l)) (fun l => lN (at_ l)) (fun l => lT (at_ l)) HM). Qed.
Section S.
Variables (z:Z->v4)(s:Z->R). Hypothesis HS : Sol z s.
Lemma sol_per : (forall l, z (l+Z.of_nat n)%Z = z l) /\ forall l, s (l+Z.of_nat n)%Z = s l.
Proof. assert (H': Sol (fun l => z (l+Z.of_nat n)%Z) (fun l => s (l+Z.of_nat n)%Z)). { destruct HS as [a b d]. constructor; auto. intros l i. replace (l+1+Z.of_nat n)%Z with (l+Z.of_nat n+1)%Z by lia. rewrite <- (at_per l). apply d. }
 destruct (chaine_unique Z nx pv npz tm (fun l => lk (at_ l)) (fun l => lg (at_ l)) (fun l => lN (at_ l)) (fun l => lT (at_ l)) HM _ _ _ _ H' HS) as [a b]. auto. Qed.
Definition Kz (l:Z) := lk (at_ l). Definition Wz (l:Z) := lg (at_ l) (z l). Definition Tz (l:Z) := lT (at_ l) (s l).
Lemma HV l : vol tm (Kz l) (Wz l) (Wz (l+1)%Z) (Tz l).
Proof. exact (solch_vol Z nx tm (fun l => lk (at_ l)) (fun l => lg (at_ l)) (fun l => lN (at_ l)) (fun l => lT (at_ l)) HM z s l HS). Qed.
Lemma Kp l : Kz (l+Z.of_nat n)%Z = Kz l. Proof. unfold Kz. now rewrite at_per. Qed.
Lemma Wp l : Wz (l+Z.of_nat n)%Z = Wz l. Proof. unfold Wz. now rewrite at_per,(proj1 sol_per). Qed.
Lemma Tp l : Tz (l+Z.of_nat n)%Z = Tz l. Proof. unfold Tz. now rewrite at_per,(proj2 sol_per). Qed.
Notation ks := (map lk L).
Lemma kf_i i : (i<n)%nat -> kf Kz i = nth i ks 0%nat. Proof. intro H. unfold kf,Kz,at_. rewrite rg_nat by auto. rewrite (nth_indep ks 0%nat (lk d0)) by (rewrite map_length; exact H). now rewrite map_nth. Qed.
Lemma deb_i i : (i<=n)%nat -> deb6 (kf Kz) i = firstn i ks.
Proof. induction i as [|i IH]; intro H. reflexivity. cbn [deb6]. rewrite IH by lia. rewrite kf_i by lia. assert (Lk: (i<length ks)%nat) by (rewrite map_length; exact H). clear IH H. revert Lk. generalize ks as l. clear. induction i as [|i IH]; intros l H; destruct l as [|x l]; simpl in H; try lia. reflexivity. cbn [firstn nth app]. f_equal. apply IH. lia. Qed.
Lemma tous_k : tous2 ks. Proof. intros k Hk. apply in_map_iff in Hk. destruct Hk as [a [<- Ha]]. destruct (In_nth _ _ d0 Ha) as [i [Hi E]]. pose proof (HV (Z.of_nat i)) as q. unfold Kz,at_ in q. rewrite rg_nat in q by exact Hi. rewrite E in q. apply q. Qed.
Lemma tous_f i : tous2 (firstn i ks). Proof. intros k Hk. apply tous_k. revert Hk. generalize ks as l. clear. induction i as [|i IH]; intros l H; destruct l as [|x l]; simpl in *; try contradiction. destruct H; auto. Qed.
Lemma Lam_i i : (i<=n)%nat -> Lam Kz (Z.of_nat i) = fs (1,2,3)%nat (firstn i ks). Proof. intro H. rewrite Lam_n,deb_i by auto. apply im3_fs,tous_f. Qed.

(* ce que devient la numerotation : s i est le corps qui prend la place du corps i *)
Definition sg3 (p:et3) (i:nat) : nat := let '(a,b,c) := p in match i with 1%nat => a | 2%nat => b | _ => c end.
Definition Sg : et3 := fs (1,2,3)%nat ks.
Lemma Lam_N : Lam Kz (Z.of_nat n) = Sg. Proof. rewrite Lam_i by lia. unfold Sg. f_equal. replace n with (length ks) by (rewrite map_length; reflexivity). apply firstn_all. Qed.
Lemma map3_pas6 f p k : pas6 (map3 f p) k = map3 f (pas6 p k). Proof. destruct p as [[p1 p2] p3]. destruct k as [|[|[|[|k]]]]; reflexivity. Qed.
Lemma tiers3_map3 f p : tiers3 (map3 f p) = f (tiers3 p). Proof. destruct p as [[p1 p2] p3]. reflexivity. Qed.
Lemma pas6_inj' k a b : lt2 k -> pas6 a k = pas6 b k -> a = b. Proof. intros H E. rewrite <- (pas6_inv a k H),<- (pas6_inv b k H). now rewrite E. Qed.
Lemma ktt l : lt2 (Kz l). Proof. apply (HV l). Qed.
Lemma map3_id : map3 (sg3 Sg) (1,2,3)%nat = Sg. Proof. destruct Sg as [[p1 p2] p3]. reflexivity. Qed.
Lemma Lam_tour l : Lam Kz (l+Z.of_nat n)%Z = map3 (sg3 Sg) (Lam Kz l).
Proof. revert l. apply Zind2. rewrite Z.add_0_l,Lam_N,Lam_0. symmetry. apply map3_id. intro l. replace (l+1+Z.of_nat n)%Z with (l+Z.of_nat n+1)%Z by lia. rewrite !(Lam_S tm Kz Wz Tz HV),Kp,<- map3_pas6. split. now intros ->. apply pas6_inj',ktt. Qed.
Notation v := (lets (1,2,3)%nat ks).
Lemma lets_nth' l : forall i s0, (i<length l)%nat -> nth i (lets s0 l) 0%nat = tiers3 (fs s0 (firstn (S i) l)).
Proof. induction l as [|x l IH]; intros i s0 H; simpl in H. lia. destruct i as [|i]. reflexivity. cbn [lets nth]. rewrite IH by lia. reflexivity. Qed.
Lemma len_v' : length v = n. Proof. rewrite lets_len,map_length. reflexivity. Qed.
Definition ee (l:Z) : nat := tiers3 (Lam Kz (l+1)%Z).
Lemma ee_v i : (i<n)%nat -> ee (Z.of_nat i) = nth i v 0%nat.
Proof. intro Hi. unfold ee. replace (Z.of_nat i+1)%Z with (Z.of_nat (S i)) by lia. rewrite Lam_i by lia. rewrite lets_nth' by (rewrite map_length; exact Hi). reflexivity. Qed.
Lemma ee_tour l : ee (l+Z.of_nat n)%Z = sg3 Sg (ee l). Proof. unfold ee. replace (l+Z.of_nat n+1)%Z with (l+1+Z.of_nat n)%Z by lia. rewrite Lam_tour. apply tiers3_map3. Qed.
(* les solutions et l'echange des noms *)
Lemma act_sol' (l:list nat) (f:R->etat) A B : sol 1 f A B -> sol 1 (fun t => act l (f t)) A B. Proof. intro H. induction l as [|k r IH]; cbn [act]; auto. exact (sol_pm k _ A B IH). Qed.
Theorem Q_tour : exists c0 s0, c0^2+s0^2 = 1 /\ forall t, Q Wz Tz (t+Per Tz n) = rot c0 s0 (act ks (Q Wz Tz t)).
Proof. pose proof (Q_ok tm Kz Wz Tz t0m HV) as OK. destruct (proj1 (proj2 (proj2 (proj2 OK))) n) as [c0 [s0 [cs E]]]. exists c0,s0. split; auto. replace (tt6 (Tf Tz) n) with (Per Tz n) in E by apply tz_pos. rewrite Pm_act in E.
 rewrite deb_i in E by lia. replace (firstn n ks) with ks in E by (symmetry; replace n with (length ks) by (rewrite map_length; reflexivity); apply firstn_all).
 unfold wf in E. pose proof (Wp 0%Z) as w0. rewrite Z.add_0_l in w0. rewrite w0,<- (proj1 (proj2 OK)) in E. intro t. set (Pe := Per Tz n) in *. set (B := Rabs t+1).
 pose proof (sol_dec 1 (Q Wz Tz) (Pe-B) (Pe+B) (-Pe) (proj1 OK _ _)) as S1. replace (Pe-B+-Pe) with (-B) in S1 by ring. replace (Pe+B+-Pe) with B in S1 by ring.
 pose proof (sol_rot 1 c0 s0 _ (-B) B cs (act_sol' ks _ _ _ (proj1 OK (-B) B))) as S2. pose proof (unicite _ _ (-B) B 0 S1 S2 ltac:(unfold B; pose proof (Rabs_pos t); lra)) as U. cbv beta in U. replace (t+Pe) with (t- -Pe) by ring. apply U.
 replace (0- -Pe) with Pe by ring. exact E. unfold B; pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra. Qed.
(* positions des corps, par leur numero *)
Theorem fini_perm : exists (q:mouvement) (P a:R) (tau:Z->R) (e:Z->nat), solution_globale 1 1 1 q /\ 0<P /\ releve q P a (sg3 Sg) /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat n)%Z = tau l+P) /\ (forall l, type (e l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ e l = k) /\ (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\
 (forall l, e (l+Z.of_nat n)%Z = sg3 Sg (e l)) /\ (forall i, (i<n)%nat -> e (Z.of_nat i) = nth i v 0%nat).
Proof. destruct Q_tour as [co [si [cs QP]]]. destruct (Boucle10.angle co si cs) as [a [Ca Sa]]. subst co si. set (P := Per Tz n) in *. pose proof (Q_ok tm Kz Wz Tz t0m HV) as OK.
 exists (mv 1 (Q Wz Tz)),P,a,(fun l => tz Tz (l+1)%Z),ee. split. exact (Q_glob tm Kz Wz Tz t0m HV). split. exact (Per0 tm Kz Wz Tz t0m HV n n0).
 split. { intros t i Hi. assert (E: sg3 Sg i = im ks i). { unfold Sg. rewrite <- im3_fs by exact tous_k. destruct Hi as [->|[->| ->]]; reflexivity. } rewrite E.
   assert (B: bon (Q Wz Tz t)) by exact (bonQ tm Kz Wz Tz t0m HV t). destruct (act_pos ks (Q Wz Tz t) i tous_k B Hi) as [p1 p2]. rewrite !(px_mv _ _ (t+P)),!(px_mv _ _ t),!(py_mv _ _ (t+P)),!(py_mv _ _ t),QP. fold P. rewrite <- p1,<- p2. split; [apply px_rot|apply py_rot]. }
 split. intro l. pose proof (tzi tm Kz Wz Tz HV (l+1)%Z). lra. split. intro l. replace (l+Z.of_nat n+1)%Z with (l+1+Z.of_nat n)%Z by lia. exact (tz_per Tz n n0 Tp (l+1)%Z).
 split. intro l. exact (Q_type tm Kz Wz Tz t0m HV (l+1)%Z).
 split. intros t k Hk. destruct (Q_tous tm Kz Wz Tz t0m HV t k Hk) as [l [E1 E2]]. exists (l-1)%Z. unfold ee. replace (l-1+1)%Z with l by lia. split; auto.
 split. intros l t t' h h'. apply (Q_sens tm Kz Wz Tz t0m HV (l+1)%Z). replace (l+1-1)%Z with (l-1+1)%Z by lia. exact h. exact h'.
 split. exact ee_tour. exact ee_v. Qed.
End S.
Theorem boucle_perm : let v := lets (1,2,3)%nat (map lk L) in let s := fs (1,2,3)%nat (map lk L) in
 exists (q:mouvement) (P a:R) (tau:Z->R) (e:Z->nat), solution_globale 1 1 1 q /\ 0<P /\ releve q P a (sg3 s) /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (length v))%Z = tau l+P) /\ (forall l, type (e l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ e l = k) /\ (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\
 (forall l, e (l+Z.of_nat (length v))%Z = sg3 s (e l)) /\ (forall i, (i<length v)%nat -> e (Z.of_nat i) = nth i v 0%nat).
Proof. cbv zeta. destruct existe as [z [s HS]]. rewrite len_v'. exact (fini_perm z s HS). Qed.
End B.
Print Assumptions boucle_perm.
