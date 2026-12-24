(* Une liste fermee de maillons qui s'emboitent, et dont les renumerotations se compensent, donne un mouvement periodique a une rotation pres, avec tous ses alignements. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 Boucle10 Reseau10.
Import ListNotations. Open Scope R_scope.
Section B.
Variables (tm:R)(L:list lien)(c:v4->v4). Hypotheses (t0m:0<tm)(HL:chem tm c L c)(L0:L<>[])(HF:fs (1,2,3)%nat (map lk L) = (1,2,3)%nat).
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
Lemma Lam_N : Lam Kz (Z.of_nat n) = (1,2,3)%nat. Proof. rewrite Lam_i by lia. replace n with (length ks) by (rewrite map_length; reflexivity). now rewrite firstn_all. Qed.
Lemma lets_nth l : forall i s0, (i<length l)%nat -> nth i (lets s0 l) 0%nat = tiers3 (fs s0 (firstn (S i) l)).
Proof. induction l as [|x l IH]; intros i s0 H; simpl in H. lia. destruct i as [|i]. reflexivity. cbn [lets nth]. rewrite IH by lia. reflexivity. Qed.
Notation v := (lets (1,2,3)%nat ks).
Lemma len_v : length v = n. Proof. rewrite lets_len,map_length. reflexivity. Qed.
Lemma lettre l : tiers3 (Lam Kz (l+1)%Z) = sig v l.
Proof. assert (P: forall i, (i<n)%nat -> tiers3 (Lam Kz (Z.of_nat i+1)%Z) = nth i v 0%nat). { intros i Hi. replace (Z.of_nat i+1)%Z with (Z.of_nat (S i)) by lia. rewrite Lam_i by lia. rewrite lets_nth by (rewrite map_length; exact Hi). reflexivity. }
 unfold sig. rewrite len_v. fold (rg l). revert l. pose proof (Lam_per tm Kz Wz Tz HV n n0 Kp Lam_N) as LP.
 assert (R: forall (q:Z) (i:nat), (i<n)%nat -> tiers3 (Lam Kz (Z.of_nat i+q*Z.of_nat n+1)%Z) = nth i v 0%nat).
 { intros q i Hi. rewrite <- P by auto. f_equal. revert q. apply Zind2. now rewrite Z.mul_0_l,Z.add_0_r. intro q. replace (Z.of_nat i+(q+1)*Z.of_nat n+1)%Z with (Z.of_nat i+q*Z.of_nat n+1+Z.of_nat n)%Z by lia. rewrite LP. tauto. }
 intro l. rewrite <- (R (l/Z.of_nat n)%Z (rg l) (rg_lt l)). f_equal. f_equal. pose proof n0. pose proof (Z.mod_pos_bound l (Z.of_nat n) ltac:(lia)). pose proof (Z.div_mod l (Z.of_nat n) ltac:(lia)). unfold rg. rewrite Z2Nat.id by lia. lia. Qed.
Theorem fini : exists (q:mouvement) (P a:R) (tau:Z->R), solution_globale 1 1 1 q /\ 0<P /\ tourne q P a /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (length v))%Z = tau l+P) /\ (forall l, type (sig v l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ sig v l = k) /\ forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0.
Proof. destruct (Q_per tm Kz Wz Tz t0m HV n Wp Lam_N) as [co [si [cs QP]]]. destruct (Boucle10.angle co si cs) as [a [Ca Sa]]. subst co si. set (P := Per Tz n) in *.
 exists (mv 1 (Q Wz Tz)),P,a,(fun l => tz Tz (l+1)%Z). split. exact (Q_glob tm Kz Wz Tz t0m HV). split. exact (Per0 tm Kz Wz Tz t0m HV n n0). split. { intro t. cbn [mv x1 y1 x2 y2 x3 y3]. rewrite QP. unfold rot. repeat split; field. }
 split. intro l. pose proof (tzi tm Kz Wz Tz HV (l+1)%Z). lra. split. intro l. rewrite len_v. replace (l+Z.of_nat n+1)%Z with (l+1+Z.of_nat n)%Z by lia. exact (tz_per Tz n n0 Tp (l+1)%Z).
 split. intro l. rewrite <- lettre. exact (Q_type tm Kz Wz Tz t0m HV (l+1)%Z).
 split. intros t k Hk. destruct (Q_tous tm Kz Wz Tz t0m HV t k Hk) as [l [E1 E2]]. exists (l-1)%Z. replace (l-1+1)%Z with l by lia. split; auto. rewrite <- lettre. now replace (l-1+1)%Z with l by lia.
 intros l t t' h h'. apply (Q_sens tm Kz Wz Tz t0m HV (l+1)%Z). replace (l+1-1)%Z with (l-1+1)%Z by lia. exact h. exact h'. Qed.
End S.
Theorem boucle : exists (q:mouvement) (P a:R) (tau:Z->R), solution_globale 1 1 1 q /\ 0<P /\ tourne q P a /\ let v := lets (1,2,3)%nat (map lk L) in
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (length v))%Z = tau l+P) /\ (forall l, type (sig v l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ sig v l = k) /\ forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0.
Proof. destruct existe as [z [s HS]]. exact (fini z s HS). Qed.
End B.
Print Assumptions boucle.
