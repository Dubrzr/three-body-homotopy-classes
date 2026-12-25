(* Le chemin de liaison, m tours, arret, m tours, arret, ne change ni le mot reduit ni les noms, quel que soit m. *)
From Coq Require Import List Arith Bool ZArith.
Require Import Real9 Chemin9 Boucle10 Reduit10 Tour11 Figures11 Atlas9 Atlas10 Don9 Mots11 FiguresJ. Require Import Reduit10. Import ListNotations. Open Scope nat_scope.
Notation mk := (motk lkP lkF lkY lkZ lkK).
Definition nt := (1,2,3). Definition nt' := (2,1,3).
Definition w_ : list nat := [1;2;3;1;3;2;1;3;2;1;3;2;3;1;2;3]. Definition w'_ : list nat := [2;1;3;2;3;1;2;3;1;2;3;1;3;2;1;3].
Definition puis (m:nat) (l:list nat) : list nat := concat (repeat l m).
Lemma tour_n : lets nt (kb lkP lkF lkY lkZ lkK Tm) = w_ /\ fs nt (kb lkP lkF lkY lkZ lkK Tm) = nt. Proof. split; vm_compute; reflexivity. Qed.
Lemma tour_n' : lets nt' (kb lkP lkF lkY lkZ lkK Tm) = w'_ /\ fs nt' (kb lkP lkF lkY lkZ lkK Tm) = nt'. Proof. split; vm_compute; reflexivity. Qed.
Lemma arret_n : red (lets nt (kb lkP lkF lkY lkZ lkK Fr)) = [3] /\ fs nt (kb lkP lkF lkY lkZ lkK Fr) = nt'. Proof. split; vm_compute; reflexivity. Qed.
Lemma arret_n' : red (lets nt' (kb lkP lkF lkY lkZ lkK Fr)) = [3] /\ fs nt' (kb lkP lkF lkY lkZ lkK Fr) = nt. Proof. split; vm_compute; reflexivity. Qed.
Lemma mk_cons b l : retourne_miroir b = false -> mk false (b::l) = kb lkP lkF lkY lkZ lkK b++mk false l. Proof. intro H. cbn [motk xorb]. now rewrite H. Qed.
Lemma tours_n s w : lets s (kb lkP lkF lkY lkZ lkK Tm) = w -> fs s (kb lkP lkF lkY lkZ lkK Tm) = s -> forall m l, lets s (mk false (repeat Tm m++l)) = puis m w++lets s (mk false l) /\ fs s (mk false (repeat Tm m++l)) = fs s (mk false l).
Proof. intros H1 H2. induction m as [|m IH]; intro l. split; reflexivity. cbn [repeat app]. rewrite mk_cons by reflexivity. rewrite lets_app,fs_app,H1,H2. destruct (IH l) as [a b]. rewrite a,b. split; [|reflexivity]. unfold puis. cbn [repeat concat]. now rewrite app_assoc. Qed.
Lemma puis_d m l : puis (S m) l = l++puis m l. Proof. reflexivity. Qed.
Lemma puis_S m l : puis (S m) l = puis m l++l.
Proof. induction m as [|m IH]. unfold puis. cbn [repeat concat app]. now rewrite app_nil_r. rewrite (puis_d (S m)),IH. rewrite app_assoc. f_equal. rewrite <- puis_d. exact IH. Qed.
Lemma sandwich : [3]++w'_ = rev w_++[3]. Proof. reflexivity. Qed.
Lemma lien_rien m : rl (puis m w_++[3]++puis m w'_++[3]) [].
Proof. induction m as [|m IH]. exact (rl_pas [] 3 [] [] (rl_fin [])). rewrite puis_S. replace (puis (S m) w'_) with (w'_++puis m w'_) by reflexivity.
 eapply rl_trans; [|exact IH]. replace ((puis m w_++w_)++[3]++(w'_++puis m w'_)++[3]) with (puis m w_++(w_++rev w_)++([3]++puis m w'_++[3])).
 - pose proof (rl_revf (rev w_)) as H. rewrite rev_involutive in H. exact (rl_ctx (puis m w_) ([3]++puis m w'_++[3]) _ _ H).
 - rewrite <- !app_assoc. do 2 f_equal. Qed.
Theorem liaison m : rl (lets (1,2,3) (mk false (remplir m []))) [] /\ fs (1,2,3) (mk false (remplir m [])) = (1,2,3).
Proof. unfold remplir. destruct tour_n as [a1 a2]. destruct tour_n' as [b1 b2]. destruct arret_n as [c1 c2]. destruct arret_n' as [d1 d2].
 destruct (tours_n nt w_ a1 a2 m ([Fr]++repeat Tm m++[Fr]++[])) as [e1 e2]. fold nt. rewrite e1,e2. cbn [app]. rewrite mk_cons by reflexivity. rewrite lets_app,fs_app,c2.
 destruct (tours_n nt' w'_ b1 b2 m [Fr]) as [f1 f2]. rewrite f1,f2. rewrite mk_cons by reflexivity. cbn [motk]. rewrite app_nil_r,d2. split; [|reflexivity].
 pose proof (red_ok (lets nt (kb lkP lkF lkY lkZ lkK Fr))) as r1. rewrite c1 in r1. pose proof (red_ok (lets nt' (kb lkP lkF lkY lkZ lkK Fr))) as r2. rewrite d1 in r2.
 eapply rl_trans; [|exact (lien_rien m)]. apply rl_app. constructor. apply rl_app. exact r1. apply rl_app. constructor. exact r2. Qed.
Print Assumptions liaison.
