(* THEOREMES. Trois masses egales m>0, plan, moment cinetique nul, centre de masse au repos, sans collision. *)
From Coq Require Import Reals ZArith Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot.
Require Import Mecanique Forme2 Etats2 Limite2 Continu2 Mouvement2 Croissance2 Perm2 Taille2 Borne2 Bornee2 Loin2 Globale2 Final2.
Open Scope R_scope.
Lemma gsw12 m q : solution_globale m m m q -> solution_globale m m m (sw12 q). Proof. intros S t0. apply ssw12, S. Qed.
Lemma gsw23 m q : solution_globale m m m q -> solution_globale m m m (sw23 q). Proof. intros S t0. apply ssw23, S. Qed.
Lemma nsw12' m1 m2 m3 t0 q : sol_nulle m1 m2 m3 t0 q -> sol_nulle m2 m1 m3 t0 (sw12 q).
Proof. intros [N [t [H1 [H2 [H3 H4]]]]]. constructor. intros; apply nsw12; auto. exists t. unfold impx,impy,moment in *; simpl in *. repeat split; auto; lra. Qed.
Lemma nsw23' m1 m2 m3 t0 q : sol_nulle m1 m2 m3 t0 q -> sol_nulle m1 m3 m2 t0 (sw23 q).
Proof. intros [N [t [H1 [H2 [H3 H4]]]]]. constructor. intros; apply nsw23; auto. exists t. unfold impx,impy,moment in *; simpl in *. repeat split; auto; lra. Qed.
Lemma bsw12 t0 q : bornee t0 q -> bornee t0 (sw12 q).
Proof. intros [a [M [Ha H]]]. exists a,M. split; auto. intros t Ht. destruct (H t Ht) as [h1 [h2 h3]]. unfold D12,D13,D23 in *; simpl. rewrite (ds (x2 q t) (y2 q t) (x1 q t) (y1 q t)). auto. Qed.
Lemma bsw23 t0 q : bornee t0 q -> bornee t0 (sw23 q).
Proof. intros [a [M [Ha H]]]. exists a,M. split; auto. intros t Ht. destruct (H t Ht) as [h1 [h2 h3]]. unfold D12,D13,D23 in *; simpl. rewrite (ds (x3 q t) (y3 q t) (x2 q t) (y2 q t)). auto. Qed.

(* THEOREME 1. Une solution definie pour tout temps, d'energie negative, met chacun des trois corps au milieu au moins une fois. *)
Theorem chacun_son_tour m q : 0<m -> solution_globale m m m q -> forall k, (1<=k<=3)%nat -> exists t, type k q t.
Proof. intros M S k Hk. assert (E: k = 1%nat \/ k = 2%nat \/ k = 3%nat) by lia. destruct E as [->|[->| ->]].
 - exact (g3 m M (sw23 (sw12 q)) (gsw23 _ _ (gsw12 _ _ S))). - exact (g3 m M (sw23 q) (gsw23 _ _ S)). - exact (g3 m M q S). Qed.
(* THEOREME 2. Une solution bornee dans le futur (aucune hypothese sur l'energie) met chacun des trois corps au milieu une infinite de fois. *)
Theorem chacun_a_l_infini m t0 q : 0<m -> sol_nulle m m m t0 q -> bornee t0 q -> forall k, (1<=k<=3)%nat -> forall T, exists t, T<t /\ t0<t /\ type k q t.
Proof. intros M S B k Hk. assert (E: k = 1%nat \/ k = 2%nat \/ k = 3%nat) by lia. destruct E as [->|[->| ->]].
 - exact (b3 m M t0 (sw23 (sw12 q)) (nsw23' _ _ _ _ _ (nsw12' _ _ _ _ _ S)) (bsw23 _ _ (bsw12 _ _ B))). - exact (b3 m M t0 (sw23 q) (nsw23' _ _ _ _ _ S) (bsw23 _ _ B)). - exact (b3 m M t0 q S B). Qed.
(* Mouvement periodique, au sens le plus large : les trois distances sont periodiques (le triangle revient a sa forme et a sa taille, a une isometrie pres). *)
Definition periodique (q:mouvement) := exists P, 0<P /\ forall t, D12 q (t+P) = D12 q t /\ D13 q (t+P) = D13 q t /\ D23 q (t+P) = D23 q t.
Lemma cont_borne (f:R->R) a b : a<=b -> (forall x, a<=x<=b -> continuous f x) -> exists M, forall x, a<=x<=b -> f x<=M.
Proof. intros L C. destruct (continuity_ab_maj f a b L) as [x [H _]]. intros y Hy. apply continuity_pt_filterlim, C, Hy. exists (f x). exact H. Qed.
Lemma periodique_bornee m1 m2 m3 t0 q : (forall t, t0<t -> newton m1 m2 m3 q t) -> periodique q -> bornee t0 q.
Proof. intros N [P [PP H]]. set (a := t0+1).
 assert (C: forall t, a<=t<=a+P -> continuous (D12 q) t /\ continuous (D13 q) t /\ continuous (D23 q) t).
 { intros t Ht. assert (t0<t) by (unfold a in *; lra). repeat split; eapply cont_d; [apply (dd12 m1 m2 m3 t0 q N)|apply (dd13 m1 m2 m3 t0 q N)|apply (dd23 m1 m2 m3 t0 q N)]; auto. }
 destruct (cont_borne (D12 q) a (a+P) ltac:(lra) (fun t h => proj1 (C t h))) as [A1 B1]. destruct (cont_borne (D13 q) a (a+P) ltac:(lra) (fun t h => proj1 (proj2 (C t h)))) as [A2 B2]. destruct (cont_borne (D23 q) a (a+P) ltac:(lra) (fun t h => proj2 (proj2 (C t h)))) as [A3 B3].
 set (M := Rmax A1 (Rmax A2 A3)). assert (m1' : A1<=M) by apply Rmax_l. assert (m2': A2<=M) by (eapply Rle_trans; [apply Rmax_l|apply Rmax_r]). assert (m3': A3<=M) by (eapply Rle_trans; [apply Rmax_r|apply Rmax_r]).
 exists a,M. split. unfold a; lra.
 assert (I: forall n:nat, forall t, a<=t<=a+INR n*P+P -> D12 q t<=M /\ D13 q t<=M /\ D23 q t<=M).
 { induction n as [|n IH]; intros t Ht. - simpl in Ht. pose proof (B1 t ltac:(lra)). pose proof (B2 t ltac:(lra)). pose proof (B3 t ltac:(lra)). lra.
   - rewrite S_INR in Ht. destruct (Rle_or_lt t (a+INR n*P+P)) as [h|h]. apply IH; lra. assert (0<=INR n*P) by (apply Rmult_le_pos; [apply pos_INR|lra]). destruct (H (t-P)) as [e1 [e2 e3]]. replace (t-P+P) with t in * by ring. rewrite e1,e2,e3. apply IH. lra. }
 intros t Ht. destruct (nfloor_ex ((t-a)/P)) as [n [_ Hn]]. apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; auto].
 apply (I n t). split; auto. assert (K: (t-a)/P*P<(INR n+1)*P) by (apply Rmult_lt_compat_r; auto). replace ((t-a)/P*P) with (t-a) in K by (field; lra). lra. Qed.
Theorem periodique_chacun m t0 q : 0<m -> sol_nulle m m m t0 q -> periodique q -> forall k, (1<=k<=3)%nat -> forall T, exists t, T<t /\ t0<t /\ type k q t.
Proof. intros M S P. apply (chacun_a_l_infini m t0 q M S). apply (periodique_bornee m m m t0 q (sn_n _ _ _ _ _ S) P). Qed.
(* ---- suites ---- *)
(* Suite des alignements d'un mouvement : tau enumere tous les alignements dans l'ordre, sigma donne leur type. *)
Definition realise (q:mouvement) (sigma:Z->nat) := exists tau:Z->R, (forall n, tau n<tau (n+1)%Z) /\ (forall n, type (sigma n) q (tau n)) /\ (forall t k, type k q t -> exists n, tau n = t /\ sigma n = k).
(* THEOREME 3. Une suite qui oublie un des trois symboles n'est realisee par aucune solution. *)
Theorem suite_sans_oubli m sigma k : 0<m -> (1<=k<=3)%nat -> (forall n, sigma n <> k) -> ~ exists q, solution_globale m m m q /\ realise q sigma.
Proof. intros M Hk O [q [S [tau [_ [_ H]]]]]. destruct (chacun_son_tour m q M S k Hk) as [t h]. destruct (H t k h) as [n [_ e]]. exact (O n e). Qed.
Definition alternee (i j:nat) (n:Z) : nat := if Z.even n then i else j.
Corollary suite_2323 m : 0<m -> ~ exists q, solution_globale m m m q /\ realise q (alternee 2 3).
Proof. intro M. apply (suite_sans_oubli m _ 1 M). lia. intro n. unfold alternee. destruct (Z.even n); discriminate. Qed.
(* meme conclusion pour un mouvement periodique, sans rien supposer de l'energie *)
Theorem suite_periodique m sigma k : 0<m -> (1<=k<=3)%nat -> (forall n, sigma n <> k) -> ~ exists q, (forall t0, sol_nulle m m m t0 q) /\ periodique q /\ realise q sigma.
Proof. intros M Hk O [q [S [P [tau [_ [_ H]]]]]]. destruct (periodique_chacun m 0 q M (S 0) P k Hk 0) as [t [_ [_ h]]]. destruct (H t k h) as [n [_ e]]. exact (O n e). Qed.
Corollary periodique_2323 m : 0<m -> ~ exists q, (forall t0, sol_nulle m m m t0 q) /\ periodique q /\ realise q (alternee 2 3).
Proof. intro M. apply (suite_periodique m _ 1 M). lia. intro n. unfold alternee. destruct (Z.even n); discriminate. Qed.
Print Assumptions suite_2323.
Print Assumptions periodique_2323.
Print Assumptions chacun_a_l_infini.
