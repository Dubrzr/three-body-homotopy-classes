(* L'angle total d'une boucle depend continument du moment j ; valeurs intermediaires. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Bouts Sym Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 Reseau10 EtatJ Proche AngleJ TourJ VolJ MaillonJ ChaineJ BoucleJ.
Import ListNotations. Open Scope R_scope.
Lemma fin_min n (P:nat->R->Prop) : (forall i d e, 0<e -> e<=d -> P i d -> P i e) -> (forall i, (i<n)%nat -> exists d, 0<d /\ P i d) -> exists d, 0<d /\ forall i, (i<n)%nat -> P i d.
Proof. intro M. induction n as [|n IH]; intro H. exists 1. split. lra. intros; lia. destruct (IH ltac:(intros; apply H; lia)) as [d [d0 Hd]]. destruct (H n ltac:(lia)) as [e [e0 He]]. exists (Rmin d e). split. now apply Rmin_pos.
 intros i Hi. destruct (Nat.eq_dec i n) as [->|N]. apply (M n e). now apply Rmin_pos. apply Rmin_r. exact He. apply (M i d). now apply Rmin_pos. apply Rmin_l. apply Hd. lia. Qed.
Lemma somme_proche f g e n : (forall i, (i<n)%nat -> Rabs (f i-g i)<=e) -> Rabs (sommeR f n-sommeR g n)<=INR n*e.
Proof. induction n as [|n IH]; intro H. unfold sommeR; simpl. unfold Rminus. rewrite Rplus_opp_r,Rabs_R0. lra. rewrite !sommeR_S,S_INR. replace (sommeR f n+f n-(sommeR g n+g n)) with ((sommeR f n-sommeR g n)+(f n-g n)) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (IH ltac:(intros; apply H; lia)). pose proof (H n ltac:(lia)). lra. Qed.
Lemma sommeR_ext f g n : (forall i, (i<n)%nat -> f i = g i) -> sommeR f n = sommeR g n. Proof. induction n as [|n IH]; intro H. reflexivity. rewrite !sommeR_S,IH,H by (intros; try apply H; lia). reflexivity. Qed.
Section C.
Variables (tm j0:R)(L:list lienj)(c:v4->v4). Hypotheses (HL:chemj tm j0 c L c)(L0:L<>[]).
Notation n := (length L). Notation at_ := (BoucleJ.at_ L c). Notation rg := (BoucleJ.rg L).
Notation Sol j := (solch Z nx (fun l => jN (at_ l) j)).
Notation Th j z s := (Theta L c j z s).
Lemma rl l : (rg l<n)%nat. Proof. exact (rg_lt tm j0 L c HL L0 l). Qed.
Lemma at_rg l : at_ (Z.of_nat (rg l)) = at_ l. Proof. unfold BoucleJ.at_. f_equal. exact (rg_nat L _ (rl l)). Qed.
Lemma rg_div l : (l = Z.of_nat (rg l)+l/Z.of_nat n*Z.of_nat n)%Z. Proof. assert (N: (0<Z.of_nat n)%Z) by (destruct L; [congruence|simpl; lia]). unfold BoucleJ.rg,BoucleJ.n. pose proof (Z.mod_pos_bound l _ N). rewrite Z2Nat.id by lia. pose proof (Z.div_mod l (Z.of_nat n) ltac:(lia)). lia. Qed.
Lemma per_k {T:Type} (f:Z->T) m : (forall l, f (l+m)%Z = f l) -> forall k l, f (l+k*m)%Z = f l.
Proof. intros H. apply (Zind2 (fun k => forall l, f (l+k*m)%Z = f l)). intro l. f_equal. lia. intro k. split; intros I l. replace (l+(k+1)*m)%Z with (l+k*m+m)%Z by lia. rewrite H. apply I. rewrite <- (I l). replace (l+(k+1)*m)%Z with (l+k*m+m)%Z by lia. now rewrite H. Qed.
Lemma sol_rg j z s l : Rabs j<=j0 -> Sol j z s -> z l = z (Z.of_nat (rg l)) /\ z (l+1)%Z = z (Z.of_nat (rg l)+1)%Z /\ s l = s (Z.of_nat (rg l)).
Proof. intros Hj H. destruct (solj_per tm j0 L c HL L0 j Hj z s H) as [P1 P2]. pose proof (rg_div l) as E. set (r := Z.of_nat (rg l)) in *. set (k := (l/Z.of_nat n)%Z) in *. split; [|split].
 - rewrite E at 1. apply (per_k z (Z.of_nat n) P1). - rewrite E at 1. replace (r+k*Z.of_nat n+1)%Z with (r+1+k*Z.of_nat n)%Z by lia. apply (per_k z (Z.of_nat n) P1). - rewrite E at 1. apply (per_k s (Z.of_nat n) P2). Qed.
Lemma bon_i l : bonlj tm j0 (at_ l). Proof. exact (at_bon tm j0 L c HL L0 l). Qed.
Lemma exj j : Rabs j<=j0 -> exists z s, Sol j z s. Proof. intro Hj. apply chainej. intro p. exact (HCj tm j0 L c HL L0 j Hj p). Qed.
Lemma cont_sol j z s : Rabs j<=j0 -> Sol j z s -> forall e, 0<e -> exists d, 0<d /\ forall j' z' s', Rabs j'<=j0 -> Rabs (j'-j)<d -> Sol j' z' s' -> forall q, Rabs (co6 Z z' s' q-co6 Z z s q)<=e.
Proof. intros Hj H e He. pose proof H as [hz hs hf]. destruct (fin_min n (fun i d => forall j', Rabs j'<=j0 -> Rabs (j'-j)<d -> forall k, Rabs (jN (at_ (Z.of_nat i)) j' (z (Z.of_nat i)) (z (Z.of_nat i+1)%Z) (s (Z.of_nat i)) k-jN (at_ (Z.of_nat i)) j (z (Z.of_nat i)) (z (Z.of_nat i+1)%Z) (s (Z.of_nat i)) k)<=e/64)) as [d [d0 Hd]].
 { intros i d d' _ Ld K j' Hj' D. apply K; auto. lra. } { intros i _. apply (ml_j _ _ _ _ _ _ _ _ _ (bon_i (Z.of_nat i))); auto. lra. }
 exists d. split; auto. intros j' z' s' Hj' D H' q. replace e with (64*(e/64)) by field. apply (ecart (fun l => jN (at_ l) j) (fun l => jN (at_ l) j')); auto. intro p. exact (HCj tm j0 L c HL L0 j' Hj' p). lra.
 intros p k. destruct (sol_rg j z s p Hj H) as [e1 [e2 e3]]. rewrite e1,e2,e3,<- (at_rg p). apply Hd; auto. apply rl. Qed.
Lemma cont_Th j z s : Rabs j<=j0 -> Sol j z s -> forall e, 0<e -> exists d, 0<d /\ forall j' z' s', Rabs j'<=j0 -> Rabs (j'-j)<d -> Sol j' z' s' -> Rabs (Th j' z' s'-Th j z s)<e.
Proof. intros Hj H e He. pose proof H as [hz hs hf]. assert (n1: 0<INR n+1) by (pose proof (pos_INR n); lra). set (e1 := e/(INR n+1)). assert (e10: 0<e1) by (apply Rdiv_lt_0_compat; auto).
 destruct (fin_min n (fun i d => forall j' u u' t, Rabs j'<=j0 -> bx u -> bx u' -> Rabs t<=1 -> Rabs (j'-j)<d -> (forall k, Rabs (u k-z (Z.of_nat i) k)<d) -> (forall k, Rabs (u' k-z (Z.of_nat i+1)%Z k)<d) -> Rabs (t-s (Z.of_nat i))<d -> Rabs (jth (at_ (Z.of_nat i)) j' u u' t-jth (at_ (Z.of_nat i)) j (z (Z.of_nat i)) (z (Z.of_nat i+1)%Z) (s (Z.of_nat i)))<e1)) as [d [d0 Hd]].
 { intros i d d' _ Ld K j' u u' t Hj' Hu Hu' Ht D1 D2 D3 D4. apply K; auto; try lra; intro k; [pose proof (D2 k)|pose proof (D3 k)]; lra. } { intros i _. apply (ml_t _ _ _ _ _ _ _ _ _ (bon_i (Z.of_nat i))); auto. }
 destruct (cont_sol j z s Hj H (d/2) ltac:(lra)) as [d1 [d10 H1]]. exists (Rmin d d1). split. now apply Rmin_pos. intros j' z' s' Hj' D H'. pose proof (Rmin_l d d1). pose proof (Rmin_r d d1). pose proof H' as [hz' hs' _]. pose proof (H1 j' z' s' Hj' ltac:(lra) H') as K.
 assert (Kz: forall p k, Rabs (z' p k-z p k)<d). { intros p k. apply Rle_lt_trans with (d/2); [|lra]. destruct k; [exact (K (p,F1))|exact (K (p,F2))|exact (K (p,F3))|exact (K (p,F4))]. } assert (Ks: forall p, Rabs (s' p-s p)<d) by (intro p; apply Rle_lt_trans with (d/2); [exact (K (p,F5))|lra]).
 apply Rle_lt_trans with (INR n*e1). apply somme_proche. intros i Hi. left. unfold Az. apply Hd; auto. lra. unfold e1. apply Rmult_lt_reg_r with (INR n+1); auto. replace (INR n*(e/(INR n+1))*(INR n+1)) with (INR n*e) by (field; lra). pose proof (pos_INR n). nra. Qed.
Lemma Th_uni j z s z' s' : Rabs j<=j0 -> Sol j z s -> Sol j z' s' -> Th j z s = Th j z' s'.
Proof. intros Hj H H'. destruct (uniquej _ _ _ _ _ (HCj tm j0 L c HL L0 j Hj) H H') as [a b]. unfold Theta,Am. apply sommeR_ext. intros i _. unfold Az. now rewrite !a,b. Qed.
Theorem intermediaire j1 z1 s1 z2 s2 y : 0<=j1<=j0 -> Sol (-j1) z1 s1 -> Sol j1 z2 s2 -> Rmin (Th (-j1) z1 s1) (Th j1 z2 s2)<=y<=Rmax (Th (-j1) z1 s1) (Th j1 z2 s2) -> exists j z s, Rabs j<=j1 /\ Sol j z s /\ Th j z s = y.
Proof. intros Hj1 H1 H2 Hy. set (ph := fun x => -j1+2*j1*cl x). assert (Hph: forall x, Rabs (ph x)<=j1) by (intro x; unfold ph; pose proof (cl01 x); apply Rabs_le; nra). assert (Hp0: forall x, Rabs (ph x)<=j0) by (intro x; pose proof (Hph x); lra).
 set (Va := fun x v => exists z s, Sol (ph x) z s /\ v = Th (ph x) z s). set (h := fun x => iota (Va x)).
 assert (E: forall x z s, Sol (ph x) z s -> h x = Th (ph x) z s). { intros x z s H. assert (U: forall v, Va x v -> v = Th (ph x) z s) by (intros v [z' [s' [H' ->]]]; now apply Th_uni). apply U. apply (iota_correct (V := R_CompleteNormedModule) (Va x)). exists (Th (ph x) z s). split. exists z,s. auto. intros v Hv. symmetry. now apply U. }
 assert (C: forall x, continuous h x). { intro x. apply eps_cont. intros e He. destruct (exj (ph x) (Hp0 x)) as [z [s H]]. destruct (cont_Th (ph x) z s (Hp0 x) H e He) as [d [d0 Hd]]. exists (d/(2*j1+1)). split. apply Rdiv_lt_0_compat; lra. intros x' Hx. destruct (exj (ph x') (Hp0 x')) as [z' [s' H']]. rewrite (E x z s H),(E x' z' s' H'). apply Hd; auto.
   unfold ph. replace (-j1+2*j1*cl x'-(-j1+2*j1*cl x)) with (2*j1*(cl x'-cl x)) by ring. rewrite Rabs_mult,(Rabs_right (2*j1)) by lra. pose proof (cl_lip x x') as q. apply Rle_lt_trans with (2*j1*Rabs (x'-x)). apply Rmult_le_compat_l; lra.
   apply Rle_lt_trans with ((2*j1+1)*Rabs (x'-x)). pose proof (Rabs_pos (x'-x)). nra. replace d with ((2*j1+1)*(d/(2*j1+1))) at 1 by (field; lra). apply Rmult_lt_compat_l; lra. }
 assert (p0: ph 0 = -j1) by (unfold ph; rewrite cl0; ring). assert (p1: ph 1 = j1) by (unfold ph; rewrite cl1; ring).
 assert (h0: h 0 = Th (-j1) z1 s1) by (rewrite (E 0 z1 s1); rewrite p0; auto). assert (h1: h 1 = Th j1 z2 s2) by (rewrite (E 1 z2 s2); rewrite p1; auto).
 destruct (IVT_gen h 0 1 y) as [x [_ Hx]]. intro u. apply continuity_pt_filterlim. apply C. rewrite h0,h1. exact Hy. destruct (exj (ph x) (Hp0 x)) as [z [s H]]. exists (ph x),z,s. split; auto. split; auto. rewrite <- (E x z s H). exact Hx. Qed.
End C.
