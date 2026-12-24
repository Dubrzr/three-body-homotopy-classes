(* D'une liste d'instants sur une periode a la suite complete des alignements, indexee par Z. *)
From Coq Require Import Reals ZArith Lra Lia List Sorted. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc.
Import ListNotations. Open Scope R_scope.
Lemma SS_nth L : StronglySorted av L -> forall i j, (i<j<length L)%nat -> fst (nth i L (0,0%nat))<fst (nth j L (0,0%nat)).
Proof. induction 1 as [|u L H IH F]; intros i j Hij; simpl in Hij. lia. destruct j as [|j]; [lia|]. destruct i as [|i]; simpl. - rewrite Forall_forall in F. apply F. apply nth_In. lia. - apply IH. lia. Qed.
Section E.
Variable A:R->nat->Prop. Variable Per:R. Variable L:list (R*nat).
Hypotheses (P0:0<Per)(L0:L<>[])(OL:StronglySorted av L)(HL:forall u, In u L -> 0<=fst u<Per /\ A (fst u) (snd u)).
Hypotheses (HA:forall t k, A (t+Per) k <-> A t k)(HZ:forall t k, 0<=t<Per -> A t k -> In (t,k) L).
Definition m := Z.of_nat (length L).
Lemma m0 : (0<m)%Z. Proof. unfold m. destruct L; [congruence|simpl; lia]. Qed.
Definition ix (n:Z) := Z.to_nat (n mod m).
Lemma ix_lt n : (ix n<length L)%nat. Proof. unfold ix. pose proof (Z.mod_pos_bound n m m0). unfold m in *. lia. Qed.
Definition tau (n:Z) := IZR (n/m)*Per+fst (nth (ix n) L (0,0%nat)).
Definition sig (l:list nat) (n:Z) := nth (Z.to_nat (n mod Z.of_nat (length l))) l 0%nat.
Lemma sig_ix n : sig (map snd L) n = snd (nth (ix n) L (0,0%nat)). Proof. unfold sig,ix,m. rewrite map_length. change 0%nat with (snd (0,0%nat)) at 1. apply map_nth. Qed.
Lemma nth_L n : 0<=fst (nth (ix n) L (0,0%nat))<Per /\ A (fst (nth (ix n) L (0,0%nat))) (snd (nth (ix n) L (0,0%nat))). Proof. apply HL. apply nth_In. apply ix_lt. Qed.
Lemma tau_inc n : tau n<tau (n+1).
Proof. pose proof m0 as M. pose proof (nth_L n) as [h1 _]. pose proof (nth_L (n+1)) as [h2 _]. pose proof (Z.mod_pos_bound n m M) as B. pose proof (Z.div_mod n m ltac:(lia)) as D. destruct (Z.eq_dec (n mod m) (m-1)) as [E|E].
 - assert (Q: ((n+1)/m = n/m+1)%Z) by (symmetry; apply (Z.div_unique_pos (n+1) m (n/m+1) 0); lia). unfold tau. rewrite Q,plus_IZR. lra.
 - assert (Q: ((n+1)/m = n/m)%Z) by (symmetry; apply (Z.div_unique_pos (n+1) m (n/m) (n mod m+1)); lia). assert (Q2: ((n+1) mod m = n mod m+1)%Z) by (symmetry; apply (Z.mod_unique_pos (n+1) m (n/m) (n mod m+1)); lia).
   unfold tau. rewrite Q. assert (fst (nth (ix n) L (0,0%nat))<fst (nth (ix (n+1)) L (0,0%nat))); [|lra]. apply SS_nth; auto. split; [|apply ix_lt]. unfold ix. rewrite Q2. lia. Qed.
Lemma A_nat n t k : A (t+INR n*Per) k <-> A t k.
Proof. induction n as [|n IH]. simpl. rewrite Rmult_0_l,Rplus_0_r. tauto. rewrite S_INR. replace (t+(INR n+1)*Per) with (t+INR n*Per+Per) by ring. now rewrite HA. Qed.
Lemma A_Z z t k : A (t+IZR z*Per) k <-> A t k.
Proof. destruct (Z_le_dec 0 z). - rewrite <- (Z2Nat.id z) by auto. rewrite <- INR_IZR_INZ. apply A_nat. - rewrite <- (A_nat (Z.to_nat (-z)) (t+IZR z*Per)). rewrite INR_IZR_INZ,Z2Nat.id by lia. rewrite opp_IZR. replace (t+IZR z*Per+-IZR z*Per) with t by ring. tauto. Qed.
Lemma tau_per n : tau (n+m) = tau n+Per.
Proof. pose proof m0 as M. unfold tau,ix. replace (n+m)%Z with (n+1*m)%Z by ring. rewrite Z.div_add,Z_mod_plus_full,plus_IZR by lia. ring. Qed.
Theorem enum : exists tau:Z->R, (forall n, tau n<tau (n+1)%Z) /\ (forall n, tau (n+Z.of_nat (length L))%Z = tau n+Per) /\ (forall n, A (tau n) (sig (map snd L) n)) /\ (forall t k, A t k -> exists n, tau n = t /\ sig (map snd L) n = k).
Proof. exists tau. split. exact tau_inc. split. exact tau_per. split.
 - intro n. rewrite sig_ix. unfold tau. rewrite Rplus_comm. apply A_Z. apply nth_L.
 - intros t k H. set (z := Int_part (t/Per)). destruct (base_Int_part (t/Per)) as [b1 b2]. fold z in b1,b2. set (r := t-IZR z*Per). assert (Et: t = (t/Per)*Per) by (field; lra).
   assert (Hr: 0<=r<Per). { unfold r. assert (IZR z*Per<=t/Per*Per) by (apply Rmult_le_compat_r; lra). assert (t/Per*Per<(IZR z+1)*Per) by (apply Rmult_lt_compat_r; lra). lra. }
   assert (Hk: A r k). { apply (A_Z z). unfold r. replace (t-IZR z*Per+IZR z*Per) with t by ring. exact H. } apply HZ in Hk; auto. apply (In_nth _ _ (0,0%nat)) in Hk. destruct Hk as [i [Hi E]]. pose proof m0 as M.
   exists (z*m+Z.of_nat i)%Z. assert (Q1: ((z*m+Z.of_nat i)/m = z)%Z) by (symmetry; apply (Z.div_unique_pos _ m z (Z.of_nat i)); unfold m in *; lia). assert (Q2: ((z*m+Z.of_nat i) mod m = Z.of_nat i)%Z) by (symmetry; apply (Z.mod_unique_pos _ m z (Z.of_nat i)); unfold m in *; lia).
   rewrite sig_ix. unfold tau,ix. rewrite Q1,Q2,Nat2Z.id,E. simpl. split; auto. unfold r. ring. Qed.
End E.
(* une liste d'alignements qui commence en 0 et finit en T *)
Lemma bouts L T : 0<T -> StronglySorted av L -> (forall u, In u L -> 0<=fst u<=T) -> In 0 (map fst L) -> In T (map fst L) ->
  exists k0 M kT, L = (0,k0)::M++[(T,kT)] /\ StronglySorted av M /\ forall u, In u M -> 0<fst u<T.
Proof. intros T0 O B I0 IT. destruct L as [|[t0 k0] L1]; [contradiction|]. inversion O as [|? ? O1 F1]; subst. rewrite Forall_forall in F1.
 assert (E0: t0 = 0). { destruct I0 as [e|I0]; auto. apply in_map_iff in I0. destruct I0 as [w [Ew Hw]]. pose proof (F1 w Hw) as K. unfold av in K; simpl in K. pose proof (B (t0,k0) (or_introl eq_refl)) as K2. simpl in K2. lra. } subst t0.
 destruct IT as [e|IT]; [simpl in e; lra|]. assert (N: L1<>[]) by (intro e; subst; contradiction). destruct (exists_last N) as [M [[tT kT] E1]]. subst L1.
 assert (SM: StronglySorted av M /\ forall u, In u M -> av u (tT,kT)). { clear -O1. induction M as [|u M IH]; simpl in O1. split. constructor. contradiction. inversion O1 as [|? ? O2 F2]; subst. destruct (IH O2) as [s1 s2]. rewrite Forall_app in F2. destruct F2 as [f1 f2]. split. constructor; auto. intros v [<-|Hv]; auto. now inversion f2. }
 destruct SM as [SM HM]. assert (ET: tT = T). { apply in_map_iff in IT. destruct IT as [w [Ew Hw]]. pose proof (B (tT,kT) ltac:(right; apply in_or_app; right; left; reflexivity)) as K. simpl in K. apply in_app_or in Hw. destruct Hw as [Hw|[<-|[]]]; auto. pose proof (HM w Hw) as K2. unfold av in K2; simpl in K2. lra. } subst tT.
 exists k0,M,kT. split; auto. split; auto. intros u Hu. pose proof (HM u Hu) as K1. pose proof (F1 u ltac:(apply in_or_app; left; auto)) as K2. unfold av in *; simpl in *. lra. Qed.
(* la liste complete sur une periode 2T *)
Definition sym T (u:R*nat) := (2*T-fst u,snd u).
Definition double T (L:list (R*nat)) := L++rev (map (sym T) (removelast (tl L))).
Lemma double_ok k0 M kT T : double T ((0,k0)::M++[(T,kT)]) = (0,k0)::M++(T,kT)::rev (map (sym T) M).
Proof. unfold double. simpl tl. rewrite removelast_last. simpl. rewrite <- app_assoc. reflexivity. Qed.
Lemma SS_rev T M : StronglySorted av M -> StronglySorted av (rev (map (sym T) M)).
Proof. induction 1 as [|u M H IH F]; simpl. constructor. apply SS_app; auto. repeat constructor. intros a b Ha [<-|[]]. rewrite <- in_rev in Ha. apply in_map_iff in Ha. destruct Ha as [w [<- Hw]]. rewrite Forall_forall in F. pose proof (F w Hw) as K. unfold av,sym in *; simpl. lra. Qed.
Lemma double_SS k0 M kT T : 0<T -> StronglySorted av M -> (forall u, In u M -> 0<fst u<T) -> StronglySorted av (double T ((0,k0)::M++[(T,kT)])).
Proof. intros T0 O B. rewrite double_ok.
 assert (Bs: forall v, In v (rev (map (sym T) M)) -> T<fst v<2*T). { intros v Hv. rewrite <- in_rev in Hv. apply in_map_iff in Hv. destruct Hv as [w [<- Hw]]. pose proof (B w Hw). unfold sym; simpl. lra. }
 assert (O2: StronglySorted av ((T,kT)::rev (map (sym T) M))). { constructor. now apply SS_rev. apply Forall_forall. intros v Hv. pose proof (Bs v Hv). unfold av; simpl. lra. }
 constructor. - apply SS_app; auto. intros u v Hu [<-|Hv]. unfold av; simpl. apply B; auto. pose proof (B u Hu). pose proof (Bs v Hv). unfold av. lra.
 - apply Forall_forall. intros v Hv. apply in_app_or in Hv. unfold av; simpl. destruct Hv as [Hv|[<-|Hv]]. apply B; auto. simpl; lra. pose proof (Bs v Hv). lra. Qed.
Lemma double_types T L : map snd (double T L) = map snd L++rev (removelast (tl (map snd L))).
Proof. unfold double. rewrite map_app. f_equal. rewrite map_rev,map_map. simpl. f_equal. change (map (fun x => snd x) (removelast (tl L))) with (map snd (removelast (tl L))).
 assert (R: forall l:list (R*nat), map snd (removelast l) = removelast (map snd l)). { induction l as [|a [|b l] IH]; auto. change (removelast (a::b::l)) with (a::removelast (b::l)). change (map snd (a::removelast (b::l))) with (snd a::map snd (removelast (b::l))). rewrite IH. reflexivity. } rewrite R. now destruct L. Qed.
