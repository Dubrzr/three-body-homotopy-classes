(* Conclusion : a moment j = 2^-100, un tour de manege fait tourner l'ensemble d'un angle non nul. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Arc Valeur Bouts BoutsOk Sym Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 Boucle10 Don9 Atlas9 EtatJ AppliJ VolJ MaillonJ ChaineJ BoucleJ ContJ CentreJ LapJ LapT LapU LapA LapB.
Import ListNotations. Open Scope R_scope.
Lemma j0p : 0<j0_. Proof. unfold j0_. apply Rinv_0_lt_compat,p20. lia. Qed.
Lemma nonnul_ex o : nonnul o = true -> exists W, o = Some W /\ (posb (snd W) || posb (opp (snd W)))%bool = true. Proof. destruct o as [W|]; [|discriminate]. intro H. now exists W. Qed.
Strategy opaque [prodL]. Strategy 1000 [finL].
Lemma fin_ex : exists W, prodL ordL (exL (BigZ.shiftl 1 PL_),exL 0) = Some W /\ (posb (snd W) || posb (opp (snd W)))%bool = true. Proof. exact (nonnul_ex finL tourne_vrai). Qed.
Section L.
Variable mP : nat->Z.
Definition Lk (i:nat) : lienj := Lj (kP9 i) (cP9 i) (cP9 (S i)) (NPJ i) (TPJ i) (hPJ i) (mP i).
Definition LT : list lienj := map Lk (seq 0 8)++List.rev (map rvj (map Lk (seq 0 8))).
Notation c0 := (cP9 0).
Hypothesis HL : chemj tm9 j0_ c0 LT c0.
Lemma nLT : length LT = 16%nat. Proof. reflexivity. Qed.
Lemma LT0 : LT<>[]. Proof. intro H. apply (f_equal (@length lienj)) in H. discriminate H. Qed.
Lemma nth_LT r d : (r<16)%nat -> nth r LT d = if (r<?8)%nat then Lk r else rvj (Lk (15-r)).
Proof. intro H. do 16 (destruct r as [|r]; [reflexivity|]). lia. Qed.
Notation at_ := (BoucleJ.at_ LT c0). Notation rg := (BoucleJ.rg LT).
Lemma rg16 l : (rg l<16)%nat. Proof. exact (rg_lt tm9 j0_ LT c0 HL LT0 l). Qed.
Lemma at_form l : at_ l = if (rg l<?8)%nat then Lk (rg l) else rvj (Lk (15-rg l)). Proof. unfold BoucleJ.at_. apply nth_LT,rg16. Qed.
Lemma rg_i i : (i<16)%nat -> rg (Z.of_nat i) = i. Proof. intro H. apply rg_nat. exact H. Qed.
Definition za (l:Z) : v4 := if (rg l<?8)%nat then zL true (rg l) else sw (zL false (16-rg l)).
Definition ua (l:Z) : R := if (rg l<?8)%nat then uL true (rg l) else uL false (15-rg l).
Lemma za_S l : za (l+1)%Z = if (rg l<?8)%nat then zL true (S (rg l)) else sw (zL false (15-rg l)).
Proof. unfold za. pose proof (rg16 l) as B. destruct (rg_S tm9 j0_ LT c0 HL LT0 l) as [[a b]|[a b]]; rewrite b; change (BoucleJ.n LT) with 16%nat in a.
 - destruct (Nat.ltb_spec (rg l) 8) as [q|q]; destruct (Nat.ltb_spec (S (rg l)) 8) as [q'|q']; try lia. reflexivity. assert (E7: rg l = 7%nat) by lia. rewrite E7. exact (zL_sw 8 (or_intror eq_refl)). replace (16-S (rg l))%nat with (15-rg l)%nat by lia. reflexivity.
 - destruct (Nat.ltb_spec (rg l) 8); [lia|]. replace (15-rg l)%nat with 0%nat by lia. exact (eq_sym (zL_sw 0 (or_introl eq_refl))). Qed.
Lemma verif_i s i : (i<8)%nat -> verif1 s i = true.
Proof. intro H. pose proof verif_tous as V. rewrite forallb_forall in V. apply (V (s,i)). destruct s; do 8 (destruct i as [|i]; [cbn; tauto|]); lia. Qed.
Lemma rac s i k : (i<8)%nat -> Rabs (NPJ i (sj s) (zL s i) (zL s (S i)) (uL s i) k-own (zL s i) (zL s (S i)) (uL s i) k)<=etaR. Proof. intro H. now apply raccord,verif_i. Qed.
Lemma approche p k : Rabs (jN (at_ p) j0_ (za p) (za (p+1)%Z) (ua p) k-own (za p) (za (p+1)%Z) (ua p) k)<=etaR.
Proof. rewrite at_form,za_S. unfold za,ua. pose proof (rg16 p) as B. destruct (Nat.ltb_spec (rg p) 8) as [q|q].
 - cbn [Lk jN]. exact (rac true (rg p) k q).
 - set (i := (15-rg p)%nat). assert (Hi: (i<8)%nat) by (unfold i; lia). replace (16-rg p)%nat with (S i) by (unfold i; lia). cbn [rvj Lk jN]. unfold rNJ,rN. rewrite !sw_sw. rewrite <- (own_sw (sw (zL false (S i))) (sw (zL false i)) (uL false i) k),!sw_sw. exact (rac false i (io k) Hi). Qed.
Lemma a00 : Rabs j0_<=j0_. Proof. pose proof j0p. rewrite Rabs_right; lra. Qed.
Theorem lap_tourne : exists z s, solch Z nx (fun l => jN (at_ l) j0_) z s /\ Theta LT c0 j0_ z s<>0.
Proof. destruct (exj tm9 j0_ LT c0 HL LT0 j0_ a00) as [z [s HS]]. exists z,s. split. exact HS.
 assert (HA: solch Z nx (fun p _ _ _ k => own (za p) (za (p+1)%Z) (ua p) k) za ua).
 { constructor. - intro p. unfold za. pose proof (rg16 p). destruct (Nat.ltb_spec (rg p) 8). apply petits. lia. apply sw_bx,petits. lia. - intro p. unfold ua. pose proof (rg16 p). destruct (Nat.ltb_spec (rg p) 8); apply petits; lia. - intros. reflexivity. }
 pose proof (ecart (fun p _ _ _ k => own (za p) (za (p+1)%Z) (ua p) k) (fun l => jN (at_ l) j0_) za ua z s etaR (fun p => HCj tm9 j0_ LT c0 HL LT0 j0_ a00 p) HA HS (Rlt_le _ _ etaR0) (fun p i => approche p i)) as EC.
 assert (ECz: forall p k, Rabs (z p k-za p k)<=64*etaR). { intros p k. destruct k; [exact (EC (p,F1))|exact (EC (p,F2))|exact (EC (p,F3))|exact (EC (p,F4))]. } assert (ECs: forall p, Rabs (s p-ua p)<=64*etaR) by (intro p; exact (EC (p,F5))).
 set (Zt := fun (b:bool) (i:nat) => if b then z (Z.of_nat i) else sw (z (Z.of_nat (15-i)+1)%Z)). set (Tt := fun (b:bool) (i:nat) => if b then s (Z.of_nat i) else s (Z.of_nat (15-i))).
 assert (PR: forall b i, (i<8)%nat -> (forall k, Rabs (Zt b i k-zL b i k)<=64*etaR) /\ Rabs (Tt b i-uL b i)<=64*etaR).
 { intros b i Hi. destruct b; unfold Zt,Tt. - pose proof (fun k => ECz (Z.of_nat i) k) as a. pose proof (ECs (Z.of_nat i)) as c. unfold za in a. unfold ua in c. rewrite rg_i in a,c by lia. replace (i<?8)%nat with true in a,c by (symmetry; now apply Nat.ltb_lt). auto.
   - pose proof (fun k => ECz (Z.of_nat (15-i)+1)%Z k) as a. pose proof (ECs (Z.of_nat (15-i))) as c. rewrite za_S in a. unfold ua in c. rewrite rg_i in a,c by lia. replace (15-i<?8)%nat with false in a,c by (symmetry; apply Nat.ltb_ge; lia). replace (15-(15-i))%nat with i in a,c by lia. split; [|exact c]. intro k.
     replace (zL false i k) with (sw (sw (zL false i)) k) by now rewrite sw_sw. unfold sw at 1 2. destruct k; [exact (a K3)|exact (a K4)|exact (a K1)|exact (a K2)]. }
 destruct fin_ex as [W [EF TV]].
 assert (I0: inc (1,0) (exL (BigZ.shiftl 1 PL_),exL 0)). { split; cbn [fst snd]; unfold exL. - pose proof (ex_ok PL_ ScL_ X1 X2 (BigZ.shiftl 1 PL_)) as q. replace (IZR (zz (BigZ.shiftl 1 PL_))/unL) with 1 in q. exact q. replace (zz (BigZ.shiftl 1 PL_)) with (2^220)%Z by (vm_compute; reflexivity). rewrite unLe. field. apply not_0_IZR. discriminate.
   - pose proof (ex_ok PL_ ScL_ X1 X2 0%bigZ) as q. change (zz 0%bigZ) with 0%Z in q. unfold Rdiv in q. rewrite Rmult_0_l in q. exact q. }
 assert (HO: forall b i, In (b,i) ordL -> (i<8)%nat). { intros b i H. unfold ordL in H. cbn [In] in H. repeat (destruct H as [H|H]; [injection H as <- <-; lia|]). destruct H. }
 destruct (prod_ok Zt Tt ordL (fun b i H => conj (HO b i H) (PR b i (HO b i H))) (1,0) _ W I0 EF) as [[_ IM] FA].
 set (vs := map (fun si => vecL (fst si) (snd si) (Zt (fst si) (snd si)) (Tt (fst si) (snd si))) ordL) in *. set (as_ := map (fun si => angL (fst si) (snd si) (Zt (fst si) (snd si)) (Tt (fst si) (snd si))) ordL) in *.
 assert (NZ: snd (cp vs (1,0))<>0). { apply orb_true_iff in TV. destruct TV as [q|q]. pose proof (posb_ok PL_ ScL_ X2 _ _ IM q). lra. pose proof (posb_ok PL_ ScL_ X2 _ _ (opp_ok PL_ ScL_ _ _ IM) q). lra. }
 intro TH. apply NZ. destruct (cp_angle vs as_ 0 1 FA) as [r' E]. rewrite cos_0,sin_0,Rmult_1_r,Rmult_0_r in E. rewrite E. cbn [snd].
 assert (SA: fold_left Rplus as_ 0 = 0). { transitivity (Theta LT c0 j0_ z s); [|exact TH]. unfold Theta,Am. change (BoucleJ.n LT) with 16%nat.
   assert (AZ: forall r, (r<16)%nat -> Az LT c0 j0_ z s (Z.of_nat r) = if (r<?8)%nat then angL true r (Zt true r) (Tt true r) else angL false (15-r)%nat (Zt false (15-r)%nat) (Tt false (15-r)%nat)).
   { intros r Hr. unfold Az. rewrite at_form,rg_i by exact Hr. destruct (Nat.ltb_spec r 8) as [q|q]; cbn [rvj Lk jth]. reflexivity. unfold rth,angL,Zt,Tt,signeR. replace (15-(15-r))%nat with r by lia. reflexivity. }
   unfold sommeR,as_,ordL. cbn [seq fold_right map fold_left fst snd]. rewrite !AZ by lia. cbn [Nat.ltb Nat.leb Nat.sub]. ring. }
 rewrite SA,sin_0. ring. Qed.
End L.
Print Assumptions lap_tourne.
