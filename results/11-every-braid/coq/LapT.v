(* Un tour de manege a moment j = 2^-100 : la rotation d'ensemble n'est pas nulle. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Sym Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 Boucle10 Vers9 Don9 VP0 VP1 VP2 VP3 VP4 VP5 VP6 VP7 Atlas9 EtatJ CodeJ DepartJ LienJ AppliJ VolsJ AngleJ TourJ VolJ MaillonJ ChaineJ BoucleJ ContJ CentreJ DonL LapJ.
Import ListNotations. Open Scope R_scope.
Definition j0_ : R := /IZR (2^100).
Definition NPJ (i:nat) := NJ P_ (posP9 i) (posP9 (S i)) (volP i) kc_.
Definition TPJ (i:nat) := TJ P_ (volP i).
Definition hPJ (i:nat) : R->v4->v4->R->R := fun j z _ t => ang (sgP i) (YJ P_ (posP9 i) (volP i) j z t).
Definition sj (s:bool) : R := if s then j0_ else -j0_.
Lemma X1 : (zz ScL_ = zz PL_-24)%Z. Proof. cal. Qed.
Lemma X2 : (40<=zz PL_)%Z. Proof. vm_compute. discriminate. Qed.
Lemma XN1 : zz nL10_ = (3*Z.of_nat (S NL_))%Z. Proof. cal. Qed.
Lemma XN2 : zz mL90_ = (9^Z.of_nat (S NL_))%Z. Proof. cal. Qed.
Lemma XN3 : zz dL60_ = (6*Z.of_nat (S NL_))%Z. Proof. cal. Qed.
Notation unL := (un PL_). Notation inL := (inb PL_ ScL_). Notation daL := (dans PL_ ScL_).
Lemma unL0 : 0<unL. Proof. apply (un0 PL_ X2). Qed.
Lemma unLe : unL = IZR (2^220). Proof. unfold un. do 2 f_equal. Qed.
Lemma un124 : un P_ = IZR (2^124). Proof. unfold un. do 2 f_equal. Qed.
Lemma e2 a b : (0<=a)%Z -> (0<=b)%Z -> IZR (2^(a+b)) = IZR (2^a)*IZR (2^b). Proof. intros. rewrite <- mult_IZR,<- Z.pow_add_r by auto. reflexivity. Qed.
Lemma unL2 : unL = IZR (2^124)*IZR (2^96). Proof. rewrite unLe. exact (e2 124 96 ltac:(lia) ltac:(lia)). Qed.
Lemma p20 a : (0<=a)%Z -> 0<IZR (2^a). Proof. intro. apply IZR_lt. now apply Z.pow_pos_nonneg. Qed.
Lemma jL_ok s : inL (sj s) (jL s).
Proof. pose proof (p20 120 ltac:(lia)) as a. pose proof (p20 100 ltac:(lia)) as b. assert (E: unL = IZR (2^120)*IZR (2^100)) by (rewrite unLe; exact (e2 120 100 ltac:(lia) ltac:(lia))). destruct s; unfold sj,jL,exL,j0_; cbv zeta.
 - replace (/IZR (2^100)) with (IZR (zz (BigZ.shiftl 1 (PL_-100)))/unL). apply (ex_ok PL_ ScL_ X1 X2). replace (zz (BigZ.shiftl 1 (PL_-100))) with (2^120)%Z by (vm_compute; reflexivity). rewrite E. field. lra.
 - replace (-/IZR (2^100)) with (IZR (zz (-(BigZ.shiftl 1 (PL_-100)))%bigZ)/unL). apply (ex_ok PL_ ScL_ X1 X2). replace (zz (-(BigZ.shiftl 1 (PL_-100)))%bigZ) with (-2^120)%Z by (vm_compute; reflexivity). rewrite E. rewrite opp_IZR. field. lra. Qed.
Lemma monteL_ok A : carte PL_ (monte dL_ A) = carte P_ A.
Proof. assert (H: forall m, IZR (zz (BigZ.shiftl m dL_))/un PL_ = IZR (zz m)/un P_). { intro m. rewrite BigZ.spec_shiftl. change (zz dL_) with 96%Z. rewrite Z.shiftl_mul_pow2 by lia. rewrite mult_IZR,unL2,un124. pose proof (p20 124 ltac:(lia)). pose proof (p20 96 ltac:(lia)). field. lra. }
 apply functional_extensionality; intro z. apply functional_extensionality; intro i. unfold carte,s4. cbn [ce re ep monte]. rewrite !H. reflexivity. Qed.
(* points approches *)
Definition zL (s:bool) (i:nat) : v4 := fun k => IZR (zz (coL s i k))/unL.
Definition uL (s:bool) (i:nat) : R := IZR (zz (tpL s i))/unL.
Lemma epL : forall i, (i<=8)%nat -> (forall k, (0<=zz (ep (posL i) k))%Z) /\ (0<=zz (v_ls (volP i)))%Z.
Proof. intros i Hi. do 9 (destruct i as [|i]; [split; [intros [| | |]; vm_compute; discriminate|vm_compute; discriminate]|]). lia. Qed.
Theorem passeL_ok s i r y z t : (i<=8)%nat -> (forall k, Rabs (z k-zL s i k)*unL<=IZR (zz r)) -> Rabs (t-uL s i)*unL<=IZR (zz r) -> passeL s i r = Some y -> daL (YJ P_ (posP9 i) (volP i) (sj s) z t) y.
Proof. intros Hi Hz Ht E. destruct (epL i Hi) as [e1 e3]. unfold passeL in E. cbv zeta in E.
 refine (volcj_ok PL_ ScL_ czS iM_ NL_ nL10_ mL90_ dL60_ X1 X2 czS_ok XN1 XN2 XN3 (sj s) (jL s) (carte P_ (posP9 i) z) _ (s0R P_ (volP i)+t*sg6 (volP i)) _ (volP i) y (jL_ok s) _ _ E).
 - intro k. rewrite <- monteL_ok. apply (cartB_ok PL_ ScL_ NL_ nL10_ mL90_ dL60_ X1 X2 XN1 XN2 XN3). exact e1. intro l. eapply elarg_ok; [exact X1|exact X2|apply (ex_ok PL_ ScL_ X1 X2)|apply Hz].
 - apply (plus_ok PL_ ScL_ X1 X2).
   + replace (s0R P_ (volP i)) with (IZR (zz (BigZ.shiftl (v_s (volP i)) dL_))/unL). apply (ex_ok PL_ ScL_ X1 X2). unfold s0R. rewrite BigZ.spec_shiftl. change (zz dL_) with 96%Z. rewrite Z.shiftl_mul_pow2 by lia. rewrite mult_IZR,unL2,un124. pose proof (p20 124 ltac:(lia)). pose proof (p20 96 ltac:(lia)). field. lra.
   + assert (T: inL t (elarg ScL_ (exL (tpL s i)) r)) by (eapply elarg_ok; [exact X1|exact X2|apply (ex_ok PL_ ScL_ X1 X2)|exact Ht]). pose proof (lin_ok PL_ ScL_ X1 X2 1%bigZ (v_ls (volP i)) 1%bigZ t _ 1%bigZ ltac:(discriminate) e3 eq_refl T) as q.
     replace (t*sg6 (volP i)) with (IZR (zz 1%bigZ)/IZR (2^zz (v_ls (volP i)))*(IZR (zz 1%bigZ)*t)/IZR (zz 1%bigZ)). exact q. change (zz 1%bigZ) with 1%Z. unfold sg6. pose proof (p20 _ e3). field. lra. Qed.
