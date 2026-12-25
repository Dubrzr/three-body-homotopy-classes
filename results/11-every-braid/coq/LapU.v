(* Le tour approche est a 2^-124 du vrai ; les seize directions d'arrivee sont dans de petites boules. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Sym Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 Boucle10 Vers9 Don9 VP0 VP1 VP2 VP3 VP4 VP5 VP6 VP7 Atlas9 EtatJ CodeJ DepartJ LienJ AppliJ VolsJ AngleJ TourJ VolJ MaillonJ ChaineJ BoucleJ ContJ CentreJ DonL LapJ LapT.
Import ListNotations. Open Scope R_scope.
Notation unL := (un PL_). Notation inL := (inb PL_ ScL_). Notation daL := (dans PL_ ScL_).
Definition etaR : R := /IZR (2^130).
Lemma etaR0 : 0<etaR. Proof. unfold etaR. apply Rinv_0_lt_compat,p20. lia. Qed.
Lemma kcp : (0<=zz kc_)%Z. Proof. vm_compute. discriminate. Qed.
Lemma cart_ex s i k : (i<=8)%nat -> inL (carte P_ (posP9 i) (zL s i) k) (cartB PL_ ScL_ (posL i) (fun k => exL (coL s i k)) k).
Proof. intro Hi. rewrite <- monteL_ok. apply (cartB_ok PL_ ScL_ NL_ nL10_ mL90_ dL60_ X1 X2 XN1 XN2 XN3). exact (proj1 (epL i Hi)). intro l. apply (ex_ok PL_ ScL_ X1 X2). Qed.
Lemma NPJ_diff i j z z' t k : NPJ i j z z' t k-own z z' t k = -s5 (fun l => IZR (zz (v_C (volP i) k l))/IZR (2^zz kc_)*ResJ P_ (posP9 i) (posP9 (S i)) (volP i) j z z' t l).
Proof. unfold NPJ,NJ. ring. Qed.
Theorem raccord s i : (i<8)%nat -> verif1 s i = true -> forall k, Rabs (NPJ i (sj s) (zL s i) (zL s (S i)) (uL s i) k-own (zL s i) (zL s (S i)) (uL s i) k)<=etaR.
Proof. intros Hi H k. unfold verif1 in H. apply andb_true_iff in H. destruct H as [_ H]. destruct (passeL s i 0) as [y|] eqn:E; [|discriminate]. cbv zeta in H. pose proof (et5_ok _ H k) as q. cbv beta in q. apply leb_le in q.
 assert (Z0: forall x, Rabs (x-x)*unL<=IZR (zz 0%bigZ)) by (intro x; unfold Rminus; rewrite Rplus_opp_r,Rabs_R0,Rmult_0_l; change (zz 0%bigZ) with 0%Z; lra).
 pose proof (passeL_ok s i 0%bigZ y (zL s i) (uL s i) ltac:(lia) (fun k => Z0 _) (Z0 _) E) as D.
 rewrite NPJ_diff,Rabs_Ropp. set (T := ResJ P_ (posP9 i) (posP9 (S i)) (volP i) (sj s) (zL s i) (zL s (S i)) (uL s i)).
 assert (HT: forall l, inL (T l) (res0 s i y l)). { intro l. pose proof (arrB_ok PL_ ScL_ X1 X2 (v_k (volP i)) _ y l D) as a. pose proof (fun k => cart_ex s (S i) k ltac:(lia)) as C. unfold T,ResJ,res0. cbv zeta.
   destruct l; cbn [cib]; [| | | |rewrite Rminus_0_r; exact a]; (apply (moins_ok PL_ ScL_ X1 X2); [exact a|apply C]). }
 pose proof (dev6_ok PL_ ScL_ X2 kc_ kcp (v_C (volP i) k) 0 0 0%bigZ T (res0 s i y) HT (Z.le_refl 0) eq_refl) as Dv.
 set (S0 := s5 (fun l => IZR (zz (v_C (volP i) k l))/IZR (2^zz kc_)*T l)) in *. change (IZR (2^0)) with 1 in Dv. rewrite Rinv_1,Rmult_1_r,Rminus_0_l,Rabs_Ropp in Dv. apply IZR_le in q.
 change (zz PL_) with 220%Z in Dv. change (zz kc_) with 10%Z in Dv. change (220+10+0)%Z with (130+100)%Z in Dv. rewrite e2 in Dv by lia. replace (zz (BigZ.shiftl 1 (PL_+kc_-eta1))) with (2^100)%Z in q by (vm_compute; reflexivity).
 pose proof (p20 130 ltac:(lia)) as a. pose proof (p20 100 ltac:(lia)) as b. unfold etaR. apply Rmult_le_reg_r with (IZR (2^130)*IZR (2^100)). now apply Rmult_lt_0_compat. replace (/IZR (2^130)*(IZR (2^130)*IZR (2^100))) with (IZR (2^100)) by (field; lra). lra. Qed.
(* les points approches sont dans les cartes *)
Lemma petit_ok m : petit m = true -> Rabs (IZR (zz m)/unL)<=1.
Proof. intro H. unfold petit in H. apply leb_le in H. rewrite BigZ.spec_abs in H. replace (zz (BigZ.shiftl 1 PL_)) with (2^220)%Z in H by (vm_compute; reflexivity). apply IZR_le in H. rewrite abs_IZR in H. pose proof unL0 as U. unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/unL)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat,U). apply Rmult_le_reg_r with unL; auto. rewrite Rmult_assoc,Rinv_l,Rmult_1_r,Rmult_1_l by lra. now rewrite unLe. Qed.
Lemma petits_b : forallb (fun i => (et4 (fun k => petit (coL true i k)) && et4 (fun k => petit (coL false i k))) && (petit (tpL true i) && petit (tpL false i))) (seq 0 9) = true. Proof. vm_compute. reflexivity. Qed.
Lemma petits s i : (i<=8)%nat -> bx (zL s i) /\ Rabs (uL s i)<=1.
Proof. intro Hi. pose proof petits_b as H. rewrite forallb_forall in H. specialize (H i ltac:(apply in_seq; lia)). rewrite !andb_true_iff in H. destruct H as [[a b] [c d]]. split. intro k. unfold zL. apply petit_ok. destruct s. exact (et4_ok _ a k). exact (et4_ok _ b k). unfold uL. apply petit_ok. now destruct s. Qed.
Lemma zL_sw i : i = 0%nat \/ i = 8%nat -> sw (zL false i) = zL true i.
Proof. intros [->| ->]; apply functional_extensionality; intros [| | |]; reflexivity. Qed.
(* direction d'arrivee : le cote A2 est x0 fois la direction de l'angle *)
Lemma dir_ang sg (y:etat) : y A2 CX<>0 -> exists x0, y A2 CX = x0*cos (ang sg y) /\ y A2 CY = x0*sin (ang sg y).
Proof. intro N. unfold ang. set (a := atan (y A2 CY/y A2 CX)). assert (ca: 0<cos a) by (pose proof (atan_bound (y A2 CY/y A2 CX)); apply cos_gt_0; unfold a; lra).
 assert (sa: sin a = y A2 CY/y A2 CX*cos a). { assert (T: tan a = y A2 CY/y A2 CX) by apply tan_atan. rewrite <- T. unfold tan. field. lra. }
 destruct sg. - rewrite Rplus_0_r. exists (y A2 CX/cos a). rewrite sa. split; field; lra. - rewrite neg_cos,neg_sin. exists (-(y A2 CX/cos a)). rewrite sa. split; field; lra. Qed.
Definition signeR (s:bool) (x:R) : R := if s then x else -x.
Definition vecL (s:bool) (i:nat) (z:v4) (t:R) : R*R := let y := YJ P_ (posP9 i) (volP i) (sj s) z t in (y A2 CX,signeR s (y A2 CY)).
Definition angL (s:bool) (i:nat) (z:v4) (t:R) : R := signeR s (hPJ i (sj s) z z t).
Definition inc (u:R*R) (U:bo*bo) := inL (fst u) (fst U) /\ inL (snd u) (snd U).
Theorem point_ok s i z t U : (i<8)%nat -> (forall k, Rabs (z k-zL s i k)<=64*etaR) -> Rabs (t-uL s i)<=64*etaR -> pointL s i = Some U -> inc (vecL s i z t) U /\ exists x0, fst (vecL s i z t) = x0*cos (angL s i z t) /\ snd (vecL s i z t) = x0*sin (angL s i z t).
Proof. intros Hi Hz Ht H. unfold pointL in H. destruct (passeL s i rhoL) as [y|] eqn:E; [|discriminate]. cbv zeta in H. destruct (posb (y A2 CX) || posb (opp (y A2 CX))) eqn:PX; [|discriminate]. injection H as <-.
 assert (R0: 64*etaR*unL = IZR (zz rhoL)). { replace (zz rhoL) with (2^6*2^90)%Z by (vm_compute; reflexivity). rewrite mult_IZR. unfold etaR. replace unL with (IZR (2^130)*IZR (2^90)) by (rewrite unLe; symmetry; exact (e2 130 90 ltac:(lia) ltac:(lia))). change (2^6)%Z with 64%Z. pose proof (p20 130 ltac:(lia)). field. lra. }
 pose proof unL0 as U. pose proof (passeL_ok s i rhoL y z t ltac:(lia) ltac:(intro k; rewrite <- R0; apply Rmult_le_compat_r; [lra|apply Hz]) ltac:(rewrite <- R0; apply Rmult_le_compat_r; [lra|exact Ht]) E) as D.
 set (st := YJ P_ (posP9 i) (volP i) (sj s) z t) in *. pose proof (D A2 CX) as dx. pose proof (D A2 CY) as dy.
 assert (N: st A2 CX<>0). { apply orb_true_iff in PX. destruct PX as [q|q]. pose proof (posb_ok PL_ ScL_ X2 _ _ dx q). lra. pose proof (posb_ok PL_ ScL_ X2 _ _ (opp_ok PL_ ScL_ _ _ dx) q). lra. }
 split. - split; cbn [vecL fst snd]; fold st. exact dx. destruct s; cbn [signeR]. exact dy. now apply (opp_ok PL_ ScL_).
 - destruct (dir_ang (sgP i) st N) as [x0 [a b]]. exists x0. unfold vecL,angL,hPJ. fold st. cbn [fst snd]. destruct s; cbn [signeR]. now split. rewrite cos_neg,sin_neg. split. exact a. rewrite b. ring. Qed.
Lemma cmB_ok u v U V : inc u U -> inc v V -> inc (cmu u v) (cmB U V).
Proof. intros [a b] [c d]. split; cbn [cmu cmB fst snd]. - apply (moins_ok PL_ ScL_ X1 X2); apply (mul_ok PL_ ScL_ X1 X2); auto. - apply (plus_ok PL_ ScL_ X1 X2); apply (mul_ok PL_ ScL_ X1 X2); auto. Qed.
Theorem prod_ok (Z:bool->nat->v4) (T:bool->nat->R) l : (forall s i, In (s,i) l -> (i<8)%nat /\ (forall k, Rabs (Z s i k-zL s i k)<=64*etaR) /\ Rabs (T s i-uL s i)<=64*etaR) -> forall u U W, inc u U -> prodL l U = Some W ->
 inc (cp (map (fun si => vecL (fst si) (snd si) (Z (fst si) (snd si)) (T (fst si) (snd si))) l) u) W /\ Forall2 (fun xy a => exists x0, fst xy = x0*cos a /\ snd xy = x0*sin a) (map (fun si => vecL (fst si) (snd si) (Z (fst si) (snd si)) (T (fst si) (snd si))) l) (map (fun si => angL (fst si) (snd si) (Z (fst si) (snd si)) (T (fst si) (snd si))) l).
Proof. induction l as [|[s i] l IH]; intros H u U W Hu E; cbn [prodL map cp fold_left] in *. injection E as <-. split; [exact Hu|constructor]. destruct (pointL s i) as [v|] eqn:P; [|discriminate]. destruct (H s i ltac:(now left)) as [h1 [h2 h3]]. destruct (point_ok s i (Z s i) (T s i) v h1 h2 h3 P) as [a b].
 destruct (IH ltac:(intros; apply H; now right) (cmu u (vecL s i (Z s i) (T s i))) (cmB U v) W (cmB_ok _ _ _ _ Hu a) E) as [c d]. split. exact c. constructor. exact b. exact d. Qed.
