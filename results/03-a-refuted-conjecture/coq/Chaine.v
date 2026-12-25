(* Enchainement des tranches de calcul, puis existence de l'arc symetrique. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool PeanoNat. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Certif.
Import ListNotations. Open Scope R_scope.
Definition lz := list (BigZ.t*BigZ.t).
Fixpoint memes (l l':list nat) : bool := match l,l' with [],[] => true | a::l,b::l' => Nat.eqb a b && memes l l' | _,_ => false end.
Lemma memes_ok l : forall l', memes l l' = true -> l = l'.
Proof. induction l as [|a l IH]; intros [|b l'] H; simpl in H; try discriminate; auto. rewrite andb_true_iff in H. destruct H as [H1 H2]. apply Nat.eqb_eq in H1. subst. f_equal. auto. Qed.
Lemma egal_ok P Sc x L y : (zz Sc = zz P-24)%Z -> (40<=zz P)%Z -> egal x L = true -> dans P Sc y x -> dans P Sc y (lit Sc L).
Proof. intros HS HP E H p c. assert (K: (let (m,e) := nth (ix p c) L (0,0) in BigZ.eqb (bm (x p c)) m && BigZ.eqb (be (x p c)) e)%bigZ = true). { unfold egal in E. cbv zeta in E. rewrite !andb_true_iff in E. destruct p,c; tauto. }
 unfold lit. rewrite tab_ok. destruct (nth (ix p c) L (0%bigZ,0%bigZ)) as [m e]. rewrite andb_true_iff in K. destruct K as [K1 K2]. rewrite BigZ.spec_eqb in K1,K2. apply Z.eqb_eq in K1,K2. apply mk_ok; auto. rewrite <- K1,<- K2. apply H. Qed.
Section Cert.
Variables P Sc P0 Sc0 : BigZ.t. Variables N N0 : nat. Variables n1 m9 d6 n10 m90 d60 : BigZ.t.
Variables X0 V0 S0 lx m3b rn rb kc : BigZ.t. Variable c:tr->tr->BigZ.t. Variable la:tr->BigZ.t. Variable cz:pa->pa->BigZ.t. Variable mu:R.
Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z)(HS0:(zz Sc0 = zz P0-24)%Z)(HP0:(40<=zz P0)%Z)(PP:(zz P<=zz P0)%Z).
Hypotheses (Hn:zz n1 = (3*Z.of_nat (S N))%Z)(H9:zz m9 = (9^Z.of_nat (S N))%Z)(H6:zz d6 = (6*Z.of_nat (S N))%Z).
Hypotheses (Hn0:zz n10 = (3*Z.of_nat (S N0))%Z)(H90:zz m90 = (9^Z.of_nat (S N0))%Z)(H60:zz d60 = (6*Z.of_nat (S N0))%Z).
Hypotheses (Hlx:(0<=zz lx)%Z)(Hrn:(0<=zz rn)%Z)(Hrb:(0<=zz rb)%Z)(Hkc:(0<=zz kc)%Z)(Hla:forall i, (0<=zz (la i)<=zz P)%Z)(Hdet:(zz (detz c)<>0)%Z).
Hypotheses (Hmu:0<mu)(Hm3:IZR (zz m3b) = 2*mu)(Hcz:forall p q, IZR (zz (cz p q)) = cr mu p q).
Definition x0 := IZR (zz X0)/IZR (2^zz P0). Definition v0 := IZR (zz V0)/IZR (2^zz P0). Definition s0 := IZR (zz S0)/IZR (2^zz P0).
Notation box := (boite (er la)).
Definition vx (q:tr->R) := x0+q I1. Definition vv (q:tr->R) := v0-rho rn rb*q I1+q I2.
Definition dq q := dep (lam lx) mu (vx q) (vv q).
Definition XB := elarg Sc (dya P Sc P0 X0) (BigZ.shiftl 1 (P-la I1)).
Definition VB := elarg Sc (dya P Sc P0 V0) (BigZ.succ (BigZ.shiftr (BigZ.shiftl rn (P-la I1)) rb)+BigZ.shiftl 1 (P-la I2))%bigZ.
Definition SB := elarg Sc (dya P Sc P0 S0) (BigZ.shiftl 1 (P-la I3)).
Lemma eun i : er la i*un P = IZR (2^(zz P-zz (la i))).
Proof. pose proof (Hla i) as l. pose proof (p2r (zz (la i)) ltac:(lia)) as k. unfold er. apply Rmult_eq_reg_l with (IZR (2^zz (la i))); [|lra]. rewrite <- Rmult_assoc,Rinv_r,Rmult_1_l by lra. unfold un. rewrite <- mult_IZR,<- Z.pow_add_r by lia. do 2 f_equal. lia. Qed.
Lemma sh1 i : IZR (zz (BigZ.shiftl 1 (P-la i))%bigZ) = er la i*un P.
Proof. pose proof (Hla i) as l. rewrite eun,shl; rewrite BigZ.spec_sub. bz. now rewrite Z.mul_1_l. lia. Qed.
Lemma XB_ok q : box q -> inb P Sc (vx q) XB.
Proof. intro B. unfold XB. apply elarg_ok with (x := x0); auto. now apply dya_ok. rewrite sh1. unfold vx. replace (x0+q I1-x0) with (q I1) by ring. apply Rmult_le_compat_r. pose proof (un0 P HP); lra. apply B. Qed.
Lemma SB_ok q : box q -> inb P Sc (s0+q I3) SB.
Proof. intro B. unfold SB. apply elarg_ok with (x := s0); auto. now apply dya_ok. rewrite sh1. replace (s0+q I3-s0) with (q I3) by ring. apply Rmult_le_compat_r. pose proof (un0 P HP); lra. apply B. Qed.
Lemma VB_ok q : box q -> inb P Sc (vv q) VB.
Proof. intro B. pose proof (un0 P HP) as U. unfold VB. apply elarg_ok with (x := v0); auto. now apply dya_ok. rewrite BigZ.spec_add,plus_IZR,sh1,BigZ.spec_succ,BigZ.spec_shiftr. pose proof (Hla I1) as l1. rewrite shl by (rewrite BigZ.spec_sub; lia). rewrite BigZ.spec_sub.
 pose proof (succ_div (zz rn*2^(zz P-zz (la I1))) (zz rb) Hrb) as D. rewrite mult_IZR,<- eun in D. unfold vv. replace (v0-rho rn rb*q I1+q I2-v0) with (-(rho rn rb*q I1)+q I2) by ring.
 eapply Rle_trans; [apply Rmult_le_compat_r; [lra|apply Rabs_triang]|]. rewrite Rabs_Ropp,Rabs_mult,Rmult_plus_distr_r. apply Rplus_le_compat.
 - eapply Rle_trans; [|exact D]. unfold rho. rewrite Rabs_right by (apply Rle_ge,Rmult_le_pos; [now apply IZR_le|apply Rlt_le,Rinv_0_lt_compat,p2r; auto]). replace (IZR (zz rn)*(er la I1*un P)/IZR (2^zz rb)) with (IZR (zz rn)/IZR (2^zz rb)*er la I1*un P) by (unfold Rdiv; ring).
   apply Rmult_le_compat_r. lra. apply Rmult_le_compat_l; [|apply B]. apply Rmult_le_pos; [now apply IZR_le|apply Rlt_le,Rinv_0_lt_compat,p2r; auto].
 - apply Rmult_le_compat_r. lra. apply B. Qed.
Lemma b0_ok : box (fun _ => 0). Proof. intro i. rewrite Rabs_R0. apply Rlt_le,er0. intro j. apply Hla. Qed.
(* ---- centre ---- *)
Notation dans0 := (dans P0 Sc0).
Definition c0 := fun _:tr => 0.
Lemma vx0 : vx c0 = x0. Proof. unfold vx,c0. ring. Qed. Lemma vv0 : vv c0 = v0. Proof. unfold vv,c0. ring. Qed.
Definition Ok1 (L:lz) (l:lz) := dans0 (iter mu l (dq c0)) (lit Sc0 L) /\ bon (iter mu l (dq c0)).
Definition ini1 (L:lz) := let X := mk Sc0 X0 0 in let V := mk Sc0 V0 0 in okdep P0 Sc0 lx X && egal (depB P0 Sc0 lx m3b X V) L.
Lemma exact_ok m : inb P0 Sc0 (IZR (zz m)/IZR (2^zz P0)) (mk Sc0 m 0).
Proof. apply mk_ok; auto. bz. replace (IZR (zz m)/IZR (2^zz P0)*un P0-IZR (zz m)) with 0. rewrite Rabs_R0. lra. pose proof (un0 P0 HP0) as U. unfold un in *. field. lra. Qed.
Lemma ini1_ok L : ini1 L = true -> Ok1 L [].
Proof. unfold ini1. cbv zeta. rewrite andb_true_iff. intros [H1 H2]. split; simpl.
 - apply (egal_ok P0 Sc0 _ L _ HS0 HP0 H2). unfold dq. rewrite vx0,vv0. apply depB_ok; auto; apply exact_ok.
 - unfold dq. rewrite vx0. apply bon_dep; auto. apply (dep_pos P0 Sc0 HS0 HP0 lx Hlx _ H1). apply exact_ok. Qed.
Definition seg1 (hs L L':lz) := match suite1 P0 Sc0 cz N0 n10 hs (lit Sc0 L) with Some s => egal s L' | None => false end.
Lemma seg1_ok hs L L' l : seg1 hs L L' = true -> Ok1 L l -> Ok1 L' (l++hs).
Proof. unfold seg1. destruct (suite1 P0 Sc0 cz N0 n10 hs (lit Sc0 L)) as [s|] eqn:E; [|discriminate]. intros H [H1 H2]. destruct (suite1_ok P0 Sc0 HS0 HP0 mu cz Hcz N0 n10 Hn0 hs _ s _ E H1 H2) as [K1 K2]. unfold Ok1. rewrite iter_app. split; auto. now apply (egal_ok P0 Sc0 s). Qed.
(* ---- boite ---- *)
Definition E_ (L:lz*lz*lz) := let '(La,Lb,Lc) := L in E2 (lit Sc La) (lit Sc Lb) (lit Sc Lc).
Definition Ok2 (L:lz*lz*lz) (k:list nat) (l:lz) := forall q q', box q -> box q' -> exists T, arc mu T (dq q) (iter mu l (dq q)) k /\ aire (iter mu l (dq q))<>0 /\ paire P Sc (E_ L) (q I1-q' I1) (q I2-q' I2) (iter mu l (dq q)) (iter mu l (dq q')).
Definition egal3 (E:et2) (L:lz*lz*lz) := let '(La,Lb,Lc) := L in egal (Code.ev E) La && egal (e1 E) Lb && egal (e2 E) Lc.
Lemma egal3_ok E L t1 t2 y y' : egal3 E L = true -> paire P Sc E t1 t2 y y' -> paire P Sc (E_ L) t1 t2 y y'.
Proof. destruct L as [[La Lb] Lc]. unfold egal3. rewrite !andb_true_iff. intros [[H1 H2] H3] [K1 [K2 [K3 [K4 [d1 [d2 [K5 [K6 K7]]]]]]]]. unfold paire,E_. cbn [Code.ev e1 e2]. repeat split; try (eapply egal_ok; eauto; fail); try apply K3; try apply K4. exists d1,d2. split; [|split; auto]; eapply egal_ok; eauto. Qed.
Definition Eini := let st := depB P Sc lx m3b XB VB in let D := dvB P Sc m3b XB in E2 st (d1B Sc rn rb (dxB P Sc lx m3b st VB) D) D.
Definition ini2 (h:BigZ.t*BigZ.t) L := okdep P Sc lx XB && match pas2 P Sc cz (al0 P Sc) N n1 h Eini with Some (E,[]) => egal3 E L | _ => false end.
Lemma ini2_ok h L : ini2 h L = true -> Ok2 L [1%nat] [h].
Proof. unfold ini2. destruct h as [a b]. rewrite andb_true_iff. intros [H0 H]. destruct (pas2 P Sc cz (al0 P Sc) N n1 (a,b) Eini) as [[E [|? ?]]|] eqn:EP; try discriminate. intros q q' B B'.
 pose proof (dep_pos P Sc HS HP lx Hlx XB H0 _ (XB_ok q B)) as px. pose proof (dep_pos P Sc HS HP lx Hlx XB H0 _ (XB_ok q' B')) as px'.
 assert (Pa: paire P Sc Eini (q I1-q' I1) (q I2-q' I2) (dq q) (dq q')).
 { unfold paire,Eini. cbv zeta. cbn [Code.ev e1 e2]. split. apply depB_ok; auto. now apply XB_ok. now apply VB_ok. split. apply depB_ok; auto. now apply XB_ok. now apply VB_ok. split. now apply bon_dep. split. now apply bon_dep.
   apply (dep_pentes P Sc HS HP lx m3b mu Hlx Hmu Hm3 XB VB H0 rn rb Hrn Hrb (vx q) (vx q') (vv q) (vv q')); auto using XB_ok,VB_ok. unfold vx; ring. unfold vv; ring. }
 destruct (pas2_ok P Sc HS HP mu cz Hcz N n1 Hn _ _ a b Eini E [] _ _ _ _ (bonal_0 P Sc HS HP mu) EP Pa) as [Q1 Q2]. destruct (Q2 [1%nat]) as [A NZ]. exists 1%nat. split; auto. now apply typ_dep.
 exists (hr a b). cbn [iter]. split; auto. split; auto. now apply egal3_ok with E. Qed.
Definition seg2 (hs:lz) L k L' k' := match suite2 P Sc cz N n1 hs (E_ L) k with Some (E,k1) => egal3 E L' && memes k1 k' | None => false end.
Lemma seg2_ok hs L k L' k' l : seg2 hs L k L' k' = true -> Ok2 L k l -> Ok2 L' k' (l++hs).
Proof. unfold seg2. destruct (suite2 P Sc cz N n1 hs (E_ L) k) as [[E k1]|] eqn:EQ; [|discriminate]. rewrite andb_true_iff. intros [H1 H2] HO q q' B B'. apply memes_ok in H2. subst k1. destruct (HO q q' B B') as [T [A [NZ Pa]]]. rewrite !iter_app.
 destruct (suite2_ok P Sc HS HP mu cz Hcz N n1 Hn _ _ (dq q) hs (E_ L) k E k' _ _ T EQ Pa A NZ) as [T' [A' [NZ' Pa']]]. exists T'. split; auto. split; auto. now apply egal3_ok with E. Qed.
(* ---- arrivee ---- *)
Definition fin_ok (h:BigZ.t*BigZ.t) L1 L2 (kf:nat) := match finC P0 Sc0 cz N0 m90 d60 h (mk Sc0 S0 0) (lit Sc0 L1) with Some f => ok0 kc c la P0 (phiB P0 Sc0 f) | None => false end &&
  match finB P Sc cz N m9 d6 h SB (E_ L2) with Some (M,k) => okC kc c la P M && Nat.eqb k kf | None => false end.
Definition neg_ok := match sgn (enB P Sc m3b (depB P Sc lx m3b XB VB)) with Lt => okdep P Sc lx XB | _ => false end.
Theorem existence hs h L1 L2 k kf : Ok1 L1 hs -> Ok2 L2 k hs -> fin_ok h L1 L2 kf = true -> neg_ok = true ->
  exists x v T yT, -1<x<1 /\ enR mu (dep (lam lx) mu x v)<0 /\ arc mu T (dep (lam lx) mu x v) yT (k++[kf]) /\ forall i, phi yT i = 0.
Proof. intros [C1 _] HO. destruct h as [a b]. unfold fin_ok. rewrite andb_true_iff. destruct (finC P0 Sc0 cz N0 m90 d60 (a,b) (mk Sc0 S0 0) (lit Sc0 L1)) as [f|] eqn:EC; [|intros [? _]; discriminate].
 destruct (finB P Sc cz N m9 d6 (a,b) SB (E_ L2)) as [[M kk]|] eqn:EB; [|intros [_ ?]; discriminate]. rewrite andb_true_iff. intros [F0 [F1 F2]] HN. apply Nat.eqb_eq in F2. subst kk.
 set (yf := fun q => Y mu (hr a b) (iter mu hs (dq q)) (s0+q I3)). set (Phi := fun q i => phi (yf q) i).
 assert (L0: forall i, (0<=zz (la i))%Z) by (intro; apply Hla).
 destruct (point_fixe Phi (Cr kc c) (er la) (er0 la L0) (det_ok kc c Hkc Hdet)) as [q [Bq Zq]].
 - apply (ok0_ok kc c la Hkc L0 P0 Sc0 HP0 (Phi (fun _ => 0)) (phiB P0 Sc0 f)); auto. intro i. unfold Phi. apply phiB_ok; auto. unfold yf. apply (finC_ok P0 Sc0 HS0 HP0 mu cz Hcz N0 m90 d60 H90 H60 a b _ _ f _ _ EC C1). rewrite Rplus_0_r. apply exact_ok.
 - intros q q' B B'. destruct (HO q q' B B') as [T [_ [_ Pa]]]. destruct (finB_ok P Sc HS HP mu cz Hcz N m9 d6 H9 H6 a b SB _ M kf _ _ _ _ _ _ EB Pa (SB_ok q B) (SB_ok q' B')) as [[S [S1 S2]] _]. exists S. split.
   + intro i. unfold Phi,yf. rewrite S2. unfold s3. ring. + now apply (okC_ok kc c la Hkc L0 P Sc HP S M).
 - destruct (HO q q Bq Bq) as [T [A [NZ Pa]]]. destruct (finB_ok P Sc HS HP mu cz Hcz N m9 d6 H9 H6 a b SB _ M kf _ _ _ _ _ _ EB Pa (SB_ok q Bq) (SB_ok q Bq)) as [_ K].
   unfold neg_ok in HN. pose proof (fun Hd => enB_ok P Sc m3b mu (dq q) (depB P Sc lx m3b XB VB) HS HP Hm3 (depB_ok P Sc HS HP lx m3b mu Hlx Hmu Hm3 XB VB Hd _ _ (XB_ok q Bq) (VB_ok q Bq))) as En.
   destruct (sgn (enB P Sc m3b (depB P Sc lx m3b XB VB))) eqn:ES; try discriminate. specialize (En HN). apply (sgn_ok P Sc HP) in En. rewrite ES in En.
   exists (vx q),(vv q),(T+hr a b*(s0+q I3)),(yf q). split. now apply (dep_pos P Sc HS HP lx Hlx XB HN _ (XB_ok q Bq)). split; [exact En|]. split; [|exact Zq].
   apply arc_app with (iter mu hs (dq q)); auto. apply K. exact (Zq I1). Qed.
End Cert.
