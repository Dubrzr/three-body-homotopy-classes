(* Le theorem d'un vol entier, quand l'ensemble tourne un peu ; le mouvement est donne par une formule ou le moment j apparait. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Code6 Depart6 Vol6 Fam6 Lien6 EtatJ CodeJ DepartJ.
Import ListNotations. Open Scope R_scope.
Definition bons_signes (k:nat) (sg:bool) (y:etat) := forall p, if Bool.eqb sg (sgk k p) then 0<y p CX else y p CX<0.
Section Ok.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation dans := (dans P Sc). Notation un := (un P).
Lemma signe_ok b x X : inb x X -> signe b X = true -> if b then 0<x else x<0.
Proof. intros H E. destruct b; cbn [signe] in E. now apply (posb_ok P Sc HP x X). pose proof (posb_ok P Sc HP (-x) (opp X) (opp_ok P Sc x X H) E). lra. Qed.
Lemma signes_ok k sg y yb : dans y yb -> signes k sg yb = true -> bons_signes k sg y.
Proof. intros H E p. unfold signes in E. rewrite !andb_true_iff in E. destruct E as [[e3 e2] e1]. destruct p; eapply signe_ok; eauto. Qed.
Variable cz:pa->pa->BigZ.t. Hypothesis Hcz : forall p q, IZR (zz (cz p q)) = cr 1 p q.
Variables iM iD : nat.
Variables (N0:nat) (n10 m90 d60:BigZ.t). Hypotheses (Hn0:zz n10 = (3*Z.of_nat (S N0))%Z)(H90:zz m90 = (9^Z.of_nat (S N0))%Z)(H60:zz d60 = (6*Z.of_nat (S N0))%Z).
Variables (N:nat) (n1 m9 d6:BigZ.t). Hypotheses (Hn:zz n1 = (3*Z.of_nat (S N))%Z)(H9:zz m9 = (9^Z.of_nat (S N))%Z)(H6:zz d6 = (6*Z.of_nat (S N))%Z).
Section V.
Variables (A A':pos) (V:vol6).
Notation s0R := (s0R P V). Notation sg6 := (sg6 V). Notation cF := (cF P A'). Notation carte := (carte P).
Definition F0J (jm:R) (z:v4) (s:R) : etat := Y 1 (hr (fst (v_hf V)) (snd (v_hf V))) (iter 1 (v_hs V) (saut 1 (hr (fst (v_h0 V)) (snd (v_h0 V))) (SJ (carte A z) jm))) s.
Definition T0J := hr (fst (v_h0 V)) (snd (v_h0 V))+dur (v_hs V).
Definition hfJ := hr (fst (v_hf V)) (snd (v_hf V)).
Variables (jm:R)(jB:bo)(sg:bool). Hypothesis Hj : inb jm jB.
Theorem vol_okj r0 M Ms : vol_calcj P Sc cz iM iD N0 n10 m90 d60 N n1 m9 d6 jB A A' V sg = Some (r0,M,Ms) ->
 (forall j, (0<=zz (ep A j))%Z) /\ (0<=zz (v_ls V))%Z /\ exists (F:v4->R->etat) (T0 hf:R), (forall z s, F z s = F0J jm z s) /\ T0 = T0J /\ hf = hfJ /\ 0<hf /\ 0<hr (fst (v_h0 V)) (snd (v_h0 V))<=T0 /\ 0<T0 /\ (forall i, inb (arr (v_k V) (F o4 s0R) i-cF i) (r0 i)) /\
 (forall z z' t, bx z -> bx z' -> Rabs t<=1 -> exists T:i4->i5->R, (forall j i, inb (T j i) (M j i)) /\ forall i, arr (v_k V) (F z (s0R+t*sg6)) i-arr (v_k V) (F z' (s0R+t*sg6)) i = s4 (fun j => T j i*(ta (ep A) j*(z j-z' j)))) /\
 (forall z t t', bx z -> Rabs t<=1 -> Rabs t'<=1 -> exists Ts:i5->R, (forall i, inb (Ts i) (Ms i)) /\ forall i, arr (v_k V) (F z (s0R+t*sg6)) i-arr (v_k V) (F z (s0R+t'*sg6)) i = Ts i*(sg6*(t-t'))) /\
 (forall z t, bx z -> Rabs t<=1 -> 0<s0R+t*sg6 /\ 0<carte A z K1 /\ 0<carte A z K2 /\ 0<gaj (carte A z) jm /\ bon (F z (s0R+t*sg6)) /\ (aire (F z (s0R+t*sg6)) = 0 -> arc 1 (T0+hf*(s0R+t*sg6)) (SJ (carte A z) jm) (F z (s0R+t*sg6)) [3%nat;v_k V] /\ 0<daire (F z (s0R+t*sg6)))) /\
 (forall z t, bx z -> Rabs t<=1 -> exists f d, 0<d /\ sol 1 f (-d) (T0+hf*(s0R+t*sg6)+d) /\ f 0 = SJ (carte A z) jm /\ f (T0+hf*(s0R+t*sg6)) = F z (s0R+t*sg6)) /\
 (forall z t, bx z -> Rabs t<=1 -> bons_signes (v_k V) sg (F z (s0R+t*sg6))).
Proof. unfold vol_calcj. cbv zeta. set (x0 := centrej P Sc jB A). set (xb := largej P Sc jB A). destruct (_ && _ && _ && _ && _) eqn:K; [|discriminate]. rewrite !andb_true_iff in K. destruct K as [[[[k1 k2] k3] k4] k5].
 assert (E0: forall j, (0<=zz (ep A j))%Z). { intro j. pose proof (et4_ok _ k3 j) as q. now apply leb_le in q. } apply leb_le in k4. apply leb_le in k5. change (zz 0%bigZ) with 0%Z in k4.
 set (D0 := tab4 (fun j => penj P Sc xb (ipenj P Sc xb) (fun i => ex Sc (re A i j)))). destruct (v_h0 V) as [a b] eqn:Eh0. destruct (v_hf V) as [af bf] eqn:Ehf.
 destruct (etape P Sc (ep A) cz iM iD N0 n10 N n1 (al0 P Sc) (a,b) (depj P Sc x0) D0) as [[c1 D1]|] eqn:E1; [|discriminate]. destruct (trajet P Sc (ep A) cz iM iD N0 n10 N n1 (v_hs V) c1 D1) as [[c D]|] eqn:E2; [|discriminate].
 set (sB := mk Sc (v_s V) (BigZ.shiftl 1 (P-v_ls V))). destruct (finc P Sc cz iM N0 m90 d60 (af,bf) (ex Sc (v_s V)) c) as [y0|] eqn:E3; [|discriminate]. destruct (fin4 P Sc cz iM iD N m9 d6 (af,bf) sB (v_k V) (boite Sc (ep A) c D) D) as [[M' Ms']|] eqn:E4; [|discriminate]. destruct (finc P Sc cz iM N m9 d6 (af,bf) sB (boite Sc (ep A) c D)) as [yb|] eqn:E5; [|discriminate]. destruct (signes (v_k V) sg yb) eqn:E6; [|discriminate].
 intro R. injection R as <- <- <-. split; auto. split; auto. pose proof (un0 P HP) as U.
 (* la boite de depart *)
 assert (HW: forall z, bx z -> forall i, inb (carte A z i) (tab4 (fun i => mk Sc (ce A i) (z4 (fun j => BigZ.succ (BigZ.shiftr (BigZ.abs (re A i j)) (ep A j))))) i)).
 { intros z Hz i. rewrite tab4_ok. apply mk_ok; auto. unfold carte. rewrite Rmult_plus_distr_r. replace (IZR (zz (ce A i))/un*un) with (IZR (zz (ce A i))) by (field; lra). match goal with |- Rabs (?u+?v-?u)<=_ => replace (u+v-u) with v by ring end. rewrite z4_IZR.
   assert (G: forall j, Rabs (IZR (zz (re A i j))/un*(ta (ep A) j*z j))*un<=IZR (zz (BigZ.succ (BigZ.shiftr (BigZ.abs (re A i j)) (ep A j))))).
   { intro j. pose proof (gros_ok P Sc HP N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 _ (ex Sc (re A i j)) (ep A j) (z j) (ex_ok P Sc HS HP (re A i j)) (E0 j) (Hz j)) as g. unfold gros,ex,mk in g. cbn [bm be] in g. rewrite !BigZ.spec_succ,!BigZ.spec_shiftr,!BigZ.spec_add,!BigZ.spec_abs in *. change (zz 0%bigZ) with 0%Z in g. rewrite Z.add_0_r in g. exact g. }
   pose proof (G K1) as g1. pose proof (G K2) as g2. pose proof (G K3) as g3. pose proof (G K4) as g4. unfold s4. set (A1 := _*(_*z K1)) in *. set (A2 := _*(_*z K2)) in *. set (A3 := _*(_*z K3)) in *. set (A4 := _*(_*z K4)) in *.
   rewrite <- (Rabs_right un) in g1,g2,g3,g4 by lra. rewrite <- !Rabs_mult in *. rewrite !Rmult_plus_distr_r. pose proof (Rabs_triang (A1*un+A2*un+A3*un) (A4*un)). pose proof (Rabs_triang (A1*un+A2*un) (A3*un)). pose proof (Rabs_triang (A1*un) (A2*un)). lra. }
 assert (Hc: forall i, inb (carte A o4 i) (tab4 (fun i => ex Sc (ce A i)) i)). { intro i. rewrite tab4_ok,carte_o. now apply ex_ok. }
 pose proof (depj_ok P Sc HS HP jm jB Hj _ k1 (carte A o4) Hc) as [Hc0 _]. fold (centrej P Sc jB A) in Hc0. fold x0 in Hc0.
 assert (HB: forall z, bx z -> dans (SJ (carte A z) jm) (depj P Sc xb) /\ bon (SJ (carte A z) jm) /\ typ 3 (SJ (carte A z) jm)) by (intros z Hz; apply (depj_ok P Sc HS HP jm jB Hj _ k2 (carte A z) (HW z Hz))).
 assert (HP2: forall z, bx z -> bonsj P Sc jm jB _ (carte A z)) by (intros z Hz; apply (prepj_bons P Sc HS HP jm jB Hj _ k2 (carte A z) (HW z Hz))).
 assert (F0: Fam6.fam P Sc (ep A) (fun z => SJ (carte A z) jm) D0).
 { assert (HL: forall i i0, i<>i0 -> (forall k, k = i \/ k = i0 \/ (k<>i /\ k<>i0)) -> lien2 P Sc (ep A) (fun z => SJ (carte A z) jm) D0 i i0).
   { intros i i0 Nij _ z z' Hz Hz' Ez. exists (penJ (carte A z) (carte A z') (fun l => IZR (zz (re A l i))/un) jm),(penJ (carte A z) (carte A z') (fun l => IZR (zz (re A l i0))/un) jm). unfold D0. rewrite !tab4_ok.
     split; [|split]. - apply (penj_ok P Sc HS HP jm jB Hj _ k2); auto. intro l. now apply ex_ok. - apply (penj_ok P Sc HS HP jm jB Hj _ k2); auto. intro l. now apply ex_ok.
     - intros p o. rewrite (penj_diff P Sc jm jB _ _ _ (HP2 z Hz) (HP2 z' Hz')). rewrite <- penj_lin. apply (f_equal (fun d => penJ (carte A z) (carte A z') d jm p o)). apply functional_extensionality. intro l. rewrite carte_diff. unfold s4.
       destruct i,i0; try congruence; rewrite ?(Ez K1),?(Ez K2),?(Ez K3),?(Ez K4) by congruence; ring. }
   constructor. intros z Hz. apply (HB z Hz). apply HL. congruence. intros [| | |]; intuition congruence. apply HL. congruence. intros [| | |]; intuition congruence. }
 destruct (etape_ok P Sc HS HP cz Hcz iM iD N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 (ep A) E0 (al0 P Sc) _ a b _ D0 c1 D1 _ (bonal_0 P Sc HS HP 1) E1 Hc0 F0) as [h0 [Hc1 [F1 A1]]].
 destruct (trajet_ok P Sc HS HP cz Hcz iM iD N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 (ep A) E0 (v_hs V) c1 D1 c D _ E2 Hc1 F1) as [d0 [Hc2 [F2 A2]]].
 set (y2 := fun z => iter 1 (v_hs V) (saut 1 (hr a b) (SJ (carte A z) jm))) in *.
 assert (HB2: forall z, bx z -> dans (y2 z) (boite Sc (ep A) c D)) by (intros z Hz; apply (boite_ok P Sc HS HP N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 (ep A) E0 y2 D c z F2 Hc2 Hz)).
 destruct (fin4_ok P Sc HS HP cz Hcz iM iD N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 (ep A) af bf sB (v_k V) _ D M' Ms' y2 E4 HB2 F2) as [hf0 [G1 [G2 G3]]].
 assert (HsB: forall t, Rabs t<=1 -> inb (s0R+t*sg6) sB). { intros t Ht. unfold sB. apply mk_ok; auto. rewrite shl; rewrite BigZ.spec_sub; [|lia]. change (zz 1%bigZ) with 1%Z. rewrite Z.mul_1_l. unfold s0R,sg6.
   assert (Q: 0<IZR (2^zz (v_ls V))) by (apply IZR_lt,Z.pow_pos_nonneg; lia). assert (EU: un = IZR (2^(zz P-zz (v_ls V)))*IZR (2^zz (v_ls V))). { unfold Num.un. rewrite <- mult_IZR,<- Z.pow_add_r by lia. do 2 f_equal. lia. }
   replace ((IZR (zz (v_s V))/un+t*/IZR (2^zz (v_ls V)))*un-IZR (zz (v_s V))) with (t*(un*/IZR (2^zz (v_ls V)))) by (field; lra). rewrite EU at 1. replace (IZR (2^(zz P-zz (v_ls V)))*IZR (2^zz (v_ls V))*/IZR (2^zz (v_ls V))) with (IZR (2^(zz P-zz (v_ls V)))) by (field; lra).
   assert (0<=IZR (2^(zz P-zz (v_ls V)))) by (apply IZR_le,Z.pow_nonneg; lia). rewrite Rabs_mult,(Rabs_right (IZR _)) by lra. rewrite <- (Rmult_1_l (IZR (2^(zz P-zz (v_ls V))))) at 2. now apply Rmult_le_compat_r. }
 exists (fun z s => Y 1 (hr af bf) (y2 z) s),(hr a b+dur (v_hs V)),(hr af bf). split. { intros z s. unfold F0J,T0J,hfJ. rewrite Eh0,Ehf. reflexivity. } split. { unfold T0J. rewrite Eh0. reflexivity. } split. { unfold hfJ. rewrite Ehf. reflexivity. } split; auto. split. cbn [fst snd]. lra. split. lra. split; [|split; [|split; [|split; [|split]]]].
 - pose proof (finc_ok P Sc HS HP cz Hcz iM N0 n10 m90 d60 Hn0 H90 H60 af bf _ c y0 (y2 o4) s0R E3 Hc2 (ex_ok P Sc HS HP (v_s V))) as Hy0. intro i. pose proof (fun q => arrB_ok P Sc HS HP (v_k V) _ y0 q Hy0) as Q.
   destruct i; cbn [tabF cF]; try (apply moins_ok; auto; now apply ex_ok). rewrite Rminus_0_r. apply Q.
 - intros z z' t Hz Hz' Ht. apply G1; auto.
 - intros z t t' Hz Ht Ht'. destruct (G2 z _ _ Hz (HsB t Ht) (HsB t' Ht')) as [Ts [g1 g2]]. exists Ts. split; auto. intro i. rewrite g2. ring.
 - intros z t Hz Ht. destruct (G3 z _ Hz (HsB t Ht)) as [g0 [g1 [g2 _]]]. destruct (HP2 z Hz) as [[_ p1 p2 _ _ _ _ _ _ _ _ _ _ _ _ _] _ _ _ c20 _ _ _]. split; auto. split; auto. split; auto. split; auto. split; auto. intro A0. destruct (g2 A0) as [g3 g4]. split; auto.
   destruct (HB z Hz) as [_ [_ T3]]. destruct (A1 z [3%nat] Hz (ex_intro _ 3%nat (conj T3 eq_refl))) as [a1 a2]. destruct (A2 z (hr a b) (SJ (carte A z) jm) [3%nat] Hz a1 a2) as [a3 a4]. change [3%nat;v_k V] with ([3%nat]++[v_k V]). now apply arc_app with (y2 z).
 - intros z t Hz Ht. destruct (G3 z _ Hz (HsB t Ht)) as [g0 [g1 [_ [g98 gS]]]]. destruct (HB z Hz) as [_ [_ T3]]. destruct (A1 z [3%nat] Hz (ex_intro _ 3%nat (conj T3 eq_refl))) as [a1 a2]. destruct (A2 z (hr a b) (SJ (carte A z) jm) [3%nat] Hz a1 a2) as [[a3 [f [d [L [d1 [Sf [f0 [fT _]]]]]]]] _].
   set (T0 := hr a b+dur (v_hs V)) in *. set (h := hr af bf) in *. set (s := s0R+t*sg6) in *. assert (hs: 0<h*s) by now apply Rmult_lt_0_compat. assert (hs2: h*s<=9/8*h) by (rewrite (Rmult_comm h); apply Rmult_le_compat_r; lra). set (r := Rmin d (h/2)). assert (r0: 0<r /\ r<=d /\ r<=h/2) by (unfold r; split; [apply Rmin_pos; lra|split; [apply Rmin_l|apply Rmin_r]]).
   exists (fun u => if Rle_dec u T0 then f u else Y 1 h (y2 z) ((u-T0)/h)),r. split. apply r0. split; [|split].
   + apply (colle_sol 1 f (fun u => Y 1 h (y2 z) ((u-T0)/h)) T0 (-r) (T0+h*s+r) r). apply r0. split; lra. eapply sol_inc; [| |exact Sf]; lra.
     pose proof (sol_dec 1 _ _ _ T0 gS) as Q. eapply sol_inc; [| |exact Q]; lra. rewrite fT. replace ((T0-T0)/h) with 0 by (field; lra). symmetry. apply Y0.
   + destruct (Rle_dec 0 T0); auto. lra.
   + destruct (Rle_dec (T0+h*s) T0); [lra|]. f_equal. field. lra.
 - intros z t Hz Ht. pose proof (finc_ok P Sc HS HP cz Hcz iM N n1 m9 d6 Hn H9 H6 af bf sB _ yb (y2 z) _ E5 (HB2 z Hz) (HsB t Ht)) as Hy. exact (signes_ok _ _ _ _ Hy E6). Qed.
End V.
End Ok.
