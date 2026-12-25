(* In English: every point of the last box of the excursion E satisfies the escape criterion of Evade14.v (derniere_boite). *)
(* Tous les points de la derniere boite de la sortie E satisfont le critere d'evasion. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Arc Point Bouts Code6 Depart6 Vol6 Fam6 Lien6 Appli6 Norm6 Forme6 Unic6 Vols6 Don9 DonE Evade14.
Open Scope R_scope.
Definition entre (P:BigZ.t) (A:pos) (i:i4) (a b q:Z) := ((a*2^zz P<=q*zz (ce A i)) /\ (q*zz (ce A i)<=b*2^zz P))%Z.
Lemma ce_borne P A i a b q : (0<q)%Z -> (0<=zz P)%Z -> entre P A i a b q -> IZR a/IZR q<=IZR (zz (ce A i))/un P<=IZR b/IZR q.
Proof. intros q0 P0 [H1 H2]. assert (Q: 0<IZR q) by now apply IZR_lt. assert (U: 0<un P) by (unfold un; apply IZR_lt,Z.pow_pos_nonneg; lia). apply IZR_le in H1,H2. rewrite !mult_IZR in H1,H2. fold (un P) in H1,H2. set (c := IZR (zz (ce A i))) in *.
 split. - apply Rmult_le_reg_r with (IZR q*un P). now apply Rmult_lt_0_compat. replace (IZR a/IZR q*(IZR q*un P)) with (IZR a*un P) by (field; lra). replace (c/un P*(IZR q*un P)) with (IZR q*c) by (field; lra). exact H1.
 - apply Rmult_le_reg_r with (IZR q*un P). now apply Rmult_lt_0_compat. replace (IZR b/IZR q*(IZR q*un P)) with (IZR b*un P) by (field; lra). replace (c/un P*(IZR q*un P)) with (IZR q*c) by (field; lra). exact H2. Qed.
(* une boite dont les exposants valent au moins 40 et le repere au plus 2 est minuscule *)
Lemma petite P A z i : (0<=zz P)%Z -> (forall j, (40<=zz (ep A j))%Z) -> (forall j, (Z.abs (zz (re A i j))<=2*2^zz P)%Z) -> bx z -> Rabs (carte P A z i-IZR (zz (ce A i))/un P)<=1/1000000000.
Proof. intros P0 He Hr Hz. unfold carte. replace (IZR (zz (ce A i))/un P+s4 (fun j => IZR (zz (re A i j))/un P*(ta (ep A) j*z j))-IZR (zz (ce A i))/un P) with (s4 (fun j => IZR (zz (re A i j))/un P*(ta (ep A) j*z j))) by ring.
 assert (U: 0<un P) by (unfold un; apply IZR_lt,Z.pow_pos_nonneg; lia).
 assert (K: forall j, Rabs (IZR (zz (re A i j))/un P*(ta (ep A) j*z j))<=1/4000000000).
 { intro j. unfold Rdiv. rewrite !Rabs_mult. assert (a1: Rabs (IZR (zz (re A i j)))*Rabs (/un P)<=2). { rewrite <- abs_IZR,(Rabs_right (/un P)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; exact U). specialize (Hr j). apply IZR_le in Hr. rewrite mult_IZR in Hr. fold (un P) in Hr. apply Rmult_le_reg_r with (un P); auto. rewrite Rmult_assoc,Rinv_l by lra. lra. }
   assert (a2: 0<=ta (ep A) j<=/IZR (2^40)). { unfold ta. specialize (He j). assert (p: (2^40<=2^zz (ep A j))%Z) by (apply Z.pow_le_mono_r; lia). apply IZR_le in p. assert (0<IZR (2^40)) by (apply IZR_lt; reflexivity). split. apply Rlt_le,Rinv_0_lt_compat. lra. apply Rinv_le_contravar; lra. }
   assert (a3: Rabs (ta (ep A) j)*Rabs (z j)<=/IZR (2^40)). { rewrite (Rabs_right (ta _ _)) by lra. pose proof (Rabs_pos (z j)). pose proof (Hz j). apply Rle_trans with (ta (ep A) j*1). apply Rmult_le_compat_l; lra. lra. }
   apply Rle_trans with (2*/IZR (2^40)). apply Rmult_le_compat; auto. apply Rmult_le_pos; apply Rabs_pos. apply Rmult_le_pos; apply Rabs_pos. change (2^40)%Z with 1099511627776%Z. lra. }
 unfold s4. pose proof (K K1) as k1. pose proof (K K2) as k2. pose proof (K K3) as k3. pose proof (K K4) as k4. set (a := IZR (zz (re A i K1))/un P*(ta (ep A) K1*z K1)) in *. set (b := IZR (zz (re A i K2))/un P*(ta (ep A) K2*z K2)) in *. set (c := IZR (zz (re A i K3))/un P*(ta (ep A) K3*z K3)) in *. set (d := IZR (zz (re A i K4))/un P*(ta (ep A) K4*z K4)) in *.
 pose proof (Rabs_triang (a+b+c) d). pose proof (Rabs_triang (a+b) c). pose proof (Rabs_triang a b). lra. Qed.
Definition pet (P:BigZ.t) (A:pos) := let e := fun j => Z.leb 40 (zz (ep A j)) in let r := fun i j => Z.leb (Z.abs (zz (re A i j))) (2*2^zz P) in let l := fun i => (r i K1 && r i K2 && r i K3 && r i K4)%bool in (e K1 && e K2 && e K3 && e K4 && l K1 && l K2 && l K3 && l K4)%bool.
Lemma pet_ok P A : pet P A = true -> (forall j, (40<=zz (ep A j))%Z) /\ forall i j, (Z.abs (zz (re A i j))<=2*2^zz P)%Z.
Proof. unfold pet. rewrite !andb_true_iff,!Z.leb_le. intro H. split; [intros [| | |]|intros [| | |] [| | |]]; tauto. Qed.
(* le critere, a partir de quatre encadrements *)
Lemma crit_num w : 23570/10000<=w K1<=23573/10000 -> 1548/10000<=w K2<=1549/10000 -> -1936/10000<=w K3<=-1933/10000 -> 113219/10000<=w K4<=113223/10000 -> crit (S6 w).
Proof. intros H1 H2 H3 H4. set (g1 := w K1) in *. set (g2 := w K2) in *. assert (r1: 4242/10000<=/g1<=4243/10000). { split; apply Rmult_le_reg_r with g1; try lra; rewrite Rinv_l by lra; lra. }
 assert (r2: 64555/10000<=/g2<=64600/10000). { split; apply Rmult_le_reg_r with g2; try lra; rewrite Rinv_l by lra; lra. }
 assert (g12_: 1452/10000<=g12 w). { unfold g12. fold g1 g2. apply Rmult_le_reg_r with (/g1+/g2). lra. rewrite Rinv_l by lra. lra. }
 assert (a: -4564/10000<=ra w<=-4555/10000). { unfold ra. fold g1. split; nra. } assert (b: 17526/10000<=rb w<=17539/10000). { unfold rb. fold g2. split; nra. }
 assert (Nu: 82/100<=nu6 w). { unfold nu6. fold g1 g2. assert (ra w*ra w<=2084/10000) by nra. assert (ra w*rb w<=-7980/10000) by nra. assert (rb w*rb w<=30762/10000) by nra. lra. }
 assert (Dd: 0<dD (/g1) (/g2)<=4470/100). { unfold dD. set (u := /g1) in *. set (v := /g2) in *. split; nra. }
 assert (Ga: 169/10000<=gam w). { unfold gam. fold g1 g2. apply Rmult_le_reg_r with (dD (/g1) (/g2)). lra. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 assert (C: 13/100<=cc w). { unfold cc. replace (13/100) with (sqrt ((13/100)*(13/100))) by (apply sqrt_square; lra). apply sqrt_le_1_alt. lra. }
 split. apply bon_S6; fold g1 g2; lra. split. apply ene_S6; fold g1 g2; lra.
 assert (St: st (S6 w) = /g2+/g1/2-1/2) by (unfold st; cbn [S6]; fold g1 g2; field; lra). assert (Vt: vt (S6 w) = rb w+ra w/2) by (unfold vt; cbn [S6]; field).
 assert (s6: 616/100<=st (S6 w)) by (rewrite St; lra). split. lra. split. rewrite Vt. lra. split. { assert (/st (S6 w)<=/(616/100)) by (apply Rinv_le_contravar; lra). rewrite Vt. assert (15244/10000<=rb w+ra w/2) by lra. nra. }
 split. cbn [S6]. fold g1. lra.
 unfold tt. cbn [S6]. fold g1 g2. replace (0*-ra w- -/g1*(cc w*(/g1+(/g2+/g2)))) with (/g1*(cc w*(/g1+2*/g2))) by ring. assert (1733/1000<=cc w*(/g1+2*/g2)) by nra. nra. Qed.
Theorem derniere_boite z : bx z -> crit (S6 (carte P_ pE143 z)).
Proof. intro Hz. assert (P0: (0<=zz P_)%Z) by (vm_compute; discriminate). destruct (pet_ok P_ pE143 ltac:(vm_compute; reflexivity)) as [He Hr].
 pose proof (petite P_ pE143 z K1 P0 He (Hr K1) Hz) as p1. pose proof (petite P_ pE143 z K2 P0 He (Hr K2) Hz) as p2. pose proof (petite P_ pE143 z K3 P0 He (Hr K3) Hz) as p3. pose proof (petite P_ pE143 z K4 P0 He (Hr K4) Hz) as p4.
 pose proof (ce_borne P_ pE143 K1 23571 23572 10000 eq_refl P0 ltac:(split; vm_compute; discriminate)) as c1. pose proof (ce_borne P_ pE143 K2 15487 15488 100000 eq_refl P0 ltac:(split; vm_compute; discriminate)) as c2.
 pose proof (ce_borne P_ pE143 K3 (-1935) (-1934) 10000 eq_refl P0 ltac:(split; vm_compute; discriminate)) as c3. pose proof (ce_borne P_ pE143 K4 113220 113222 10000 eq_refl P0 ltac:(split; vm_compute; discriminate)) as c4.
 apply Rabs_le_between in p1,p2,p3,p4. apply crit_num; lra. Qed.
Print Assumptions derniere_boite.
