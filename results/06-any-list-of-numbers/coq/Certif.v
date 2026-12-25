(* Du certificat numerique a l'existence d'un arc entre deux instants de symetrie. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk.
Import ListNotations. Open Scope R_scope.
Lemma p2r n : (0<=n)%Z -> 0<IZR (2^n). Proof. intro. apply IZR_lt,Z.pow_pos_nonneg; lia. Qed.
Section Mat.
Variables (kc:BigZ.t) (c:tr->tr->BigZ.t) (la:tr->BigZ.t).
Hypotheses (K0:(0<=zz kc)%Z)(L0:forall i, (0<=zz (la i))%Z)(D0:(zz (detz c)<>0)%Z).
Definition Cr i k := IZR (zz (c i k))/IZR (2^zz kc).
Definition er i := /IZR (2^zz (la i)).
Lemma er0 i : 0<er i. Proof. unfold er. apply Rinv_0_lt_compat,p2r. auto. Qed.
Lemma det_ok : det3 Cr<>0.
Proof. pose proof (p2r _ K0) as k. assert (E: det3 Cr = IZR (zz (detz c))/IZR (2^zz kc)^3).
 { unfold det3,Cr,detz. rewrite !BigZ.spec_add,!BigZ.spec_sub,!BigZ.spec_mul,!BigZ.spec_sub,!BigZ.spec_mul,!plus_IZR,!minus_IZR,!mult_IZR,!minus_IZR,!mult_IZR. field. lra. }
 rewrite E. apply Rmult_integral_contrapositive_currified. intro H. apply D0. now apply eq_IZR. apply Rinv_neq_0_compat,pow_nonzero. lra. Qed.
Section Boite.
Variables P Sc : BigZ.t. Hypothesis HP:(40<=zz P)%Z.
Notation un := (un P).
Lemma Epk : IZR (2^(zz P+zz kc)) = un*IZR (2^zz kc). Proof. unfold Num.un. rewrite <- mult_IZR,<- Z.pow_add_r by lia. reflexivity. Qed.
Lemma dev_ok (T:tr->tr->R) M i j : (forall i j, inb P Sc (T i j) (M i j)) -> Rabs (dl i j-s3 (fun k => Cr i k*T k j))*IZR (2^(zz P+zz kc))<=IZR (zz (dev kc c P M i j)).
Proof. intro H. unfold dev. rewrite BigZ.spec_add,plus_IZR,BigZ.spec_abs,abs_IZR,BigZ.spec_sub,minus_IZR. unfold s3z. rewrite !BigZ.spec_add,!BigZ.spec_mul,!BigZ.spec_abs,!plus_IZR,!mult_IZR,!abs_IZR.
 assert (Ed: IZR (zz (match i,j with I1,I1|I2,I2|I3,I3 => BigZ.shiftl 1 (P+kc) | _,_ => 0%bigZ end)) = dl i j*IZR (2^(zz P+zz kc))). { assert (E1: zz (BigZ.shiftl 1 (P+kc)%bigZ) = (2^(zz P+zz kc))%Z). { rewrite shl; rewrite BigZ.spec_add. bz. lia. lia. } destruct i,j; unfold dl; rewrite ?E1; bz; ring. }
 rewrite Ed. rewrite Epk. pose proof (p2r _ K0) as k. pose proof (un0 P HP) as U. rewrite <- (Rabs_right (un*IZR (2^zz kc))) at 1 by (apply Rle_ge,Rlt_le,Rmult_lt_0_compat; auto). rewrite <- Rabs_mult. unfold s3,Cr.
 pose proof (proj1 (H I1 j)) as h1. pose proof (proj1 (H I2 j)) as h2. pose proof (proj1 (H I3 j)) as h3.
 set (m1 := IZR (zz (bm (M I1 j)))) in *. set (m2 := IZR (zz (bm (M I2 j)))) in *. set (m3 := IZR (zz (bm (M I3 j)))) in *. set (c1 := IZR (zz (c i I1))). set (c2 := IZR (zz (c i I2))). set (c3 := IZR (zz (c i I3))).
 replace ((dl i j-(c1/IZR (2^zz kc)*T I1 j+c2/IZR (2^zz kc)*T I2 j+c3/IZR (2^zz kc)*T I3 j))*(un*IZR (2^zz kc))) with ((dl i j*(un*IZR (2^zz kc))-(c1*m1+c2*m2+c3*m3))+-(c1*(T I1 j*un-m1)+c2*(T I2 j*un-m2)+c3*(T I3 j*un-m3))) by (field; lra).
 eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat_l. rewrite Rabs_Ropp. eapply Rle_trans; [apply Rabs_triang|]. eapply Rle_trans; [apply Rplus_le_compat_r,Rabs_triang|]. rewrite !Rabs_mult.
 pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos c1) h1). pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos c2) h2). pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos c3) h3). lra. Qed.
Lemma okC_ok (T:tr->tr->R) M : (forall i j, inb P Sc (T i j) (M i j)) -> okC kc c la P M = true -> forall i, s3 (fun j => Rabs (dl i j-s3 (fun k => Cr i k*T k j))*er j)<=er i/2.
Proof. intros H E i. assert (Hi: (BigZ.leb 0 (la i-la I1+64) && BigZ.leb 0 (la i-la I2+64) && BigZ.leb 0 (la i-la I3+64) && BigZ.leb (2*s3z (fun j => BigZ.shiftl (dev kc c P M i j) (la i-la j+64))) (BigZ.shiftl 1 (P+kc+64)))%bigZ = true).
 { unfold okC in E. cbv zeta in E. rewrite !andb_true_iff in E. rewrite !andb_true_iff. destruct E as [[E1 E2] E3]. destruct i; tauto. }
 rewrite !andb_true_iff in Hi. destruct Hi as [[[h1 h2] h3] h]. apply leb_le in h1,h2,h3,h. rewrite !BigZ.spec_add,!BigZ.spec_sub in h1,h2,h3. change (zz 64%bigZ) with 64%Z in *. bz.
 unfold s3z in h. rewrite BigZ.spec_mul,!BigZ.spec_add in h. rewrite !shl in h by (rewrite ?BigZ.spec_add,?BigZ.spec_sub; change (zz 64%bigZ) with 64%Z; lia). rewrite !BigZ.spec_add,!BigZ.spec_sub in h. change (zz 64%bigZ) with 64%Z in *. bz. apply IZR_le in h. rewrite !mult_IZR,!plus_IZR,!mult_IZR in h.
 pose proof (L0 i) as li. assert (F: forall j, (0<=zz (la i)-zz (la j)+64)%Z -> IZR (2^(zz (la i)-zz (la j)+64)) = IZR (2^64)*IZR (2^zz (la i))*er j).
 { intros j Hj. pose proof (L0 j) as lj. unfold er. apply Rmult_eq_reg_r with (IZR (2^zz (la j))). 2: apply Rgt_not_eq,p2r; auto. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by (apply Rgt_not_eq,p2r; auto). rewrite <- !mult_IZR,<- !Z.pow_add_r by lia. do 2 f_equal. lia. }
 rewrite !F in h by assumption. replace (2^(zz P+zz kc+64))%Z with (2^(zz P+zz kc)*2^64)%Z in h by (rewrite <- Z.pow_add_r by lia; reflexivity). rewrite mult_IZR in h.
 pose proof (dev_ok T M i I1 H) as d1. pose proof (dev_ok T M i I2 H) as d2. pose proof (dev_ok T M i I3 H) as d3. unfold s3 at 1. set (r1 := Rabs (dl i I1-_)) in *. set (r2 := Rabs (dl i I2-_)) in *. set (r3 := Rabs (dl i I3-_)) in *.
 set (V := IZR (2^(zz P+zz kc))) in *. assert (V0: 0<V) by (apply p2r; lia). set (A := IZR (2^zz (la i))) in *. assert (A0: 0<A) by (apply p2r; auto). set (Q := IZR (2^64)) in *. assert (Q0: 0<Q) by (apply p2r; lia).
 pose proof (er0 I1) as e1'. pose proof (er0 I2) as e2'. pose proof (er0 I3) as e3'. assert (Ei: er i = /A) by reflexivity.
 assert (W: 2*((r1*er I1+r2*er I2+r3*er I3)*A)*(V*Q)<=1*(V*Q)).
 { eapply Rle_trans; [|exact h || (rewrite Rmult_1_l; exact h)]. replace (2*((r1*er I1+r2*er I2+r3*er I3)*A)*(V*Q)) with (2*((r1*V)*(Q*A*er I1)+(r2*V)*(Q*A*er I2)+(r3*V)*(Q*A*er I3))) by ring. apply Rmult_le_compat_l. lra.
   assert (qa: 0<Q*A) by (apply Rmult_lt_0_compat; auto). repeat apply Rplus_le_compat; apply Rmult_le_compat_r; auto; apply Rlt_le,Rmult_lt_0_compat; auto. }
 apply Rmult_le_reg_r in W; [|apply Rmult_lt_0_compat; auto]. rewrite Ei. apply Rmult_le_reg_r with A; auto. unfold Rdiv. replace (/A*/2*A) with (/2) by (field; lra). lra. Qed.
Lemma ok0_ok (f:tr->R) B : (forall k, inb P Sc (f k) (B k)) -> ok0 kc c la P B = true -> forall i, Rabs (s3 (fun k => Cr i k*f k))<=er i/2.
Proof. intros H E i. assert (Hi: (BigZ.leb 0 (P+kc-la i) && BigZ.leb (2*s3z (fun k => BigZ.abs (c i k)*(BigZ.abs (bm (B k))+be (B k)))) (BigZ.shiftl 1 (P+kc-la i)))%bigZ = true).
 { unfold ok0 in E. cbv zeta in E. rewrite !andb_true_iff in E. rewrite !andb_true_iff. destruct E as [[E1 E2] E3]. destruct i; tauto. }
 rewrite andb_true_iff in Hi. destruct Hi as [h1 h]. apply leb_le in h1,h. rewrite !BigZ.spec_sub,!BigZ.spec_add in h1. bz. unfold s3z in h. rewrite shl in h by (rewrite BigZ.spec_sub,BigZ.spec_add; lia). rewrite !BigZ.spec_mul,!BigZ.spec_add,!BigZ.spec_mul,!BigZ.spec_add,!BigZ.spec_abs,BigZ.spec_sub,BigZ.spec_add in h. bz. rewrite Z.mul_1_l in h. apply IZR_le in h. rewrite !mult_IZR,!plus_IZR,!mult_IZR,!plus_IZR,!abs_IZR in h.
 pose proof (L0 i) as li. pose proof (un0 P HP) as U. pose proof (p2r _ K0) as k0. pose proof (p2r _ li) as l0.
 assert (Eq: IZR (2^(zz P+zz kc-zz (la i))) = un*IZR (2^zz kc)*er i). { unfold er. apply Rmult_eq_reg_r with (IZR (2^zz (la i))); [|lra]. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. unfold Num.un. rewrite <- !mult_IZR,<- !Z.pow_add_r by lia. do 2 f_equal. lia. } rewrite Eq in h.
 assert (F: forall k, Rabs (f k)*un<=Rabs (IZR (zz (bm (B k))))+IZR (zz (be (B k)))). { intro k. destruct (H k) as [K _]. rewrite <- (Rabs_right un) at 1 by lra. rewrite <- Rabs_mult. replace (f k*un) with (IZR (zz (bm (B k)))+(f k*un-IZR (zz (bm (B k))))) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. }
 set (W := un*IZR (2^zz kc)) in *. assert (W0: 0<W) by (apply Rmult_lt_0_compat; auto). apply Rmult_le_reg_r with W; auto. rewrite <- (Rabs_right W) at 1 by lra. rewrite <- Rabs_mult. unfold s3,Cr,W.
 replace ((IZR (zz (c i I1))/IZR (2^zz kc)*f I1+IZR (zz (c i I2))/IZR (2^zz kc)*f I2+IZR (zz (c i I3))/IZR (2^zz kc)*f I3)*(un*IZR (2^zz kc))) with (IZR (zz (c i I1))*(f I1*un)+IZR (zz (c i I2))*(f I2*un)+IZR (zz (c i I3))*(f I3*un)) by (field; lra).
 eapply Rle_trans; [apply Rabs_triang|]. eapply Rle_trans; [apply Rplus_le_compat_r,Rabs_triang|]. rewrite !Rabs_mult,!(Rabs_right un) by lra.
 pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (IZR (zz (c i I1)))) (F I1)). pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (IZR (zz (c i I2)))) (F I2)). pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (IZR (zz (c i I3)))) (F I3)). fold W. lra. Qed.
End Boite.
End Mat.
(* energie de l'etat initial, a un facteur positif pres *)
Definition enR mu (y:etat) := 2*(y A2 CV*y A2 CV)+2*mu*(y A3 CV*y A3 CV)+2*mu*(y A1 CV*y A1 CV)-(2*(4+2*mu)*y A2 CG+(4+2*mu)*(2*mu)*y A3 CG+(4+2*mu)*(2*mu)*y A1 CG).
Lemma enB_ok P Sc m3b mu y st : (zz Sc = zz P-24)%Z -> (40<=zz P)%Z -> IZR (zz m3b) = 2*mu -> dans P Sc y st -> inb P Sc (enR mu y) (enB P Sc m3b st).
Proof. intros HS HP E H. unfold enR,enB. cbv zeta. apply moins_ok; auto; eapply comb0; auto; try (apply mul_ok; auto; apply H); try apply H; try (bz; lia).
 bz. rewrite E. change (2^0)%Z with 1%Z. field.
 rewrite !BigZ.spec_mul,!BigZ.spec_add. bz. rewrite !mult_IZR,!plus_IZR,E. field. Qed.
