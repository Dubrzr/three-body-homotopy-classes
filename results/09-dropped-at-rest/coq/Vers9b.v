(* Resultat IX, suite : comme vers_maillon de Vers9.v, avec une borne sur la duree des vols ; minoration des coordonnees K1, K2 (inverses des distances) sur une boite. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Sym Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9 Vers9 Appli9.
Import ListNotations. Open Scope R_scope.
Section V.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Variables iM iD : nat.
Variables (N0:nat) (n10 m90 d60:BigZ.t). Hypotheses (Hn0:zz n10 = (3*Z.of_nat (S N0))%Z)(H90:zz m90 = (9^Z.of_nat (S N0))%Z)(H60:zz d60 = (6*Z.of_nat (S N0))%Z).
Variables (N:nat) (n1 m9 d6:BigZ.t). Hypotheses (Hn:zz n1 = (3*Z.of_nat (S N))%Z)(H9:zz m9 = (9^Z.of_nat (S N))%Z)(H6:zz d6 = (6*Z.of_nat (S N))%Z).
Theorem vers_maillon_b tm A A' V kc L kb : lien_ok P Sc czS iM iD N0 n10 m90 d60 N n1 m9 d6 A A' V kc L kb = true -> lt2 (v_k V) -> tm<=hr (fst (v_h0 V)) (snd (v_h0 V)) ->
 exists x:(v4->v4->R->i5->R)*(R->R), maillon tm (v_k V) (carte P A) (carte P A') (fst x) (snd x) /\ retourne tm (v_k V) (carte P A) (carte P A') (fst x) (snd x) /\ exists B, forall t, Rabs t<=1 -> snd x t<=B.
Proof. intros H Hk Ht. destruct (lien_aff P Sc HS HP czS czS_ok iM iD N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 A A' V kc L kb H) as [h0 [Nw [TT [C [F [G [a [b AF]]]]]]]].
 exists (Nw,TT). split; [|split].
 - split; [exact C|]. intros z z' t Hz Hz' Hs E. apply passe_vol; auto. eapply passe_moins; [exact Ht|]. now apply F.
 - intros z z' t Hz Hz' Hs [_ [_ [S2 [_ [T2 [f [d [c [s [d0 [S [E0 [cs [ET _]]]]]]]]]]]]]]. cbn [fst snd] in *. apply (G z z' t f d); auto. intro i. rewrite ET. apply arr_vol; auto; apply S2.
 - exists (a+Rabs b). intros t H1. cbn [snd]. rewrite AF. assert (b*t<=Rabs b). { eapply Rle_trans. apply Rle_abs. rewrite Rabs_mult. pose proof (Rabs_pos b). pose proof (Rabs_pos t). nra. } lra. Qed.
End V.
(* minoration de w K1 et w K2 sur toute la boite, par un calcul exact *)
Definition bas1 (P m:Z) (A:pos) (i:i4) : bool := let e := fun j => zz (ep A j) in let r := fun j => (Z.abs (zz (re A i j))*2^(64-e j))%Z in
 (0<=?e K1)%Z && (e K1<=?64)%Z && (0<=?e K2)%Z && (e K2<=?64)%Z && (0<=?e K3)%Z && (e K3<=?64)%Z && (0<=?e K4)%Z && (e K4<=?64)%Z && (2^(P+64)<=?2^m*(zz (ce A i)*2^64-(r K1+r K2+r K3+r K4)))%Z.
Definition bas (P m:Z) (A:pos) := bas1 P m A K1 && bas1 P m A K2.
Lemma bas1_ok P m A i z : (0<=zz P)%Z -> (0<=m)%Z -> bas1 (zz P) m A i = true -> bx z -> /IZR (2^m)<=carte P A z i.
Proof. intros HP Hm. unfold bas1. rewrite !andb_true_iff. intros [[[[[[[[a1 b1] a2] b2] a3] b3] a4] b4] H] Hz. apply Z.leb_le in a1,b1,a2,b2,a3,b3,a4,b4,H.
 assert (p: forall n, (0<=n)%Z -> 0<IZR (2^n)) by (intros; apply IZR_lt,Z.pow_pos_nonneg; lia).
 assert (T: forall j, (0<=zz (ep A j)<=64)%Z -> Rabs (IZR (zz (re A i j))/un P*(ta (ep A) j*z j))*(un P*IZR (2^64))<=IZR (Z.abs (zz (re A i j))*2^(64-zz (ep A j)))).
 { intros j Hj. pose proof (p (zz (ep A j)) ltac:(lia)) as q1. pose proof (p (64-zz (ep A j))%Z ltac:(lia)) as q2. assert (q3: 0<un P) by (apply p; exact HP). unfold ta. rewrite mult_IZR,abs_IZR.
   replace (2^64)%Z with (2^(zz (ep A j))*2^(64-zz (ep A j)))%Z by (rewrite <- Z.pow_add_r by lia; f_equal; lia). rewrite mult_IZR. unfold Rdiv. rewrite !Rabs_mult,!Rabs_inv,(Rabs_right (un P)),(Rabs_right (IZR (2^zz (ep A j)))) by lra.
   replace (Rabs (IZR (zz (re A i j)))*/un P*(/IZR (2^zz (ep A j))*Rabs (z j))*(un P*(IZR (2^zz (ep A j))*IZR (2^(64-zz (ep A j)))))) with (Rabs (IZR (zz (re A i j)))*IZR (2^(64-zz (ep A j)))*Rabs (z j)) by (field; lra).
   pose proof (Hz j). pose proof (Rabs_pos (IZR (zz (re A i j)))). assert (0<=Rabs (IZR (zz (re A i j)))*IZR (2^(64-zz (ep A j)))) by (apply Rmult_le_pos; lra). pose proof (Rabs_pos (z j)). nra. }
 pose proof (T K1 ltac:(lia)) as t1. pose proof (T K2 ltac:(lia)) as t2. pose proof (T K3 ltac:(lia)) as t3. pose proof (T K4 ltac:(lia)) as t4. clear T.
 assert (q3: 0<un P) by (apply p; exact HP). pose proof (p 64%Z ltac:(lia)) as q4. pose proof (p m Hm) as q5. apply IZR_le in H. rewrite Z.pow_add_r in H by lia. rewrite !mult_IZR,minus_IZR,!plus_IZR,mult_IZR in H.
 set (x1 := IZR (zz (re A i K1))/un P*(ta (ep A) K1*z K1)) in *. set (x2 := IZR (zz (re A i K2))/un P*(ta (ep A) K2*z K2)) in *. set (x3 := IZR (zz (re A i K3))/un P*(ta (ep A) K3*z K3)) in *. set (x4 := IZR (zz (re A i K4))/un P*(ta (ep A) K4*z K4)) in *.
 unfold carte,s4. fold x1 x2 x3 x4. change (IZR (2^zz P)) with (un P) in H.
 set (k := un P*IZR (2^64)) in *. assert (k0: 0<k) by (unfold k; now apply Rmult_lt_0_compat).
 assert (g: forall x y, Rabs x*k<=y -> -y<=x*k) by (intros x y Hx; pose proof (Rle_abs (-x)) as h; rewrite Rabs_Ropp in h; apply (Rmult_le_compat_r k) in h; lra). apply g in t1,t2,t3,t4.
 apply Rmult_le_reg_r with (IZR (2^m)*k). now apply Rmult_lt_0_compat. replace (/IZR (2^m)*(IZR (2^m)*k)) with k by (field; lra).
 replace ((IZR (zz (ce A i))/un P+(x1+x2+x3+x4))*(IZR (2^m)*k)) with (IZR (2^m)*(IZR (zz (ce A i))*IZR (2^64)+(x1*k+x2*k+x3*k+x4*k))) by (unfold k; field; lra).
 eapply Rle_trans; [exact H|]. apply Rmult_le_compat_l; lra. Qed.
