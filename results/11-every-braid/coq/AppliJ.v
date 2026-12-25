(* Un vol accepte, avec rotation d'ensemble : pour chaque moment j permis, une contraction dont les points fixes sont des vols. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Unic6 Appli6 EtatJ CodeJ DepartJ LienJ.
Import ListNotations. Open Scope R_scope.
Definition passej (tm j:R) (k:nat) (w w':v4) (T:R) (y:etat) := 0<w K1 /\ 0<w K2 /\ 0<gaj w j /\ tm<=T /\ 0<T /\ arc 1 T (SJ w j) y [3%nat;k] /\ bon y /\ 0<daire y /\ forall i, arr k y i = cib w' i.
Section L.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation un := (un P).
Variable cz:pa->pa->BigZ.t. Hypothesis Hcz : forall p q, IZR (zz (cz p q)) = cr 1 p q.
Variables iM iD : nat.
Variables (N0:nat) (n10 m90 d60:BigZ.t). Hypotheses (Hn0:zz n10 = (3*Z.of_nat (S N0))%Z)(H90:zz m90 = (9^Z.of_nat (S N0))%Z)(H60:zz d60 = (6*Z.of_nat (S N0))%Z).
Variables (N:nat) (n1 m9 d6:BigZ.t). Hypotheses (Hn:zz n1 = (3*Z.of_nat (S N))%Z)(H9:zz m9 = (9^Z.of_nat (S N))%Z)(H6:zz d6 = (6*Z.of_nat (S N))%Z).
Variables (A A':pos) (V:vol6) (kc L kb:BigZ.t).
Definition YJ (j:R) (z:v4) (t:R) : etat := F0J P A V j z (s0R P V+t*sg6 V).
Definition TJ (t:R) : R := T0J V+hfJ V*(s0R P V+t*sg6 V).
Definition ResJ (j:R) (z z':v4) (t:R) (i:i5) : R := arr (v_k V) (YJ j z t) i-cib (carte P A' z') i.
Definition NJ (j:R) (z z':v4) (t:R) (i:i5) : R := own z z' t i-s5 (fun l => IZR (zz (v_C V i l))/IZR (2^zz kc)*ResJ j z z' t l).
Variables (jm:R)(jB:bo)(sig:bool). Hypothesis Hj : inb jm jB.
Theorem lien_thmj : lienj_ok P Sc cz iM iD N0 n10 m90 d60 N n1 m9 d6 jB A A' V sig kc L kb = true -> 0<hr (fst (v_h0 V)) (snd (v_h0 V)) /\ contr (NJ jm) /\
 (forall z z' t, bx z -> bx z' -> Rabs t<=1 -> (forall i, NJ jm z z' t i = own z z' t i) -> passej (hr (fst (v_h0 V)) (snd (v_h0 V))) jm (v_k V) (carte P A z) (carte P A' z') (TJ t) (YJ jm z t)) /\
 (forall z t, bx z -> Rabs t<=1 -> exists f e, 0<e /\ sol 1 f (-e) (TJ t+e) /\ f 0 = SJ (carte P A z) jm /\ f (TJ t) = YJ jm z t) /\
 (forall z t, bx z -> Rabs t<=1 -> bons_signes (v_k V) sig (YJ jm z t)) /\
 (forall z t, bx z -> Rabs t<=1 -> 0<TJ t /\ sainj (carte P A z) jm).
Proof. unfold lienj_ok. destruct (vol_calcj P Sc cz iM iD N0 n10 m90 d60 N n1 m9 d6 jB A A' V sig) as [[[r0 M] Ms]|] eqn:E; [|discriminate]. rewrite !andb_true_iff. intros [[HC HI] [[[[[k1 k2] k3] k4] k5] k6]].
 destruct (vol_okj P Sc HS HP cz Hcz iM iD N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 A A' V jm jB sig Hj r0 M Ms E) as [EA0 [LS0 [F [T0 [hf [EF [ET0 [Ehf [hf0 [Tm [T00 [C0 [CX [CS [CA [CE CG]]]]]]]]]]]]]]]].
 apply leb_le in k1,k2,k3,k6. change (zz 0%bigZ) with 0%Z in *. assert (EA: forall j, (0<=zz (ep A j)<=zz L)%Z). { intro j. split; auto. pose proof (et4_ok _ k4 j) as q. now apply leb_le in q. }
 assert (EA': forall j, (0<=zz (ep A' j)<=zz L)%Z). { intro j. pose proof (et4_ok _ k5 j) as q. rewrite andb_true_iff in q. destruct q as [q1 q2]. apply leb_le in q1,q2. auto. }
 set (cR := fun i k => IZR (zz (v_C V i k))/IZR (2^zz kc)). set (k := v_k V) in *. set (sg := sg6 V) in *. set (s0 := s0R P V) in *.
 set (res := fun z z' t i => arr k (F z (s0+t*sg)) i-cib (carte P A' z') i). set (Nw := fun z z' t i => own z z' t i-s5 (fun j => cR i j*res z z' t j)).
 pose proof (un0 P HP) as U. pose proof (p2z _ k1) as Kp. assert (u0: 0<IZR (2^(zz P+zz kc+zz L))) by (apply p2z; lia).
 (* ecart de N entre deux points *)
 assert (LIP: forall z z' t u u' s de, bx z -> bx z' -> Rabs t<=1 -> bx u -> bx u' -> Rabs s<=1 -> 0<=de -> (forall j, Rabs (z j-u j)<=de) -> (forall j, Rabs (z' j-u' j)<=de) -> Rabs (t-s)<=de -> forall i, Rabs (Nw z z' t i-Nw u u' s i)*IZR (2^(zz P+zz kc+zz L))<=IZR (zz (ligne P A A' V kc L M Ms i))*de).
 { intros z z' t u u' s de Hz Hz' Ht Hu Hu' Hs d0 D1 D2 D3 i. destruct (CX z u t Hz Hu Ht) as [T [HT ET]]. destruct (CS u t s Hu Ht Hs) as [Ts [HTs ETs]].
   pose proof (ligne_ok P Sc HP A A' V kc L k1 LS0 k6 EA EA' M Ms i T Ts (fun j => z j-u j) (fun j => z' j-u' j) (t-s) de HT HTs d0 D1 D2 D3) as Q.
   match type of Q with Rabs ?x*_<=_ => replace (Nw z z' t i-Nw u u' s i) with x; [exact Q|] end.
   assert (R1: forall j, res z z' t j-res u u' s j = s4 (fun l => T l j*(ta (ep A) l*(z l-u l)))+Ts j*(sg*(t-s))-s4 (fun l => IZR (zz (rg A' j l))/un*(ta (ep A') l*(z' l-u' l)))).
   { intro j. unfold res. specialize (ET j). specialize (ETs j). assert (CB: cib (carte P A' z') j-cib (carte P A' u') j = s4 (fun l => IZR (zz (rg A' j l))/un*(ta (ep A') l*(z' l-u' l)))). { destruct j; cbn [cib rg]; try apply carte_diff. unfold s4. change (zz 0%bigZ) with 0%Z. field. lra. } lra. }
   transitivity (own z z' t i-own u u' s i-s5 (fun j => cR i j*(res z z' t j-res u u' s j))); [|unfold Nw,s5; ring]. unfold s5. rewrite !R1. fold (cR i F1) (cR i F2) (cR i F3) (cR i F4) (cR i F5). unfold s4.
   destruct i; cbn [own dx dy d5]; change (zz 0%bigZ) with 0%Z; change (zz 1%bigZ) with 1%Z; fold sg; ring. }
 assert (CL: forall i, IZR (zz (ligne P A A' V kc L M Ms i))<=63/64*IZR (2^(zz P+zz kc+zz L)) /\ IZR (zz (ligne P A A' V kc L M Ms i))+IZR (zz (dev6 (v_C V i) 0 r0))*IZR (2^zz L)<=IZR (2^(zz P+zz kc+zz L))).
 { intro i. pose proof (et5_ok _ HC i) as q. cbv beta zeta in q. rewrite andb_true_iff in q. destruct q as [q1 q2]. apply leb_le in q1,q2. assert (L0: (0<=zz L)%Z) by (destruct (EA K1); lia).
   rewrite !BigZ.spec_mul,shl in q1 by (rewrite !BigZ.spec_add; lia). rewrite BigZ.spec_add,!shl in q2 by (rewrite ?BigZ.spec_add; lia). change (zz 1%bigZ) with 1%Z in *. change (zz 64%bigZ) with 64%Z in *. change (zz 63%bigZ) with 63%Z in *. rewrite Z.mul_1_l,!BigZ.spec_add in *.
   apply IZR_le in q1,q2. rewrite !mult_IZR in q1. rewrite plus_IZR,mult_IZR in q2. split; lra. }
 assert (CN: contr Nw). {
 constructor.
   - intros z z' t u u' s de Hz Hz' Ht Hu Hu' Hs d0 D1 D2 D3 i. pose proof (LIP z z' t u u' s de Hz Hz' Ht Hu Hu' Hs d0 D1 D2 D3 i) as Q. destruct (CL i) as [c1 _]. apply Rmult_le_reg_r with (IZR (2^(zz P+zz kc+zz L))); auto. eapply Rle_trans; [exact Q|]. replace (63/64*de*IZR (2^(zz P+zz kc+zz L))) with (63/64*IZR (2^(zz P+zz kc+zz L))*de) by ring. now apply Rmult_le_compat_r.
   - intros z z' t Hz Hz' Ht i. assert (z0: Rabs 0<=1) by (rewrite Rabs_R0; lra). pose proof (LIP z z' t o4 o4 0 1 Hz Hz' Ht bx0 bx0 z0 Rle_0_1 ltac:(intro; unfold o4; rewrite Rminus_0_r; apply Hz) ltac:(intro; unfold o4; rewrite Rminus_0_r; apply Hz') ltac:(rewrite Rminus_0_r; exact Ht) i) as Q. destruct (CL i) as [_ c2].
     assert (R0: forall j, inb (res o4 o4 0 j) (r0 j)). { intro j. unfold res. rewrite Rmult_0_l,Rplus_0_r. replace (cib (carte P A' o4) j) with (cF P A' j). apply C0. destruct j; cbn [cib cF]; rewrite ?carte_o; reflexivity. }
     pose proof (dev6_ok P Sc HP kc k1 (v_C V i) 0 0 0%bigZ (res o4 o4 0) r0 R0 (Z.le_refl 0) eq_refl) as D. rewrite Z.add_0_r in D. change (IZR (2^0)) with 1 in D. rewrite Rinv_1,Rmult_1_r in D.
     assert (N00: Nw o4 o4 0 i = 0-s5 (fun j => cR i j*res o4 o4 0 j)). { unfold Nw. f_equal. destruct i; reflexivity. } fold (cR i) in D. change (Rabs (0-s5 (fun j => cR i j*res o4 o4 0 j))*IZR (2^(zz P+zz kc))<=IZR (zz (dev6 (v_C V i) 0 r0))) in D. rewrite <- N00 in D.
     assert (L0: (0<=zz L)%Z) by (destruct (EA K1); lia). pose proof (p2z _ L0) as pl. assert (EU: IZR (2^(zz P+zz kc+zz L)) = IZR (2^(zz P+zz kc))*IZR (2^zz L)) by (apply p2a; lia). apply (Rmult_le_compat_r (IZR (2^zz L))) in D; [|lra]. rewrite Rmult_assoc,<- EU in D.
     apply Rmult_le_reg_r with (IZR (2^(zz P+zz kc+zz L))); auto. rewrite Rmult_1_l. replace (Nw z z' t i) with ((Nw z z' t i-Nw o4 o4 0 i)+Nw o4 o4 0 i) by ring. eapply Rle_trans. apply Rmult_le_compat_r. lra. apply Rabs_triang. rewrite Rmult_plus_distr_r. lra. }
 assert (EN: NJ jm = Nw). { apply functional_extensionality; intro z. apply functional_extensionality; intro z'. apply functional_extensionality; intro t. apply functional_extensionality; intro i. unfold NJ,ResJ,YJ,Nw,res. fold s0 sg k. unfold s5. rewrite !EF. reflexivity. }
 split. apply Tm. split. now rewrite EN. split; [|split; [|split]].
 - intros z z' t Hz Hz' Ht. rewrite EN. intro Fx. assert (R0: forall i, res z z' t i = 0). { apply (inv_ok V kc kb k1 k2 HI (res z z' t)). intro i. pose proof (Fx i) as q. unfold Nw in q. change (s5 (fun j => cR i j*res z z' t j) = 0). lra. }
   destruct (CA z t Hz Ht) as [s0p [w1 [w2 [g0 [By Ar]]]]]. pose proof (R0 F5) as A0. unfold res in A0. cbn [arr cib] in A0. rewrite Rminus_0_r in A0. destruct (Ar A0) as [a1 a2]. assert (0<hf*(s0+t*sg)) by now apply Rmult_lt_0_compat.
   split; auto. split; auto. split; auto. unfold TJ,YJ. fold s0 sg. rewrite <- ET0,<- Ehf,<- EF. split. lra. split. lra. split; auto. split; auto. split; auto. intro i. pose proof (R0 i) as q. unfold res in q. lra.
 - intros z t Hz Ht. destruct (CE z t Hz Ht) as [f [e [e0 [Sf [f0 fT]]]]]. exists f,e. unfold TJ,YJ. fold s0 sg. rewrite <- ET0,<- Ehf,<- EF. auto.
 - intros z t Hz Ht. unfold YJ. fold s0 sg. rewrite <- EF. now apply CG.
 - intros z t Hz Ht. destruct (CA z t Hz Ht) as [s0p [w1 [w2 [g0 _]]]]. unfold TJ. fold s0 sg. rewrite <- ET0,<- Ehf. assert (0<hf*(s0+t*sg)) by now apply Rmult_lt_0_compat. split. lra. split; auto. Qed.
End L.
