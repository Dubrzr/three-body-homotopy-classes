(* Resultat IX : du calcul accepte aux maillons et a leur reciproque, cartes symetriques, carte renversee, choix fini. Enonces generaux, sans aucune donnee. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Sym Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9.
Import ListNotations. Open Scope R_scope.
Lemma czS_ok p q : IZR (zz (czS p q)) = cr 1 p q.
Proof. destruct p,q; cbn [czS]; match goal with |- IZR (zz ?x) = _ => let v := eval vm_compute in (zz x) in change (zz x) with v end; unfold cr; lra. Qed.
Section V.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Variables iM iD : nat.
Variables (N0:nat) (n10 m90 d60:BigZ.t). Hypotheses (Hn0:zz n10 = (3*Z.of_nat (S N0))%Z)(H90:zz m90 = (9^Z.of_nat (S N0))%Z)(H60:zz d60 = (6*Z.of_nat (S N0))%Z).
Variables (N:nat) (n1 m9 d6:BigZ.t). Hypotheses (Hn:zz n1 = (3*Z.of_nat (S N))%Z)(H9:zz m9 = (9^Z.of_nat (S N))%Z)(H6:zz d6 = (6*Z.of_nat (S N))%Z).
Lemma passe_moins tm tm' k w w' T : tm'<=tm -> passe tm k w w' T -> passe tm' k w w' T.
Proof. intros H [a [b [c [y [d [e f]]]]]]. split; auto. split; auto. split; auto. exists y. split. lra. split; auto. Qed.
Theorem vers_maillon tm A A' V kc L kb : lien_ok P Sc czS iM iD N0 n10 m90 d60 N n1 m9 d6 A A' V kc L kb = true -> lt2 (v_k V) -> tm<=hr (fst (v_h0 V)) (snd (v_h0 V)) ->
 exists x:(v4->v4->R->i5->R)*(R->R), maillon tm (v_k V) (carte P A) (carte P A') (fst x) (snd x) /\ retourne tm (v_k V) (carte P A) (carte P A') (fst x) (snd x).
Proof. intros H Hk Ht. destruct (lien_thm P Sc HS HP czS czS_ok iM iD N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 A A' V kc L kb H) as [h0 [Nw [TT [C [F G]]]]].
 exists (Nw,TT). split.
 - split; [exact C|]. intros z z' t Hz Hz' Hs E. apply passe_vol; auto. eapply passe_moins; [exact Ht|]. now apply F.
 - intros z z' t Hz Hz' Hs [_ [_ [S2 [_ [T2 [f [d [c [s [d0 [S [E0 [cs [ET _]]]]]]]]]]]]]]. cbn [fst snd] in *. apply (G z z' t f d); auto. intro i. rewrite ET. apply arr_vol; auto; apply S2. Qed.
End V.
(* hr a b en nombre reel, comparaison calculable *)
Definition assez (m:Z) (V:vol6) : bool := let (a,b) := v_h0 V in (0<=?zz b)%Z && (2^zz b<=?zz a*2^m)%Z.
Lemma assez_ok m V : (0<=m)%Z -> assez m V = true -> /IZR (2^m)<=hr (fst (v_h0 V)) (snd (v_h0 V)).
Proof. intros Hm. unfold assez. destruct (v_h0 V) as [a b]. rewrite andb_true_iff. intros [H1 H2]. apply Z.leb_le in H1,H2. cbn [fst snd]. unfold hr. assert (0<IZR (2^m)) by (apply IZR_lt,Z.pow_pos_nonneg; lia). assert (0<IZR (2^zz b)) by (apply IZR_lt,Z.pow_pos_nonneg; lia).
 apply IZR_le in H2. rewrite mult_IZR in H2. apply Rmult_le_reg_r with (IZR (2^m)); auto. rewrite Rinv_l by lra. apply Rmult_le_reg_r with (IZR (2^zz b)); auto. replace (IZR (zz a)/IZR (2^zz b)*IZR (2^m)*IZR (2^zz b)) with (IZR (zz a)*IZR (2^m)) by (field; lra). lra. Qed.
(* une position symetrique : sa carte commute avec la symetrie *)
Definition sym6 (A:pos) : bool := let c := fun i => zz (ce A i) in let r := fun i j => zz (re A i j) in let e := fun i => zz (ep A i) in
 (c K1=?c K2)%Z && (c K3=?-c K4)%Z && (e K1=?e K3)%Z && (e K2=?e K4)%Z &&
 (r K1 K1=?r K2 K3)%Z && (r K2 K1=?r K1 K3)%Z && (r K3 K1=?-r K4 K3)%Z && (r K4 K1=?-r K3 K3)%Z &&
 (r K1 K2=?r K2 K4)%Z && (r K2 K2=?r K1 K4)%Z && (r K3 K2=?-r K4 K4)%Z && (r K4 K2=?-r K3 K4)%Z.
Lemma sym6_ok P A : sym6 A = true -> rC (carte P A) = carte P A.
Proof. unfold sym6. rewrite !andb_true_iff,!Z.eqb_eq. intros [[[[[[[[[[[c1 c2] e1] e2] r1] r2] r3] r4] r5] r6] r7] r8].
 assert (t1: ta (ep A) K1 = ta (ep A) K3) by (unfold ta; now rewrite e1). assert (t2: ta (ep A) K2 = ta (ep A) K4) by (unfold ta; now rewrite e2).
 apply functional_extensionality; intro z. apply functional_extensionality. unfold rC,carte,s4. intros [| | |]; unfold RR,sw; rewrite ?t1,?t2,?c1,?c2,?r1,?r2,?r3,?r4,?r5,?r6,?r7,?r8,?opp_IZR; unfold Rdiv; ring. Qed.
(* la carte de B est la carte renversee de celle de A *)
Definition mir6 (A B:pos) : bool := let c := fun i => zz (ce A i) in let r := fun i j => zz (re A i j) in let e := fun i => zz (ep A i) in let c' := fun i => zz (ce B i) in let r' := fun i j => zz (re B i j) in let e' := fun i => zz (ep B i) in
 (c' K1=?c K2)%Z && (c' K2=?c K1)%Z && (c' K3=?-c K4)%Z && (c' K4=?-c K3)%Z && (e' K1=?e K3)%Z && (e' K2=?e K4)%Z && (e' K3=?e K1)%Z && (e' K4=?e K2)%Z &&
 (r' K1 K1=?r K2 K3)%Z && (r' K1 K2=?r K2 K4)%Z && (r' K1 K3=?r K2 K1)%Z && (r' K1 K4=?r K2 K2)%Z && (r' K2 K1=?r K1 K3)%Z && (r' K2 K2=?r K1 K4)%Z && (r' K2 K3=?r K1 K1)%Z && (r' K2 K4=?r K1 K2)%Z &&
 (r' K3 K1=?-r K4 K3)%Z && (r' K3 K2=?-r K4 K4)%Z && (r' K3 K3=?-r K4 K1)%Z && (r' K3 K4=?-r K4 K2)%Z && (r' K4 K1=?-r K3 K3)%Z && (r' K4 K2=?-r K3 K4)%Z && (r' K4 K3=?-r K3 K1)%Z && (r' K4 K4=?-r K3 K2)%Z.
Lemma mir6_ok P A B : mir6 A B = true -> carte P B = rC (carte P A).
Proof. unfold mir6. rewrite !andb_true_iff,!Z.eqb_eq. intros [[[[[[[[[[[[[[[[[[[[[[[c1 c2] c3] c4] e1] e2] e3] e4] r1] r2] r3] r4] r5] r6] r7] r8] r9] r10] r11] r12] r13] r14] r15] r16].
 assert (t1: ta (ep B) K1 = ta (ep A) K3) by (unfold ta; now rewrite e1). assert (t2: ta (ep B) K2 = ta (ep A) K4) by (unfold ta; now rewrite e2). assert (t3: ta (ep B) K3 = ta (ep A) K1) by (unfold ta; now rewrite e3). assert (t4: ta (ep B) K4 = ta (ep A) K2) by (unfold ta; now rewrite e4).
 apply functional_extensionality; intro z. apply functional_extensionality. unfold rC,carte,s4. intros [| | |]; unfold RR,sw; rewrite ?t1,?t2,?t3,?t4,?c1,?c2,?c3,?c4,?r1,?r2,?r3,?r4,?r5,?r6,?r7,?r8,?r9,?r10,?r11,?r12,?r13,?r14,?r15,?r16,?opp_IZR; unfold Rdiv; ring. Qed.
Lemma choix_fini (X:Type) (x0:X) (R:nat->X->Prop) n : (forall i, (i<n)%nat -> exists x, R i x) -> exists f, forall i, (i<n)%nat -> R i (f i).
Proof. induction n as [|n IH]; intro H. exists (fun _ => x0). intros; lia. destruct (IH ltac:(intros; apply H; lia)) as [f F]. destruct (H n ltac:(lia)) as [x Hx].
 exists (fun i => if Nat.eqb i n then x else f i). intros i Hi. destruct (Nat.eqb i n) eqn:E. apply Nat.eqb_eq in E. now subst. apply Nat.eqb_neq in E. apply F. lia. Qed.
