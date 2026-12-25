(* Suites de contractions indexees par Z : existence, unicite, dependance, et proximite de deux suites qui coincident longtemps. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Bouts Sym Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6.
Import ListNotations. Open Scope R_scope.
Notation nx := (fun l => l+1)%Z. Notation pv := (fun l => l-1)%Z.
Lemma npz l : (l-1+1 = l)%Z. Proof. lia. Qed. Lemma pnz l : (l+1-1 = l)%Z. Proof. lia. Qed.
Section Ch.
Variable NN:Z->v4->v4->R->i5->R. Hypothesis HC : forall p, contr (NN p).
Notation TXz := (TX Z nx pv NN). Notation Sol := (solch Z nx NN).
Lemma TX1z u : bo1 _ u -> bo1 _ (TXz u). Proof. intros H [p i]. unfold TX. destruct i; apply HC; auto using ZZ_bx; apply H. Qed.
Lemma TX2z u v de : bo1 _ u -> bo1 _ v -> 0<=de -> (forall i, Rabs (u i-v i)<=de) -> forall i, Rabs (TXz u i-TXz v i)<=63/64*de.
Proof. intros Hu Hv d0 H [p i]. unfold TX. destruct i; apply HC; auto using ZZ_bx; try apply Hu; try apply Hv; try (intros [| | |]; unfold ZZ; apply H); apply H. Qed.
Theorem chainej : exists z s, Sol z s.
Proof. destruct (fixe _ TXz TX1z TX2z) as [u [B F]]. exists (ZZ Z u),(fun p => u (p,F5)). constructor. intro p; now apply ZZ_bx. intro p; apply B.
 intros p i. pose proof (F (p,i)) as f1. pose proof (F ((p+1)%Z,i)) as f2. unfold TX in f1,f2. rewrite pnz in f2. destruct i; cbn [own]; auto. Qed.
Lemma sol_fixj z s : Sol z s -> bo1 _ (co6 Z z s) /\ forall q, TXz (co6 Z z s) q = co6 Z z s q.
Proof. exact (solch_fix Z nx pv npz NN z s). Qed.
End Ch.
Lemma limite_64 (a eta:R) : 0<=eta -> (forall n, a<=2*(63/64)^n+64*eta) -> a<=64*eta.
Proof. intros H K. destruct (Rle_dec a (64*eta)) as [|N]; auto. exfalso. destruct (petit ((a-64*eta)*32) ltac:(lra)) as [n Hn]. pose proof (K n). lra. Qed.
Theorem ecart A B z s z' s' eta : (forall p, contr (B p)) -> solch Z nx A z s -> solch Z nx B z' s' -> 0<=eta -> (forall p i, Rabs (B p (z p) (z (p+1)%Z) (s p) i-A p (z p) (z (p+1)%Z) (s p) i)<=eta) -> forall q, Rabs (co6 Z z' s' q-co6 Z z s q)<=64*eta.
Proof. intros CB HA HB e0 D q. pose proof (sol_fixj A z s HA) as [bA fA]. pose proof (sol_fixj B z' s' HB) as [bB fB]. set (u := co6 Z z s) in *. set (u' := co6 Z z' s') in *.
 assert (DT: forall q, Rabs (TX Z nx pv B u q-TX Z nx pv A u q)<=eta). { intros [p i]. unfold TX,u. rewrite !ZZ_co. pose proof (D p i) as d1. pose proof (D (p-1)%Z i) as d2. rewrite npz in d2. destruct i; cbn [co6]; auto. }
 assert (I: forall n q, Rabs (u' q-u q)<=2*(63/64)^n+64*eta).
 { induction n as [|n IH]; intro r. - pose proof (bA r) as a. pose proof (bB r) as b. apply Rabs_le_between in a,b. rewrite pow_O. apply Rabs_le. lra.
   - rewrite <- (fB r),<- (fA r). replace (TX Z nx pv B u' r-TX Z nx pv A u r) with ((TX Z nx pv B u' r-TX Z nx pv B u r)+(TX Z nx pv B u r-TX Z nx pv A u r)) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (DT r).
     assert (p0: 0<(63/64)^n) by (apply pow_lt; lra). pose proof (TX2z B CB u' u (2*(63/64)^n+64*eta) bB bA ltac:(lra) IH r) as q1. cbn [pow]. lra. }
 apply limite_64; auto. Qed.
Theorem ombre d : forall (A B:Z->v4->v4->R->i5->R) z s z' s' sh a, (forall p, contr (A p)) -> solch Z nx A z s -> solch Z nx B z' s' -> (forall p, (Z.abs (p-a)<=Z.of_nat d)%Z -> B (p+sh)%Z = A p) -> forall i, Rabs (co6 Z z' s' ((a+sh)%Z,i)-co6 Z z s (a,i))<=2*(63/64)^d.
Proof. induction d as [|d IH]; intros A B z s z' s' sh a CA HA HB E i.
 - pose proof (proj1 (sol_fixj A z s HA) (a,i)) as x. pose proof (proj1 (sol_fixj B z' s' HB) ((a+sh)%Z,i)) as y. apply Rabs_le_between in x,y. rewrite pow_O. apply Rabs_le. lra.
 - assert (p0: 0<=2*(63/64)^d) by (assert (0<(63/64)^d) by (apply pow_lt; lra); lra).
   assert (V: forall b, (Z.abs (b-a)<=1)%Z -> (forall j, Rabs (z' (b+sh)%Z j-z b j)<=2*(63/64)^d) /\ Rabs (s' (b+sh)%Z-s b)<=2*(63/64)^d).
   { intros b Hb. assert (K: forall i, Rabs (co6 Z z' s' ((b+sh)%Z,i)-co6 Z z s (b,i))<=2*(63/64)^d) by (apply (IH A B z s z' s' sh b CA HA HB); intros p Hp; apply E; lia). split. intros [| | |]; [exact (K F1)|exact (K F2)|exact (K F3)|exact (K F4)]. exact (K F5). }
   destruct HA as [a1 a2 a3]. destruct HB as [b1 b2 b3].
   assert (X: forall b, (b = a \/ b = (a-1)%Z) -> forall i, Rabs (own (z' (b+sh)%Z) (z' (b+sh+1)%Z) (s' (b+sh)%Z) i-own (z b) (z (b+1)%Z) (s b) i)<=63/64*(2*(63/64)^d)).
   { intros b Hb k. rewrite <- a3,<- b3. rewrite (E b) by lia. destruct (V b ltac:(lia)) as [v1 v2]. destruct (V (b+1)%Z ltac:(lia)) as [v3 _]. replace (b+1+sh)%Z with (b+sh+1)%Z in v3 by lia. apply (CA b); auto. }
   replace (2*(63/64)^S d) with (63/64*(2*(63/64)^d)) by (rewrite <- tech_pow_Rmult; ring). destruct i; cbn [co6].
   + exact (X a (or_introl eq_refl) F1). + exact (X a (or_introl eq_refl) F2).
   + pose proof (X (a-1)%Z (or_intror eq_refl) F3) as q. cbn [own] in q. rewrite npz in q. replace (a-1+sh+1)%Z with (a+sh)%Z in q by lia. exact q.
   + pose proof (X (a-1)%Z (or_intror eq_refl) F4) as q. cbn [own] in q. rewrite npz in q. replace (a-1+sh+1)%Z with (a+sh)%Z in q by lia. exact q.
   + exact (X a (or_introl eq_refl) F5). Qed.
Theorem uniquej A z s z' s' : (forall p, contr (A p)) -> solch Z nx A z s -> solch Z nx A z' s' -> (forall p, z p = z' p) /\ forall p, s p = s' p.
Proof. intros C H H'. destruct (sol_fixj A z s H) as [a b]. destruct (sol_fixj A z' s' H') as [a' b']. pose proof (fixe_unique _ (TX Z nx pv A) (TX2z A C) _ _ a a' b b') as E. split; intro p. apply functional_extensionality. intros [| | |]. exact (E (p,F1)). exact (E (p,F2)). exact (E (p,F3)). exact (E (p,F4)). exact (E (p,F5)). Qed.
