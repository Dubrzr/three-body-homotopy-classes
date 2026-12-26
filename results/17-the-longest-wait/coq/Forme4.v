(* Les inegalites de forme, enoncees pour les cotes d'un triangle *)
From Coq Require Import Reals ZArith Lra Lia Psatz Bool List. From Bignums Require Import BigZ. Require Import Aff Forme Forme2 Forme3. Import ListNotations. Open Scope R_scope.
Notation RR x := (IZR (zz x)).
Theorem go2_ok (t:b2->b2->bool) (P:R->R->Prop) : (forall x y, t x y = true -> forall a b, in2 a x -> in2 b y -> P a b) -> forall n x y, go2 n t x y = true -> forall a b, in2 a x -> in2 b y -> P a b.
Proof. intros H n. induction n as [|n IH]; intros x y G a b Ha Hb.
 { cbn [go2] in G. destruct (t x y) eqn:Tt. exact (H x y Tt a b Ha Hb). discriminate G. }
 cbn [go2] in G. destruct (t x y) eqn:Tt. exact (H x y Tt a b Ha Hb). clear Tt.
 assert (cut: forall r b (m:big), in2 r b -> in2 r (fst b,m) \/ in2 r (m,snd b)). { intros r [lo hi] m [h1 h2]. unfold in2. cbn [fst snd] in *. destruct (Rle_dec (r*q) (RR m)). left; lra. right; lra. }
 revert G. cbv zeta. match goal with |- (if ?u then _ else _) = true -> _ => destruct u end; intro G; apply et2 in G; destruct G as [G1 G].
 - match type of G with go2 _ _ (?m,_) _ = _ => destruct (cut a x m Ha) as [K|K] end; [apply (IH _ _ G1)|apply (IH _ _ G)]; auto.
 - match type of G with go2 _ _ _ (?m,_) = _ => destruct (cut b y m Hb) as [K|K] end; [apply (IH _ _ G1)|apply (IH _ _ G)]; auto. Qed.
Lemma c0p : go2 60 (essai 0 true) E1 T1 = true. Proof. vm_cast_no_check (eq_refl true). Qed. Lemma c0m : go2 60 (essai 0 false) E1 T1 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma c1p : go2 60 (essai 1 true) E1 T1 = true. Proof. vm_cast_no_check (eq_refl true). Qed. Lemma c1m : go2 60 (essai 1 false) E1 T1 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma c2p : go2 60 (essai 2 true) E1 T1 = true. Proof. vm_cast_no_check (eq_refl true). Qed. Lemma c2m : go2 60 (essai 2 false) E1 T1 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma c3p : go2 60 (essai 3 true) E1 T1 = true. Proof. vm_cast_no_check (eq_refl true). Qed. Lemma c3m : go2 60 (essai 3 false) E1 T1 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tout pos e t : 0<=e<=1 -> 0<=t<=1/2 -> Qf 0 pos e t /\ Qf 1 pos e t /\ Qf 2 pos e t /\ Qf 3 pos e t.
Proof. intros He Ht. assert (I1: in2 e E1) by (unfold in2,E1,q; cbn [fst snd]; change (RR 0%bigZ) with 0; change (RR 65536%bigZ) with 65536; lra). assert (I2: in2 t T1) by (unfold in2,T1,q; cbn [fst snd]; change (RR 0%bigZ) with 0; change (RR 32768%bigZ) with 32768; lra).
 assert (K: forall n, go2 60 (essai n pos) E1 T1 = true -> Qf n pos e t) by (intros n C; exact (go2_ok (essai n pos) (Qf n pos) (essai_ok n pos) 60 E1 T1 C e t I1 I2)).
 destruct pos; [exact (conj (K 0%nat c0p) (conj (K 1%nat c1p) (conj (K 2%nat c2p) (K 3%nat c3p))))|exact (conj (K 0%nat c0m) (conj (K 1%nat c1m) (conj (K 2%nat c2m) (K 3%nat c3m))))]. Qed.
(* la conclusion, pour V = somme des 1/cote, S = somme des 1/cote^3, W = somme des (cote^2-1)^2 *)
Definition Concl V S W := 1/3*W<=V-3 /\ 97/25*(V-3)<=S-V /\ 127/25*(V-3)-57/200<=S-V /\ (V-7/4)*(V-7/4)*(V-7/4)<=S.
Definition cube x := x*x*x.
Definition But s1 s2 s3 := Concl (/s1+/s2+/s3) (cube (/s1)+cube (/s2)+cube (/s3)) ((s1*s1-1)*(s1*s1-1)+(s2*s2-1)*(s2*s2-1)+(s3*s3-1)*(s3*s3-1)).
Lemma alg (pos:bool) e t s1 s2 s3 : 0<=e<=1 -> 0<=t<=1/2 -> e*e*(1+t*t+(1-t)*(1-t))<=3/2 -> (pos = false -> 1/9<=1-e) -> 0<s1 -> 0<s2 -> 0<s3 -> s1*s1 = 1+sg pos*e -> s2*s2 = 1-sg pos*(t*e) -> s3*s3 = 1-sg pos*((1-t)*e) -> But s1 s2 s3.
Proof. intros He Ht C N S1 S2 S3 E1 E2 E3. destruct (tout pos e t He Ht) as [B0 [B1 [B2 B3]]]. specialize (B0 (proj1 He) Ht C N s1 s2 s3 S1 S2 S3 E1 E2 E3). specialize (B1 (proj1 He) Ht C N s1 s2 s3 S1 S2 S3 E1 E2 E3). specialize (B2 (proj1 He) Ht C N s1 s2 s3 S1 S2 S3 E1 E2 E3). specialize (B3 (proj1 He) Ht C N s1 s2 s3 S1 S2 S3 E1 E2 E3). unfold but in B0,B1,B2,B3.
 assert (sq: sg pos*sg pos = 1) by (destruct pos; cbn; ring). assert (X1: (s1*s1-1)*(s1*s1-1) = e*e) by (rewrite E1; replace ((1+sg pos*e-1)*(1+sg pos*e-1)) with (sg pos*sg pos*(e*e)) by ring; rewrite sq; ring).
 assert (X2: (s2*s2-1)*(s2*s2-1) = e*e*(t*t)) by (rewrite E2; replace ((1-sg pos*(t*e)-1)*(1-sg pos*(t*e)-1)) with (sg pos*sg pos*(e*e*(t*t))) by ring; rewrite sq; ring).
 assert (X3: (s3*s3-1)*(s3*s3-1) = e*e*((1-t)*(1-t))) by (rewrite E3; replace ((1-sg pos*((1-t)*e)-1)*(1-sg pos*((1-t)*e)-1)) with (sg pos*sg pos*(e*e*((1-t)*(1-t)))) by ring; rewrite sq; ring).
 assert (V3: /s1+/s2+/s3-3 = e*e*comb psiR t s1 s2 s3). { pose proof (psi_x s1 S1) as P1. pose proof (psi_x s2 S2) as P2. pose proof (psi_x s3 S3) as P3. rewrite X1 in P1. rewrite X2 in P2. rewrite X3 in P3. rewrite E1 in P1. rewrite E2 in P2. rewrite E3 in P3. unfold comb. lra. }
 assert (S33: cube (/s1)+cube (/s2)+cube (/s3)-3 = e*e*comb chiR t s1 s2 s3). { unfold cube. pose proof (chi_x s1 S1) as P1. pose proof (chi_x s2 S2) as P2. pose proof (chi_x s3 S3) as P3. rewrite X1 in P1. rewrite X2 in P2. rewrite X3 in P3. rewrite E1 in P1. rewrite E2 in P2. rewrite E3 in P3. unfold comb. lra. }
 unfold But. rewrite X1,X2,X3. set (V := /s1+/s2+/s3) in *. set (S := cube (/s1)+cube (/s2)+cube (/s3)) in *. clearbody V S. assert (ee: 0<=e*e) by (apply Rle_0_sqr). unfold comb in *. set (a1 := psiR s1) in *. set (a2 := psiR s2) in *. set (a3 := psiR s3) in *. set (c1 := chiR s1) in *. set (c2 := chiR s2) in *. set (c3 := chiR s3) in *. clearbody a1 a2 a3 c1 c2 c3.
 pose proof (Rmult_le_pos _ _ ee B0) as D0. pose proof (Rmult_le_pos _ _ ee B1) as D1. unfold Concl. split; [lra|split; [lra|split; [lra|]]]. cbv zeta in B3. rewrite <- V3,<- S33 in B3. replace (5/4+(V-3)) with (V-7/4) in B3 by lra. lra. Qed.
Lemma haut s : 1<=s -> /s<=1677/1000-8725/10000*(s*s)+1/5*(s*s*(s*s)).
Proof. intro H. apply (Rmult_le_reg_l s); [lra|]. rewrite Rinv_r by lra. assert (0<=(s-49/40)*(s-49/40)*(1/5*(s*s*s)+49/100*(s*s)+223/8000*s-53361/80000)). { apply Rmult_le_pos. apply Rle_0_sqr. assert (1<=s*s) by nra. assert (1<=s*s*s) by nra. lra. }
 replace (s*(1677/1000-8725/10000*(s*s)+1/5*(s*s*(s*s)))) with (1+(s-49/40)*(s-49/40)*(1/5*(s*s*s)+49/100*(s*s)+223/8000*s-53361/80000)+(2533/2560000*s+119761/128000000)) by field. lra. Qed.
Lemma petit s1 s2 s3 : 0<s1 -> 0<s2 -> 0<s3 -> s1*s1+s2*s2+s3*s3 = 3 -> s1*s1*(s1*s1)+s2*s2*(s2*s2)+s3*s3*(s3*s3)<=9/2 -> s1*s1<=1/9 -> But s1 s2 s3.
Proof. intros S1 S2 S3 E C P. set (p1 := s1*s1) in *. set (p2 := s2*s2) in *. set (p3 := s3*s3) in *. assert (p10: 0<p1) by (unfold p1; now apply Rmult_lt_0_compat).
 assert (D: (p2-p3)*(p2-p3)<=64/100) by nra. assert (D1: -(8/10)<=p2-p3<=8/10) by (split; nra). assert (q2: 1<=p2) by lra. assert (q3: 1<=p3) by lra. assert (t2: 1<=s2) by (unfold p2 in q2; nra). assert (t3: 1<=s3) by (unfold p3 in q3; nra).
 pose proof (haut s2 t2) as H2. pose proof (haut s3 t3) as H3. fold p2 in H2. fold p3 in H3. set (u2 := /s2) in *. set (u3 := /s3) in *. set (u1 := /s1). assert (v0: u2+u3<=7/4) by nra.
 assert (u20: 0<u2) by now apply Rinv_0_lt_compat. assert (u30: 0<u3) by now apply Rinv_0_lt_compat. assert (u13: 3<=u1). { unfold u1. replace 3 with (/(1/3)) by field. apply Rinv_le_contravar; auto. unfold p1 in P. nra. }
 assert (v1: 1/2<=u2+u3). { assert (s2<=2) by (unfold p2 in *; nra). assert (1/2<=u2) by (unfold u2; replace (1/2) with (/2) by field; apply Rinv_le_contravar; lra). lra. }
 unfold But. fold p1 p2 p3 u1 u2 u3. assert (k2: 0<cube u2) by (unfold cube; apply Rmult_lt_0_compat; auto; now apply Rmult_lt_0_compat). assert (k3: 0<cube u3) by (unfold cube; apply Rmult_lt_0_compat; auto; now apply Rmult_lt_0_compat). assert (k1: 9*u1<=cube u1) by (unfold cube; nra).
 unfold Concl. split; [nra|split; [lra|split; [lra|]]]. assert (K: 0<=u1+u2+u3-7/4<=u1) by lra. set (x := u1+u2+u3-7/4) in *. assert (x*x*x<=u1*u1*u1). { apply Rmult_le_compat; try lra. apply Rle_0_sqr. apply Rmult_le_compat; lra. } unfold cube in *. lra. Qed.
Lemma But_s s1 s2 s3 : But s1 s2 s3 -> But s2 s1 s3. Proof. unfold But. intro H. replace (/s2+/s1+/s3) with (/s1+/s2+/s3) by ring. replace (cube (/s2)+cube (/s1)+cube (/s3)) with (cube (/s1)+cube (/s2)+cube (/s3)) by ring. replace ((s2*s2-1)*(s2*s2-1)+(s1*s1-1)*(s1*s1-1)+(s3*s3-1)*(s3*s3-1)) with ((s1*s1-1)*(s1*s1-1)+(s2*s2-1)*(s2*s2-1)+(s3*s3-1)*(s3*s3-1)) by ring. exact H. Qed.
Lemma But_t s1 s2 s3 : But s1 s2 s3 -> But s1 s3 s2. Proof. unfold But. intro H. replace (/s1+/s3+/s2) with (/s1+/s2+/s3) by ring. replace (cube (/s1)+cube (/s3)+cube (/s2)) with (cube (/s1)+cube (/s2)+cube (/s3)) by ring. replace ((s1*s1-1)*(s1*s1-1)+(s3*s3-1)*(s3*s3-1)+(s2*s2-1)*(s2*s2-1)) with ((s1*s1-1)*(s1*s1-1)+(s2*s2-1)*(s2*s2-1)+(s3*s3-1)*(s3*s3-1)) by ring. exact H. Qed.
