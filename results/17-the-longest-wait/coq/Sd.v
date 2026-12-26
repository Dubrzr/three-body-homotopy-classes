(* Le test proche de droite *)
From Coq Require Import Reals ZArith Lra Lia Psatz Bool List. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot. Require Import Aff Form Reel Crit Sound Sg Sl. Import ListNotations.
Lemma kd_ok (bm bZ:box) m Z k : inb m bm -> inb Z bZ -> 0<m<=1 -> 0<=k -> Z*Z*(1/2*m-(1-m+k))<=8*k*(1-m+k)*(m*m) -> IZR (zz (kd bm bZ))/U<=k.
Proof. intros [W1 W2] HZ [m0 m1] kp K. pose proof U0 as u0. pose proof (carz_ok Z bZ HZ) as [c0 c1]. unfold kd. cbv zeta. set (z2 := carz bZ) in *. set (D := bisd _ _ _ _ _ _). clearbody D z2.
 assert (Z0: IZR (zz 0%bigZ)/U<=k) by (rewrite z0R; unfold Rdiv; lra).
 destruct (viold z2 (fst bm) (snd bm) D) eqn:E; [|exact Z0]. destruct (0<=?D)%bigZ eqn:E0; [|exact Z0]. clear Z0. unfold viold in E. cbv zeta in E. apply leb_ok in E,E0. rewrite z0R in E0. rewrite !bmz,!bsz,!baz,!bsz,z8R,UUe in E. pose proof (shr1 (fst bm)) as [sh _].
 set (h := IZR (zz (BigZ.shiftr (fst bm) 1))) in *. set (a := IZR (zz (fst bm))/U). set (b := IZR (zz (snd bm))/U). set (d0 := IZR (zz D)/U).
 assert (Ea: IZR (zz (fst bm)) = a*U) by (unfold a; field; lra). assert (Eb: IZR (zz (snd bm)) = b*U) by (unfold b; field; lra). assert (Ed: IZR (zz D) = d0*U) by (unfold d0; field; lra). rewrite Ea in *. rewrite Eb in *. rewrite Ed in *. clearbody a b d0 h.
 assert (am: a<=m) by (apply (Rmult_le_reg_r U); lra). assert (mb: m<=b) by (apply (Rmult_le_reg_r U); lra). assert (d00: 0<=d0) by (apply (Rmult_le_reg_r U); lra). destruct (Rle_dec d0 k) as [L|L]; auto. exfalso. apply Rnot_le_lt in L.
 set (q := IZR (zz z2)) in *. set (y := Z*U*(Z*U)) in *. assert (Ey: y = Z*Z*(U*U)) by (unfold y; ring). clearbody y q. assert (UU0: 0<U*U) by now apply Rmult_lt_0_compat.
 assert (E2: 8*d0*(1-a+d0)*(b*b)*(U*U)<=q*(1/2*a-(1-a)-d0)). { apply (Rmult_le_reg_r (U*U)); auto. replace (8*d0*(1-a+d0)*(b*b)*(U*U)*(U*U)) with (8*(d0*U)*(U-a*U+d0*U)*(b*U*(b*U))) by ring. apply Rle_trans with (1 := E). replace (q*(1/2*a-(1-a)-d0)*(U*U)) with (q*(a*U/2-(U-a*U)-d0*U)*U) by field. apply Rmult_le_compat_r; [lra|]. apply Rmult_le_compat_l; lra. }
 assert (bb: 0<b*b) by (apply Rmult_lt_0_compat; lra). assert (P: 8*k*(1-a+k)*(b*b)<8*d0*(1-a+d0)*(b*b)) by (apply Rmult_lt_compat_r; auto; apply (mono_d (1-a) k d0); lra).
 assert (P2: 8*k*(1-m+k)*(m*m)<=8*k*(1-a+k)*(b*b)). { apply Rmult_le_compat; try nra; apply Rmult_le_pos; lra. }
 destruct (Rle_dec 0 (1/2*a-(1-a)-d0)) as [L2|L2].
 - assert (q*(1/2*a-(1-a)-d0)<=y*(1/2*a-(1-a)-d0)) by (apply Rmult_le_compat_r; auto). assert (z0: 0<=Z*Z) by apply Rle_0_sqr. assert (Z*Z*(1/2*a-(1-a)-d0)<=Z*Z*(1/2*m-(1-m+k))) by (apply Rmult_le_compat_l; lra).
   assert (A: Z*Z*(1/2*a-(1-a)-d0)<8*d0*(1-a+d0)*(b*b)) by lra. apply (Rmult_lt_compat_r (U*U)) in A; auto. rewrite Ey in *. lra.
 - assert (q*(1/2*a-(1-a)-d0)<=0) by nra. assert (0<8*d0*(1-a+d0)*(b*b)*(U*U)) by (apply Rmult_lt_0_compat; auto; apply Rmult_lt_0_compat; auto; apply Rmult_lt_0_compat; lra). lra. Qed.
Lemma carre_d m M P1 R1 lp lr b h D V : 0<V -> 0<m -> 0<=lp -> 0<=lr -> lp<=P1*V -> lr<=R1*V -> m*V<=b -> h<=m*V/2 -> D<h -> 2*(b*b)*(M*M)<=lp*lr*(h-D)*V -> D/V<1/2*m /\ 2*(m*m)*((M/V)*(M/V))<=P1*R1*(1/2*m-D/V).
Proof. intros u0 m0 a c d e f g i H. split. { apply (Rmult_lt_reg_r V); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 assert (Q1: lp*lr<=(P1*V)*(R1*V)) by (apply Rmult_le_compat; lra). assert (l0: 0<=lp*lr) by now apply Rmult_le_pos.
 assert (Q2: lp*lr*(h-D)<=(P1*V)*(R1*V)*(m*V/2-D)) by (apply Rmult_le_compat; lra). apply (Rmult_le_compat_r V) in Q2; [|lra]. assert (VV: 0<V*V) by now apply Rmult_lt_0_compat.
 pose proof (Rmult_lt_0_compat _ _ m0 u0) as mV. assert (Q3: (m*V)*(m*V)<=b*b) by (apply Rmult_le_compat; lra). assert (Q4: 2*((m*V)*(m*V))*(M*M)<=2*(b*b)*(M*M)) by (apply Rmult_le_compat_r; [apply Rle_0_sqr|lra]).
 apply (Rmult_le_reg_r (V*V*(V*V))); [now apply Rmult_lt_0_compat|]. replace (2*(m*m)*((M/V)*(M/V))*(V*V*(V*V))) with (2*((m*V)*(m*V))*(M*M)) by (field; lra). apply Rle_trans with (1 := Q4). apply Rle_trans with (1 := H). apply Rle_trans with (1 := Q2). right. field. lra. Qed.
Section Coeur.
Variables dx dy dz:R. Hypothesis X : Rabs dx<=1. Hypothesis Y : Rabs dy<=1. Hypothesis Zz : Rabs dz<=1.
Notation "r ~ t" := (ok dx dy dz r t) (at level 70).
Lemma ligd_ok C m E1 E0 S t cT mE eT mhT uT sT tT K : C ~ cT -> m*E1 ~ mE -> E0 ~ eT -> 15/2*(m*m) ~ mhT -> 1-m ~ uT -> S ~ sT -> t ~ tT -> ligd cT mE eT mhT uT K sT tT = true -> 0<=(2*S+15/2*(m*m))*C+m*E1 /\ 0<=IZR (zz K)/U*((2*S+15/2*(m*m))*C+m*E1)+2*(((1-m)*S-t)*C)+E0.
Proof. intros a1 a2 a3 a4 a5 a6 a7 H. unfold ligd in H. cbv zeta in H. apply etR in H. destruct H as [H1 H2].
 assert (o1: (2*S+15/2*(m*m))*C+m*E1 ~ tadd (tmul (tadd (tsc 2 sT) mhT) cT) mE). { apply (add_ok dx dy dz); auto. apply (mul_ok dx dy dz X Y Zz); auto. apply (add_ok dx dy dz); auto. change 2 with (IZR (zz 2%bigZ)) at 1. now apply (sc_ok dx dy dz). }
 split. exact (g0_ok dx dy dz _ _ X Y Zz o1 H1). refine (g0_ok dx dy dz _ _ X Y Zz _ H2). apply (add_ok dx dy dz); auto. apply (add_ok dx dy dz). apply (mul_ok dx dy dz X Y Zz); auto. apply cst_ok.
 change 2 with (IZR (zz 2%bigZ)) at 1. apply (sc_ok dx dy dz). apply (mul_ok dx dy dz X Y Zz); auto. apply (sub_ok dx dy dz); auto. now apply (mul_ok dx dy dz X Y Zz). Qed.
Lemma lignes_d C m E1 E0 cT mE eT mhT uT mT m2 m3 K k s : C ~ cT -> m*E1 ~ mE -> E0 ~ eT -> 15/2*(m*m) ~ mhT -> 1-m ~ uT -> m ~ mT -> m*m ~ m2 -> m*m*m ~ m3 -> 0<C -> 0<m<=1 -> 0<=k -> hd m (1-m+k) s -> IZR (zz K)/U<=k -> lignes cT mE eT mhT uT mT m2 m3 K = true -> 0<=GR C E1 E0 m k s.
Proof. intros a1 a2 a3 a4 a5 a6 a7 a8 C0 m0 kp H Kk L. unfold lignes in L.
 assert (fin: forall S t sT tT, S ~ sT -> t ~ tT -> S*(1-m+k)-t<=s -> ligd cT mE eT mhT uT K sT tT = true -> 0<=GR C E1 E0 m k s).
 { intros S t sT tT b1 b2 b3 b4. destruct (ligd_ok C m E1 E0 S t cT mE eT mhT uT sT tT K a1 a2 a3 a4 a5 b1 b2 b4) as [q1 q2]. apply (ligne_d C E1 E0 m k s S t (IZR (zz K)/U)); auto. lra. }
 apply ouR in L. destruct L as [L|L]. { refine (fin (97/25*(m*m)) (IZR (zz 0%bigZ)) _ _ _ _ _ L). apply (mul_ok dx dy dz X Y Zz); auto. rt. apply (ent_ok dx dy dz). rewrite z0R. destruct H as [H _]. lra. }
 apply ouR in L. destruct L as [L|L]. { refine (fin (127/25*(m*m)) (57/200*(m*m*m)) _ _ _ _ _ L). apply (mul_ok dx dy dz X Y Zz); auto. rt. apply (mul_ok dx dy dz X Y Zz); auto. rt. destruct H as [_ [H _]]. lra. }
 apply ex_ok in L. destruct L as (p&I&L). unfold LdT in I. apply in_map_iff in I. destruct I as ([[[[[a b] c] d] e] f]&E&I).
 assert (Q: exists v, 0<=v /\ (0<zz b)%Z /\ (0<zz d)%Z /\ (0<zz f)%Z /\ IZR (zz a) = 3*(v*v)*IZR (zz b) /\ IZR (zz c) = 2*(v*v*v)*IZR (zz d) /\ IZR (zz e) = 15/4*(v*v)*IZR (zz f)).
 { unfold Ld in I. cbn [In] in I. destruct I as [I|[I|[I|[I|[I|[I|[]]]]]]]; injection I; intros; subst a b c d e f; [exists (5/4)|exists (8/5)|exists 2|exists (13/5)|exists 4|exists 7];
   (split; [lra|]); (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); repeat match goal with |- context [IZR (zz ?n)] => let q := eval vm_compute in (zz n) in change (IZR (zz n)) with (IZR q) end; lra. }
 destruct Q as (v&v0&e1&e2&e3&e4&e5&e6). subst p. pose proof (rat3 dx dy dz _ _ _ e1 e4) as o1. pose proof (rat3 dx dy dz _ _ _ e2 e5) as o2. pose proof (rat3 dx dy dz _ _ _ e3 e6) as o3.
 refine (fin (3*(v*v)-m*m) (2*(v*v*v)-15/4*(v*v)*m+3*(m*m*m)) _ _ _ _ _ L).
 - now apply (sub_ok dx dy dz). - apply (add_ok dx dy dz). apply (sub_ok dx dy dz); auto. now apply (mul_ok dx dy dz X Y Zz). change 3 with (IZR (zz 3%bigZ)). now apply (sc_ok dx dy dz). - apply hd_v; auto; lra. Qed.
Lemma coeur_d_ok (bm:box) m mT K0 (f:F R) (g:F Aff.T) Z k s : inb m bm -> m ~ mT -> okF dx dy dz f g -> f0 f = (1-m)*fu f+Z*fz f -> 0<m<=1 -> 0<=k -> hd m (1-m+k) s -> Z*Z*(1/2*m-(1-m+k))<=8*k*(1-m+k)*(m*m) -> IZR (zz K0)/U<=k -> coeur_d bm mT K0 g = true -> 0<=GR (fC f) (f1 f) (f0 f) m k s.
Proof. intros Hm om (oC&o1&ou&oz&o0) Ef m0 kp H K Kk T. pose proof U0 as u0. unfold coeur_d in T. cbv zeta in T.
 apply etR in T. destruct T as [TC T]. pose proof (gp_ok dx dy dz _ _ X Y Zz oC TC) as C0.
 set (m2 := tsq mT) in *. set (m3 := tmul m2 mT) in *. set (uT := tsub (tent 1) mT) in *. set (mE := tmul mT (f1 g)) in *. set (mh := tmul (trat 15 2) m2) in *.
 assert (b1: m*m ~ m2) by (now apply (sq_ok dx dy dz X Y Zz)). assert (b2: m*m*m ~ m3) by (now apply (mul_ok dx dy dz X Y Zz)). assert (b3: 1-m ~ uT) by (apply (sub_ok dx dy dz); auto; exact (ent_ok dx dy dz 1%bigZ)). assert (b4: m*f1 f ~ mE) by (now apply (mul_ok dx dy dz X Y Zz)). assert (b5: 15/2*(m*m) ~ mh) by (apply (mul_ok dx dy dz X Y Zz); auto; rt). 
 apply ouR in T. destruct T as [T|T]. { exact (lignes_d (fC f) m (f1 f) (f0 f) _ _ _ _ _ _ _ _ K0 k s oC b4 o0 b5 b3 om b1 b2 C0 m0 kp H Kk T). }
 set (p := tadd (tmul (tmul (trat 194 25) m2) (fC g)) (fu g)) in *. set (r := tsub (tadd (tmul mh (fC g)) mE) (fu g)) in *.
 assert (op: 776/100*(m*m)*fC f+fu f ~ p). { apply (add_ok dx dy dz); auto. apply (mul_ok dx dy dz X Y Zz); auto. apply (mul_ok dx dy dz X Y Zz); auto. rt. }
 assert (oq: 15/2*(m*m)*fC f+m*f1 f-fu f ~ r). { apply (sub_ok dx dy dz); auto. apply (add_ok dx dy dz); auto. now apply (mul_ok dx dy dz X Y Zz). } clearbody p r m2 m3 uT mE mh.
 apply etR in T. destruct T as [Tp T]. apply etR in T. destruct T as [Tr T]. pose proof (gp_ok dx dy dz _ _ X Y Zz op Tp) as p0. pose proof (gp_ok dx dy dz _ _ X Y Zz oq Tr) as r0.
 apply ex_ok in T. destruct T as (d1&I1&T). clear I1. apply etR in T. destruct T as [T0 T]. apply etR in T. destruct T as [T1 T2]. unfold gp in Tp,Tr. apply ltb_ok in Tp,Tr,T0. rewrite z0R in Tp,Tr,T0. rewrite bsz in T0. pose proof (ok_lo dx dy dz X Y Zz _ _ op) as Lp. pose proof (ok_lo dx dy dz X Y Zz _ _ oq) as Lr. pose proof (ok_mag dx dy dz X Y Zz _ _ oz) as Lz.
 apply leb_ok in T1. rewrite !bmz,!bsz,z2R,UUe in T1. destruct Hm as [h1 h2]. pose proof (shr1 (fst bm)) as [sh _].
 destruct (carre_d m _ _ _ _ _ (IZR (zz (snd bm))) (IZR (zz (BigZ.shiftr (fst bm) 1))) (IZR (zz d1)) U u0 (proj1 m0) (Rlt_le _ _ Tp) (Rlt_le _ _ Tr) Lp Lr h2 ltac:(lra) ltac:(lra) T1) as [D12 Q].
 destruct (Rle_dec (1-m+k) (IZR (zz d1)/U)) as [L|L].
 - rewrite Ef. exact (cone_d (fC f) (f1 f) m (fu f) Z (fz f) k s (IZR (zz d1)/U) _ C0 m0 H kp K L D12 p0 r0 (divU _ _ u0 Lz) Q).
 - refine (lignes_d (fC f) m (f1 f) (f0 f) _ _ _ _ _ _ _ _ _ k s oC b4 o0 b5 b3 om b1 b2 C0 m0 kp H _ T2). destruct (0<=?d1-(UU-fst bm))%bigZ; [|rewrite z0R; unfold Rdiv; lra].
   rewrite !bsz,UUe. apply Rnot_le_lt in L. apply (Rmult_le_reg_r U); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. apply (Rmult_lt_compat_r U) in L; auto. unfold Rdiv in L. rewrite Rmult_assoc,Rinv_l,Rmult_1_r in L by lra. lra. Qed.
End Coeur.
Definition Qd (m a Z:R) := 0<m<=1 -> a*a<=1/2+m -> forall k s, 0<=k -> hd m (1-m+k) s -> Z*Z*(1/2*m-(1-m+k))<=8*k*(1-m+k)*(m*m) -> let f := droiteR m a Z 1 in 0<=GR (fC f) (f1 f) (f0 f) m k s.
Theorem td_ok (bm ba bZ:box) : td bm ba bZ = true -> forall m a Z, inb m bm -> inb a ba -> inb Z bZ -> Qd m a Z.
Proof. intros T m a Z Hw Ha HZ m0 aB k s kp H K. destruct (vars bm ba bZ m a Z Hw Ha HZ) as (dx&dy&dz&X&Y&Zz&ow&oa&oZ).
 unfold td in T. apply ouR in T. destruct T as [T|T]. { exfalso. exact (dom_d bm ba m a T Hw Ha aB). }
 assert (P: 0<Z*Z+9*(m*m*m*(1*1))). { pose proof (Rle_0_sqr Z) as S. unfold Rsqr in S. assert (0<m*m*m*(1*1)) by (repeat apply Rmult_lt_0_compat; lra). lra. }
 pose proof (droite_ok dx dy dz X Y Zz m a Z 1 (v0 bm) (v1 ba) (v2 bZ) (tent 1) ltac:(lra) P ow oa oZ (ent_ok dx dy dz 1%bigZ)) as O.
 exact (coeur_d_ok dx dy dz X Y Zz bm m (v0 bm) (kd bm bZ) (droiteR m a Z 1) _ Z k s Hw ow O eq_refl m0 kp H K (kd_ok bm bZ m Z k Hw HZ m0 kp K) T). Qed.
