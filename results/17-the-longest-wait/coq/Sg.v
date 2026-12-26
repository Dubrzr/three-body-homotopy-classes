(* Les deux tests de gauche *)
From Coq Require Import Reals ZArith Lra Lia Psatz Bool List. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot. Require Import Aff Form Reel Crit Sound. Import ListNotations.
Ltac rt := match goal with |- ok ?x ?y ?z _ (trat ?n ?d) => apply (rat3 x y z); [reflexivity|let a := eval vm_compute in (zz n) in let b := eval vm_compute in (zz d) in change (IZR (zz n)) with (IZR a); change (IZR (zz d)) with (IZR b); lra] end.
Lemma bmz a b : IZR (zz (a*b)%bigZ) = IZR (zz a)*IZR (zz b). Proof. now rewrite BigZ.spec_mul,mult_IZR. Qed.
Lemma baz a b : IZR (zz (a+b)%bigZ) = IZR (zz a)+IZR (zz b). Proof. now rewrite BigZ.spec_add,plus_IZR. Qed.
Lemma bsz a b : IZR (zz (a-b)%bigZ) = IZR (zz a)-IZR (zz b). Proof. now rewrite BigZ.spec_sub,minus_IZR. Qed.
Lemma z2R : IZR (zz 2%bigZ) = 2. Proof. reflexivity. Qed. Lemma z3R : IZR (zz 3%bigZ) = 3. Proof. reflexivity. Qed. Lemma z8R : IZR (zz 8%bigZ) = 8. Proof. reflexivity. Qed.
Lemma z1R : IZR (zz 1%bigZ) = 1. Proof. reflexivity. Qed.
Lemma shr1 a : IZR (zz (BigZ.shiftr a 1)) <= IZR (zz a)/2 < IZR (zz (BigZ.shiftr a 1))+1.
Proof. rewrite BigZ.spec_shiftr. exact (sr (zz a) 1 ltac:(lia)). Qed.
(* la borne basse de d *)
Lemma mono_d x d d0 : 0<=x -> 0<=d -> d<d0 -> 8*d*(x+d)<8*d0*(x+d0). Proof. intros. nra. Qed.
Lemma kg_ok (bw bZ:box) w Z d : inb w bw -> inb Z bZ -> 0<=w -> 0<=d -> Z*Z*(1/2-d)<=8*d*(3*w+d) -> IZR (zz (kg bw bZ))/U<=d.
Proof. intros [_ W] HZ w0 dp K. pose proof U0 as u0. pose proof (carz_ok Z bZ HZ) as [c0 c1]. unfold kg. cbv zeta. set (z2 := carz bZ) in *. set (D := bisg _ _ _ _ _). clearbody D z2.
 assert (Z0: IZR (zz 0%bigZ)/U<=d) by (rewrite z0R; unfold Rdiv; lra).
 destruct (violg z2 (snd bw) D) eqn:E; [|exact Z0]. destruct (0<=?D)%bigZ eqn:E0; [|exact Z0]. clear Z0. unfold violg in E. apply leb_ok in E,E0. rewrite z0R in E0. rewrite !bmz,!baz,!bmz,!bsz,z8R,z3R,UUe,halfe in E.
 set (b := IZR (zz (snd bw))/U). set (d0 := IZR (zz D)/U). assert (Eb: IZR (zz (snd bw)) = b*U) by (unfold b; field; lra). assert (Ed: IZR (zz D) = d0*U) by (unfold d0; field; lra). rewrite Eb in *. rewrite Ed in *. clearbody b d0.
 assert (wb: w<=b) by (apply (Rmult_le_reg_r U); lra). assert (d00: 0<=d0) by (apply (Rmult_le_reg_r U); lra). destruct (Rle_dec d0 d) as [L|L]; auto. exfalso. apply Rnot_le_lt in L.
 assert (P: 8*d*(3*b+d)<8*d0*(3*b+d0)) by (apply mono_d; lra). assert (P2: 8*d*(3*w+d)<=8*d*(3*b+d)) by nra. set (q := IZR (zz z2)) in *. set (y := Z*U*(Z*U)) in *. assert (Ey: y = Z*Z*(U*U)) by (unfold y; ring). clearbody y q.
 assert (UU0: 0<U*U) by nra.
 assert (E2: 8*d0*(3*b+d0)*(U*U)<=q*(1/2-d0)). { apply (Rmult_le_reg_r U); auto. lra. }
 destruct (Rle_dec 0 (1/2-d0)) as [L2|L2].
 - assert (q*(1/2-d0)<=y*(1/2-d0)) by (apply Rmult_le_compat_r; auto). assert (0<=Z*Z) by apply Rle_0_sqr. assert (Z*Z*(1/2-d0)<=Z*Z*(1/2-d)) by (apply Rmult_le_compat_l; lra).
   assert (y*(1/2-d0)<=(8*d*(3*b+d))*(U*U)) by (rewrite Ey; nra). assert ((8*d*(3*b+d))*(U*U)<8*d0*(3*b+d0)*(U*U)) by (apply Rmult_lt_compat_r; auto). lra.
 - assert (q*(1/2-d0)<=0) by nra. assert (0<8*d0*(3*b+d0)*(U*U)) by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra|exact UU0]). lra. Qed.
Lemma dom_g (bw ba:box) w a : hors (BigZ.shiftr (3*(UU-fst bw)) 1+1) ba = true -> inb w bw -> inb a ba -> a*a<=3/2*(1-w) -> False.
Proof. intros H [W _] A B. eapply hors_ok; [exact H|exact A|exact B|]. rewrite baz. pose proof (shr1 (3*(UU-fst bw))) as [_ S]. rewrite bmz,bsz,z3R,UUe in S. rewrite z1R. pose proof U0. lra. Qed.
Lemma D1_ok d1 : In d1 D1 -> IZR (zz d1)/U<1/2.
Proof. intro I1. pose proof U0 as u0. apply (Rmult_lt_reg_r U); auto. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. unfold U. change (2^22)%Z with 4194304%Z. unfold D1 in I1. cbn [In] in I1. destruct I1 as [<-|[<-|[<-|[<-|[]]]]]; [change (IZR (zz 1677721%bigZ)) with 1677721|change (IZR (zz 1048576%bigZ)) with 1048576|change (IZR (zz 503316%bigZ)) with 503316|change (IZR (zz 209715%bigZ)) with 209715]; lra. Qed.
Lemma divU e m : 0<U -> Rabs (e*U)<=m -> Rabs e<=m/U.
Proof. intros u0 H. apply (Rmult_le_reg_r U); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. rewrite <- (Rabs_right U) at 1 by lra. now rewrite <- Rabs_mult. Qed.
Lemma carre_g m P1 R1 lp lr D V : 0<V -> 0<=lp -> 0<=lr -> lp<=P1*V -> lr<=R1*V -> D/V<1/2 -> 2*(m*m)*V<=lp*lr*(V/2-D) -> 2*(m/V)*(m/V)<=P1*R1*(1/2-D/V).
Proof. intros u0 a b c d e H. assert (Q1: lp*lr<=(P1*V)*(R1*V)) by (apply Rmult_le_compat; lra). assert (e2: 0<=V/2-D). { apply (Rmult_lt_compat_r V) in e; auto. unfold Rdiv in e at 1. rewrite Rmult_assoc,Rinv_l in e by lra. lra. }
 assert (Q2: lp*lr*(V/2-D)<=(P1*V)*(R1*V)*(V/2-D)) by (apply Rmult_le_compat_r; auto). pose proof (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ u0 u0) u0) as u3.
 apply (Rmult_le_reg_r (V*V*V)); [exact u3|]. replace (2*(m/V)*(m/V)*(V*V*V)) with (2*(m*m)*V) by (field; lra). apply Rle_trans with (1 := H). apply Rle_trans with (1 := Q2). right. field. lra. Qed.
Definition Qg (w a Z:R) := 0<=w -> a*a<=3/2*(1-w) -> forall d s, 0<=d -> hs d s -> Z*Z*(1/2-d)<=8*d*(3*w+d) -> let f := gaucheR w a Z 1 in 0<=GL (fC f) (f1 f) (f0 f) w d s.
Section Coeur.
Variables dx dy dz:R. Hypothesis X : Rabs dx<=1. Hypothesis Y : Rabs dy<=1. Hypothesis Zz : Rabs dz<=1.
Notation "r ~ t" := (ok dx dy dz r t) (at level 70).
Lemma coeur_g_ok w wT d0 (f:F R) (g:F Aff.T) Z d s : w ~ wT -> okF dx dy dz f g -> f0 f = w*fu f+Z*fz f -> 0<=w -> 0<=d -> hs d s -> Z*Z*(1/2-d)<=8*d*(3*w+d) -> IZR (zz d0)/U<=d -> coeur_g wT d0 g = true -> 0<=GL (fC f) (f1 f) (f0 f) w d s.
Proof. intros ow (oC&o1&ou&oz&o0) Ef w0 dp H K Kd T. pose proof U0 as u0. unfold coeur_g in T. cbv zeta in T.
 apply etR in T. destruct T as [TC T]. pose proof (gp_ok dx dy dz _ _ X Y Zz oC TC) as C0.
 set (bT := tadd (tadd (tmul (trat 45 2) (tmul wT (fC g))) (tsc 3 (tmul wT (f1 g)))) (f0 g)) in *.
 assert (ob: 45/2*(w*fC f)+3*(w*f1 f)+f0 f ~ bT). { unfold bT. repeat apply (add_ok dx dy dz); auto. apply (mul_ok dx dy dz X Y Zz). rt. now apply (mul_ok dx dy dz X Y Zz). change 3 with (IZR (zz 3%bigZ)). apply (sc_ok dx dy dz). now apply (mul_ok dx dy dz X Y Zz). } clearbody bT.
 apply ouR in T. destruct T as [T|T]. { exact (lignes_g dx dy dz X Y Zz (fC f) (f1 f) _ (fC g) (f1 g) bT d0 (f0 f) w d s oC o1 ob C0 dp H eq_refl Kd T). }
 set (e3 := tmul (trat 1 3) (fu g)) in *. set (p := tsub (tmul (trat 194 25) (fC g)) e3) in *. set (r := tadd (tadd (tmul (trat 15 2) (fC g)) (f1 g)) e3) in *.
 assert (oe: 1/3*fu f ~ e3). { unfold e3. apply (mul_ok dx dy dz X Y Zz); auto. rt. }
 assert (op: 776/100*fC f-1/3*fu f ~ p). { unfold p. apply (sub_ok dx dy dz); auto. apply (mul_ok dx dy dz X Y Zz); auto. rt. }
 assert (oq: 15/2*fC f+f1 f+1/3*fu f ~ r). { unfold r. repeat apply (add_ok dx dy dz); auto. apply (mul_ok dx dy dz X Y Zz); auto. rt. } clearbody p r. clear e3 oe.
 apply etR in T. destruct T as [Tp T]. apply etR in T. destruct T as [Tr T]. pose proof (gp_ok dx dy dz _ _ X Y Zz op Tp) as p0. pose proof (gp_ok dx dy dz _ _ X Y Zz oq Tr) as r0.
 apply ex_ok in T. destruct T as (d1&I1&T). apply etR in T. destruct T as [T1 T2]. unfold gp in Tp,Tr. apply ltb_ok in Tp,Tr. rewrite z0R in Tp,Tr. pose proof (ok_lo dx dy dz X Y Zz _ _ op) as Lp. pose proof (ok_lo dx dy dz X Y Zz _ _ oq) as Lr. pose proof (ok_mag dx dy dz X Y Zz _ _ oz) as Lz.
 assert (D12: IZR (zz d1)/U<1/2) by (apply D1_ok; exact I1). destruct (Rle_dec d (IZR (zz d1)/U)) as [L|L].
 - rewrite Ef. apply leb_ok in T1. rewrite !bmz,!bsz,z2R,UUe,halfe in T1. apply (cone_g (fC f) (f1 f) w (fu f) Z (fz f) d s (IZR (zz d1)/U) (IZR (zz (tmag (fz g)))/U) C0 H dp w0 K L D12 p0 r0).
   + exact (divU _ _ u0 Lz).
   + exact (carre_g _ _ _ _ _ _ _ u0 (Rlt_le _ _ Tp) (Rlt_le _ _ Tr) Lp Lr D12 T1).
 - exact (lignes_g dx dy dz X Y Zz (fC f) (f1 f) _ (fC g) (f1 g) bT d1 (f0 f) w d s oC o1 ob C0 dp H eq_refl (Rlt_le _ _ (Rnot_le_lt _ _ L)) T2). Qed.
End Coeur.
Theorem tg_ok (bw ba bZ:box) : tg bw ba bZ = true -> forall w a Z, inb w bw -> inb a ba -> inb Z bZ -> Qg w a Z.
Proof. intros T w a Z Hw Ha HZ w0 aB d s dp H K. destruct (vars bw ba bZ w a Z Hw Ha HZ) as (dx&dy&dz&X&Y&Zz&ow&oa&oZ).
 unfold tg in T. apply ouR in T. destruct T as [T|T]. { exfalso. exact (dom_g bw ba w a T Hw Ha aB). }
 assert (P: 0<Z*Z+9*(1*1)) by (pose proof (Rle_0_sqr Z) as S; unfold Rsqr in S; lra).
 pose proof (gauche_ok dx dy dz X Y Zz w a Z 1 (v0 bw) (v1 ba) (v2 bZ) (tent 1) P ow oa oZ (ent_ok dx dy dz 1%bigZ)) as O.
 exact (coeur_g_ok dx dy dz X Y Zz w (v0 bw) (kg bw bZ) (gaucheR w a Z 1) _ Z d s ow O eq_refl w0 dp H K (kg_ok bw bZ w Z d Hw HZ w0 dp K) T). Qed.
