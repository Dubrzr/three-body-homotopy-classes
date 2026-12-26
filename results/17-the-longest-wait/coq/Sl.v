(* Les deux tests lointains : Z = 1, W petit *)
From Coq Require Import Reals ZArith Lra Lia Psatz Bool List. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot. Require Import Aff Form Reel Crit Sound Sg. Import ListNotations.
Lemma carm_ok (l C c0 V:R) (L cC cc K:R) : 0<V -> Rabs (l*V)<=L -> 0<cC -> 0<cc -> cC<=C*V -> cc<=c0*V -> 0<K -> L*L<K*cC*cc -> l*l<K*C*c0.
Proof. intros v0 a b c d e k0 H. assert (A: (l*V)*(l*V)<=L*L). { pose proof (Rabs_pos (l*V)). replace (l*V*(l*V)) with (Rabs (l*V)*Rabs (l*V)) by (rewrite <- Rabs_mult; apply Rabs_right,Rle_ge,Rle_0_sqr). apply Rmult_le_compat; auto. }
 assert (B: cC*cc<=(C*V)*(c0*V)) by (apply Rmult_le_compat; lra). assert (E: K*(cC*cc)<=K*((C*V)*(c0*V))) by (apply Rmult_le_compat_l; lra). assert (V2: 0<V*V) by now apply Rmult_lt_0_compat. apply (Rmult_lt_reg_r (V*V)); auto. lra. Qed.
Lemma dom_d (bm ba:box) m a : hors (half+snd bm) ba = true -> inb m bm -> inb a ba -> a*a<=1/2+m -> False.
Proof. intros H [_ W] A B. eapply hors_ok; [exact H|exact A|exact B|]. rewrite baz,halfe. pose proof U0. lra. Qed.
Section Coeur.
Variables dx dy dz:R. Hypothesis X : Rabs dx<=1. Hypothesis Y : Rabs dy<=1. Hypothesis Zz : Rabs dz<=1.
Notation "r ~ t" := (ok dx dy dz r t) (at level 70).
Lemma coeur_gl_ok w wT y yT (f:F R) (g:F Aff.T) d s : w ~ wT -> y ~ yT -> okF dx dy dz f g -> 0<=w -> 0<=y -> 0<=d -> hs d s -> coeur_gl wT yT g = true -> 0<fC f /\ 0<fC f*(2*s+15/2*(3*w+d))*(y*y)+(3*w+d)*y*f1 f+f0 f.
Proof. intros ow oy (oC&o1&ou&oz&o0) w0 y0 dp H T. pose proof U0 as u0. unfold coeur_gl in T. cbv zeta in T.
 apply etR in T. destruct T as [TC T]. pose proof (gp_ok dx dy dz _ _ X Y Zz oC TC) as C0. split; auto.
 set (CY := tmul (fC g) yT) in *. assert (oCY: fC f*y ~ CY) by (now apply (mul_ok dx dy dz X Y Zz)).
 set (cT := tadd (tadd (f0 g) (tsc 3 (tmul (tmul wT yT) (f1 g)))) (tmul (tmul CY yT) (tsub (tmul (trat 45 2) wT) (trat 21 10)))) in *. set (lT := tadd (f1 g) (tmul (trat 74 5) CY)) in *.
 assert (oc: f0 f+3*(w*y*f1 f)+fC f*y*y*(45/2*w-21/10) ~ cT). { unfold cT. apply (add_ok dx dy dz); [apply (add_ok dx dy dz); auto|]. change 3 with (IZR (zz 3%bigZ)). apply (sc_ok dx dy dz). apply (mul_ok dx dy dz X Y Zz); auto. now apply (mul_ok dx dy dz X Y Zz). apply (mul_ok dx dy dz X Y Zz). now apply (mul_ok dx dy dz X Y Zz). apply (sub_ok dx dy dz); [apply (mul_ok dx dy dz X Y Zz); auto|]; rt. }
 assert (ol: f1 f+148/10*(fC f*y) ~ lT). { unfold lT. apply (add_ok dx dy dz); auto. apply (mul_ok dx dy dz X Y Zz); auto. rt. } clearbody cT lT CY.
 apply etR in T. destruct T as [Tc T]. pose proof (gp_ok dx dy dz _ _ X Y Zz oc Tc) as c0.
 pose proof (loin_g (fC f) (f1 f) (f0 f) w d s y C0 dp H y0) as L. cbv zeta in L. destruct (g0 lT) eqn:El.
 - pose proof (g0_ok dx dy dz _ _ X Y Zz ol El) as l0. apply L; [lra|left; lra|left; lra].
 - apply ltb_ok in T. unfold gp in TC,Tc. apply ltb_ok in TC,Tc. rewrite z0R in TC,Tc. unfold carm in T. rewrite !bmz in T. change (IZR (zz 30%bigZ)) with 30 in T.
   pose proof (carm_ok _ _ _ U _ _ _ 30 u0 (ok_mag dx dy dz X Y Zz _ _ ol) TC Tc (ok_lo dx dy dz X Y Zz _ _ oC) (ok_lo dx dy dz X Y Zz _ _ oc) ltac:(lra) T) as Q. apply L; [lra|right; lra|right; lra]. Qed.
Lemma coeur_dl_ok m mT y yT (f:F R) (g:F Aff.T) k s : m ~ mT -> y ~ yT -> okF dx dy dz f g -> 0<m<=1 -> 0<=y -> 0<=k -> hd m (1-m+k) s -> coeur_dl mT yT g = true -> 0<fC f /\ 0<fC f*(2*s+15/2*(m*m)*k)*(y*y)+m*k*y*f1 f+f0 f.
Proof. intros ow oy (oC&o1&ou&oz&o0) w0 y0 dp H T. pose proof U0 as u0. unfold coeur_dl in T. cbv zeta in T.
 apply etR in T. destruct T as [TC T]. pose proof (gp_ok dx dy dz _ _ X Y Zz oC TC) as C0. split; auto.
 set (CY := tmul (fC g) yT) in *. assert (oCY: fC f*y ~ CY) by (now apply (mul_ok dx dy dz X Y Zz)).
 set (cT := tsub (f0 g) (tsc 4 (tmul CY yT))) in *. set (lT := tadd (tmul mT (f1 g)) (tsc 6 CY)) in *.
 assert (oc: f0 f-4*(fC f*y*y) ~ cT). { unfold cT. apply (sub_ok dx dy dz); auto. change 4 with (IZR (zz 4%bigZ)). apply (sc_ok dx dy dz). now apply (mul_ok dx dy dz X Y Zz). }
 assert (ol: m*f1 f+6*(fC f*y) ~ lT). { unfold lT. apply (add_ok dx dy dz). now apply (mul_ok dx dy dz X Y Zz). change 6 with (IZR (zz 6%bigZ)). now apply (sc_ok dx dy dz). } clearbody cT lT CY.
 apply etR in T. destruct T as [Tc T]. pose proof (gp_ok dx dy dz _ _ X Y Zz oc Tc) as c0.
 pose proof (loin_d (fC f) (f1 f) (f0 f) m k s y C0 w0 dp H y0) as L. cbv zeta in L. destruct (g0 lT) eqn:El.
 - pose proof (g0_ok dx dy dz _ _ X Y Zz ol El) as l0. apply L; [lra|left; lra|left; lra].
 - apply ltb_ok in T. unfold gp in TC,Tc. apply ltb_ok in TC,Tc. rewrite z0R in TC,Tc. unfold carm in T. rewrite !bmz in T. change (IZR (zz 24%bigZ)) with 24 in T.
   pose proof (carm_ok _ _ _ U _ _ _ 24 u0 (ok_mag dx dy dz X Y Zz _ _ ol) TC Tc (ok_lo dx dy dz X Y Zz _ _ oC) (ok_lo dx dy dz X Y Zz _ _ oc) ltac:(lra) T) as Q. apply L; [lra|right; lra|right; lra]. Qed.
End Coeur.
Definition Qgl (w a y:R) := 0<=w -> 0<=y -> a*a<=3/2*(1-w) -> forall d s, 0<=d -> hs d s -> let f := gaucheR w a 1 y in 0<fC f /\ 0<fC f*(2*s+15/2*(3*w+d))*(y*y)+(3*w+d)*y*f1 f+f0 f.
Theorem tgl_ok (bw ba bY:box) : tgl bw ba bY = true -> forall w a y, inb w bw -> inb a ba -> inb y bY -> Qgl w a y.
Proof. intros T w a y Hw Ha HZ w0 y0 aB d s dp H. destruct (vars bw ba bY w a y Hw Ha HZ) as (dx&dy&dz&X&Y&Zz&ow&oa&oZ).
 unfold tgl in T. apply ouR in T. destruct T as [T|T]. { exfalso. exact (dom_g bw ba w a T Hw Ha aB). }
 assert (P: 0<1*1+9*(y*y)) by (pose proof (Rle_0_sqr y) as S; unfold Rsqr in S; lra).
 pose proof (gauche_ok dx dy dz X Y Zz w a 1 y (v0 bw) (v1 ba) (tent 1) (v2 bY) P ow oa (ent_ok dx dy dz 1%bigZ) oZ) as O.
 exact (coeur_gl_ok dx dy dz X Y Zz w (v0 bw) y (v2 bY) (gaucheR w a 1 y) _ d s ow oZ O w0 y0 dp H T). Qed.
Definition Qdl (m a y:R) := 0<m<=1 -> 0<=y -> a*a<=1/2+m -> forall k s, 0<=k -> hd m (1-m+k) s -> let f := droiteR m a 1 y in 0<fC f /\ 0<fC f*(2*s+15/2*(m*m)*k)*(y*y)+m*k*y*f1 f+f0 f.
Theorem tdl_ok (bm ba bY:box) : tdl bm ba bY = true -> forall m a y, inb m bm -> inb a ba -> inb y bY -> Qdl m a y.
Proof. intros T m a y Hw Ha HZ w0 y0 aB k s dp H. destruct (vars bm ba bY m a y Hw Ha HZ) as (dx&dy&dz&X&Y&Zz&ow&oa&oZ).
 unfold tdl in T. apply ouR in T. destruct T as [T|T]. { exfalso. exact (dom_d bm ba m a T Hw Ha aB). }
 assert (P: 0<1*1+9*(m*m*m*(y*y))). { pose proof (Rle_0_sqr y) as S. unfold Rsqr in S. assert (0<=m*m*m*(y*y)) by (apply Rmult_le_pos; auto; repeat apply Rmult_le_pos; lra). lra. }
 pose proof (droite_ok dx dy dz X Y Zz m a 1 y (v0 bm) (v1 ba) (tent 1) (v2 bY) ltac:(lra) P ow oa (ent_ok dx dy dz 1%bigZ) oZ) as O.
 exact (coeur_dl_ok dx dy dz X Y Zz m (v0 bm) y (v2 bY) (droiteR m a 1 y) _ k s ow oZ O w0 y0 dp H T). Qed.
