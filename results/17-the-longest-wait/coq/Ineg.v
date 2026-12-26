(* Les quatre calculs reunis : l'inegalite de l'horloge, pour tout Z *)
From Coq Require Import Reals ZArith Lra Lia Psatz Bool List. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot. Require Import Aff Form Reel Crit Sound Sg Sl Sd Calc. Open Scope R_scope.
Ltac nombres := unfold rrat,rent,rsc; repeat match goal with |- context [IZR (zz ?n)] => let q := eval vm_compute in (zz n) in change (IZR (zz n)) with (IZR q) end.
Lemma Uv : U = 4194304. Proof. reflexivity. Qed.
Lemma in1 w : 0<=w<=1 -> inb w I1. Proof. intro H. unfold inb,I1. cbn [fst snd]. rewrite Uv. change (IZR (zz 0%bigZ)) with 0. change (IZR (zz 4194304%bigZ)) with 4194304. lra. Qed.
Lemma inA a : a*a<=3/2 -> inb a IA. Proof. intro H. unfold inb,IA. cbn [fst snd]. rewrite Uv. change (IZR (zz (-5138023)%bigZ)) with (-5138023). change (IZR (zz 5138023%bigZ)) with 5138023. assert (-(1225/1000)<=a<=1225/1000) by (split; nra). lra. Qed.
Lemma inZ Z : 0<=Z<=16 -> inb Z IZ. Proof. intro H. unfold inb,IZ. cbn [fst snd]. rewrite Uv. change (IZR (zz 0%bigZ)) with 0. change (IZR (zz 67108864%bigZ)) with 67108864. lra. Qed.
Lemma inW Y : 0<=Y<=1/16 -> inb Y IW. Proof. intro H. unfold inb,IW. cbn [fst snd]. rewrite Uv. change (IZR (zz 0%bigZ)) with 0. change (IZR (zz 262144%bigZ)) with 262144. lra. Qed.
Lemma homG w a Z : 0<Z -> let f := gaucheR w a Z 1 in let g := gaucheR w a 1 (/Z) in fC f = Z*Z*fC g /\ f1 f = Z*Z*Z*f1 g /\ f0 f = Z*Z*(Z*Z)*f0 g.
Proof. intro H. cbv zeta. pose proof (Rle_0_sqr Z) as z0. unfold Rsqr in z0. unfold gaucheR,gaucheG,bind. cbn [fC f1 f0]. nombres. repeat split; field; repeat split; try lra. Qed.
Lemma parG w a Z : let f := gaucheR w a Z 1 in let g := gaucheR w (-a) (-Z) 1 in fC f = fC g /\ f1 f = f1 g /\ f0 f = f0 g.
Proof. cbv zeta. pose proof (Rle_0_sqr Z) as z0. unfold Rsqr in z0. unfold gaucheR,gaucheG,bind. cbn [fC f1 f0]. nombres. replace (-Z*-Z) with (Z*Z) by ring. repeat split; field; lra. Qed.
Lemma homD m a Z : 0<m -> 0<Z -> let f := droiteR m a Z 1 in let g := droiteR m a 1 (/Z) in fC f = Z*Z*fC g /\ f1 f = Z*Z*Z*f1 g /\ f0 f = Z*Z*(Z*Z)*f0 g.
Proof. intros M H. cbv zeta. pose proof (Rle_0_sqr Z) as z0. unfold Rsqr in z0. assert (m3: 0<m*m*m) by (apply Rmult_lt_0_compat; auto; now apply Rmult_lt_0_compat). unfold droiteR,droiteG,bind. cbn [fC f1 f0]. nombres. repeat split; field; repeat split; try lra. Qed.
Lemma parD m a Z : 0<m -> let f := droiteR m a Z 1 in let g := droiteR m (-a) (-Z) 1 in fC f = fC g /\ f1 f = f1 g /\ f0 f = f0 g.
Proof. intro M. cbv zeta. pose proof (Rle_0_sqr Z) as z0. unfold Rsqr in z0. assert (m3: 0<m*m*m) by (apply Rmult_lt_0_compat; auto; now apply Rmult_lt_0_compat). unfold droiteR,droiteG,bind. cbn [fC f1 f0]. nombres. replace (-Z*-Z) with (Z*Z) by ring. repeat split; field; lra. Qed.
Lemma w1 w a : a*a<=3/2*(1-w) -> w<=1. Proof. intro H. pose proof (Rle_0_sqr a) as S. unfold Rsqr in S. lra. Qed.
Lemma pos_g w a Z d s : 0<=Z -> 0<=w -> a*a<=3/2*(1-w) -> 0<=d -> hs d s -> Z*Z*(1/2-d)<=8*d*(3*w+d) -> let f := gaucheR w a Z 1 in 0<=GL (fC f) (f1 f) (f0 f) w d s /\ (16<Z -> 0<GL (fC f) (f1 f) (f0 f) w d s).
Proof. intros Z0 w0 aB dp H K. pose proof (w1 w a aB) as w1'. assert (Iw: inb w I1) by (apply in1; lra). assert (Ia: inb a IA) by (apply inA; lra). cbv zeta. destruct (Rle_dec Z 16) as [L|L].
 - split; [|lra]. exact (go_ok tg Qg tg_ok 60 I1 IA IZ calc_g w a Z Iw Ia (inZ Z ltac:(lra)) w0 aB d s dp H K).
 - apply Rnot_le_lt in L. assert (Zp: 0<Z) by lra. set (y := /Z). assert (y0: 0<y) by now apply Rinv_0_lt_compat. assert (y1: y<=1/16). { unfold y. replace (1/16) with (/16) by field. apply Rlt_le,Rinv_lt_contravar; lra. } assert (yZ: y*Z = 1) by (unfold y; field; lra).
   pose proof (go_ok tgl Qgl tgl_ok 60 I1 IA IW calc_gl w a y Iw Ia (inW y ltac:(lra)) w0 (Rlt_le _ _ y0) aB d s dp H) as [_ Q]. destruct (homG w a Z Zp) as [e1 [e2 e3]]. fold y in e1,e2,e3. set (g := gaucheR w a 1 y) in *. clearbody g. rewrite e1,e2,e3.
   assert (E: GL (Z*Z*fC g) (Z*Z*Z*f1 g) (Z*Z*(Z*Z)*f0 g) w d s = Z*Z*(Z*Z)*(fC g*(2*s+15/2*(3*w+d))*(y*y)+(3*w+d)*y*f1 g+f0 g)).
   { unfold GL. replace (Z*Z*(Z*Z)*(fC g*(2*s+15/2*(3*w+d))*(y*y)+(3*w+d)*y*f1 g+f0 g)) with (Z*Z*fC g*(2*s+15/2*(3*w+d))*((y*Z)*(y*Z))+(3*w+d)*(Z*Z*Z*f1 g)*(y*Z)+Z*Z*(Z*Z)*f0 g) by ring. rewrite yZ. ring. }
   assert (Z4: 0<Z*Z*(Z*Z)) by (apply Rmult_lt_0_compat; now apply Rmult_lt_0_compat). rewrite E. pose proof (Rmult_lt_0_compat _ _ Z4 Q) as R. split; [lra|intros _; exact R]. Qed.
Theorem ineg_g w a Z d s : 0<=w -> a*a<=3/2*(1-w) -> 0<=d -> hs d s -> Z*Z*(1/2-d)<=8*d*(3*w+d) -> let f := gaucheR w a Z 1 in 0<=GL (fC f) (f1 f) (f0 f) w d s /\ (16<Rabs Z -> 0<GL (fC f) (f1 f) (f0 f) w d s).
Proof. intros w0 aB dp H K. cbv zeta. destruct (Rle_dec 0 Z) as [L|L]. rewrite (Rabs_right Z) by lra. exact (pos_g w a Z d s L w0 aB dp H K). apply Rnot_le_lt in L. rewrite (Rabs_left Z) by lra. destruct (parG w a Z) as [e1 [e2 e3]]. rewrite e1,e2,e3.
 apply (pos_g w (-a) (-Z) d s); auto. lra. replace (-a*-a) with (a*a) by ring. exact aB. replace (-Z*-Z) with (Z*Z) by ring. exact K. Qed.
Lemma pos_d m a Z k s : 0<=Z -> 0<m<=1 -> a*a<=1/2+m -> 0<=k -> hd m (1-m+k) s -> Z*Z*(1/2*m-(1-m+k))<=8*k*(1-m+k)*(m*m) -> let f := droiteR m a Z 1 in 0<=GR (fC f) (f1 f) (f0 f) m k s /\ (16<Z -> 0<GR (fC f) (f1 f) (f0 f) m k s).
Proof. intros Z0 m0 aB kp H K. assert (Iw: inb m I1) by (apply in1; lra). assert (Ia: inb a IA) by (apply inA; lra). cbv zeta. destruct (Rle_dec Z 16) as [L|L].
 - split; [|lra]. exact (go_ok td Qd td_ok 60 I1 IA IZ calc_d m a Z Iw Ia (inZ Z ltac:(lra)) m0 aB k s kp H K).
 - apply Rnot_le_lt in L. assert (Zp: 0<Z) by lra. set (y := /Z). assert (y0: 0<y) by now apply Rinv_0_lt_compat. assert (y1: y<=1/16). { unfold y. replace (1/16) with (/16) by field. apply Rlt_le,Rinv_lt_contravar; lra. } assert (yZ: y*Z = 1) by (unfold y; field; lra).
   pose proof (go_ok tdl Qdl tdl_ok 60 I1 IA IW calc_dl m a y Iw Ia (inW y ltac:(lra)) m0 (Rlt_le _ _ y0) aB k s kp H) as [_ Q]. destruct (homD m a Z (proj1 m0) Zp) as [e1 [e2 e3]]. fold y in e1,e2,e3. set (g := droiteR m a 1 y) in *. clearbody g. rewrite e1,e2,e3.
   assert (E: GR (Z*Z*fC g) (Z*Z*Z*f1 g) (Z*Z*(Z*Z)*f0 g) m k s = Z*Z*(Z*Z)*(fC g*(2*s+15/2*(m*m)*k)*(y*y)+m*k*y*f1 g+f0 g)).
   { unfold GR. replace (Z*Z*(Z*Z)*(fC g*(2*s+15/2*(m*m)*k)*(y*y)+m*k*y*f1 g+f0 g)) with (Z*Z*fC g*(2*s+15/2*(m*m)*k)*((y*Z)*(y*Z))+m*k*(Z*Z*Z*f1 g)*(y*Z)+Z*Z*(Z*Z)*f0 g) by ring. rewrite yZ. ring. }
   assert (Z4: 0<Z*Z*(Z*Z)) by (apply Rmult_lt_0_compat; now apply Rmult_lt_0_compat). rewrite E. pose proof (Rmult_lt_0_compat _ _ Z4 Q) as R. split; [lra|intros _; exact R]. Qed.
Theorem ineg_d m a Z k s : 0<m<=1 -> a*a<=1/2+m -> 0<=k -> hd m (1-m+k) s -> Z*Z*(1/2*m-(1-m+k))<=8*k*(1-m+k)*(m*m) -> let f := droiteR m a Z 1 in 0<=GR (fC f) (f1 f) (f0 f) m k s /\ (16<Rabs Z -> 0<GR (fC f) (f1 f) (f0 f) m k s).
Proof. intros m0 aB kp H K. cbv zeta. destruct (Rle_dec 0 Z) as [L|L]. rewrite (Rabs_right Z) by lra. exact (pos_d m a Z k s L m0 aB kp H K). apply Rnot_le_lt in L. rewrite (Rabs_left Z) by lra. destruct (parD m a Z (proj1 m0)) as [e1 [e2 e3]]. rewrite e1,e2,e3.
 apply (pos_d m (-a) (-Z) k s); auto. lra. replace (-a*-a) with (a*a) by ring. exact aB. replace (-Z*-Z) with (Z*Z) by ring. exact K. Qed.
Print Assumptions ineg_d.
