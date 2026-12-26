(* Ce que demontre chaque test reussi *)
From Coq Require Import Reals ZArith Lra Lia Psatz Bool List. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot. Require Import Aff Form Reel Crit. Import ListNotations.
Lemma vars bw ba bZ w a Z : inb w bw -> inb a ba -> inb Z bZ -> exists dx dy dz, Rabs dx<=1 /\ Rabs dy<=1 /\ Rabs dz<=1 /\ ok dx dy dz w (v0 bw) /\ ok dx dy dz a (v1 ba) /\ ok dx dy dz Z (v2 bZ).
Proof. intros H1 H2 H3. destruct (dir _ _ H1) as (dx&x1&x2). destruct (dir _ _ H2) as (dy&y1&y2). destruct (dir _ _ H3) as (dz&z1&z2). exists dx,dy,dz. repeat split; auto; unfold ok,lin,li,v0,v1,v2; cbn [tc tx ty tz te]; rewrite z0R; [rewrite x2|rewrite y2|rewrite z2]; match goal with |- Rabs ?e<=0 => replace e with 0 by ring end; rewrite Rabs_R0; lra. Qed.
Lemma ouR (u v:bool) : (if u then true else v) = true -> u = true \/ v = true. Proof. destruct u; auto. Qed.
Lemma etR (u v:bool) : (if u then v else false) = true -> u = true /\ v = true. Proof. destruct u; auto; discriminate. Qed.
Lemma hs_v d s v : 0<=d -> 0<=v -> hs d s -> (3*(v*v)-1)*d-(2*(v*v*v)-15/4*(v*v)+3)<=s.
Proof. intros d0 v0 [_ [_ H]]. pose proof (tang (d+5/4) v ltac:(lra) v0). lra. Qed.
Lemma hd_v m D s v : 0<=m -> 0<=D -> 0<=v -> hd m D s -> (3*(v*v)-m*m)*D-(2*(v*v*v)-15/4*(v*v)*m+3*(m*m*m))<=s.
Proof. intros m0 D0 v0 [_ [_ H]]. pose proof (tang (D+5/4*m) v ltac:(lra) v0). lra. Qed.
Section Un.
Variables dx dy dz:R. Hypothesis Hx : Rabs dx<=1. Hypothesis Hy : Rabs dy<=1. Hypothesis Hz : Rabs dz<=1.
Notation "r ~ t" := (ok dx dy dz r t) (at level 70).
Lemma rat3 (n d:big) (r:R) : (0<zz d)%Z -> IZR (zz n) = r*IZR (zz d) -> r ~ trat n d.
Proof. intros H E. replace r with (IZR (zz n)/IZR (zz d)). now apply rat_ok. rewrite E. field. apply IZR_lt in H. lra. Qed.
Lemma lig_ok C E1 b k t cT eT bT kT tT d0 : C ~ cT -> E1 ~ eT -> b ~ bT -> k ~ kT -> t ~ tT -> lig cT eT bT d0 (kT,tT) = true -> 0<=k*C+E1 /\ 0<=IZR (zz d0)/U*(k*C+E1)+b-t*C.
Proof. intros a1 a2 a3 a4 a5 H. unfold lig in H. cbv zeta in H. cbn [fst snd] in H. apply etR in H. destruct H as [H1 H2].
 assert (o1: k*C+E1 ~ tadd (tmul kT cT) eT) by (apply add_ok; auto; apply mul_ok; auto). split. exact (g0_ok dx dy dz _ _ Hx Hy Hz o1 H1).
 refine (g0_ok dx dy dz _ _ Hx Hy Hz _ H2). apply sub_ok; [apply add_ok; auto|]; apply mul_ok; auto. apply cst_ok. Qed.
Lemma lignes_g C E1 b cT eT bT d0 E0 w d s : C ~ cT -> E1 ~ eT -> b ~ bT -> 0<C -> 0<=d -> hs d s -> b = 45/2*(w*C)+3*(w*E1)+E0 -> IZR (zz d0)/U<=d -> ex (lig cT eT bT d0) LgT = true -> 0<=GL C E1 E0 w d s.
Proof. intros a1 a2 a3 C0 dp H Eb D X. apply ex_ok in X. destruct X as (p&I&L). unfold LgT in I. apply in_map_iff in I. destruct I as ([[[a b0] c] e]&E&I).
 assert (K: exists k t, (0<zz b0)%Z /\ (0<zz e)%Z /\ IZR (zz a) = (k+15/2)*IZR (zz b0) /\ IZR (zz c) = t*IZR (zz e) /\ k*d-t<=2*s).
 { cbn [In Lg] in I. unfold Lg in I. cbn [In] in I. 
   destruct I as [I|[I|[I|[I|[I|[I|[I|[]]]]]]]]; injection I; intros; subst a b0 c e.
   - exists (194/25),0. repeat split; try reflexivity. change (IZR (zz 763%bigZ)) with 763. change (IZR (zz 50%bigZ)) with 50. lra. change (IZR (zz 0%bigZ)) with 0. lra. destruct H as [H _]. lra.
   - exists (254/25),(57/100). repeat split; try reflexivity. change (IZR (zz 883%bigZ)) with 883. change (IZR (zz 50%bigZ)) with 50. lra. change (IZR (zz 57%bigZ)) with 57. change (IZR (zz 100%bigZ)) with 100. lra. destruct H as [_ [H _]]. lra.
   - exists (983/50),(6361/1000). repeat split; try reflexivity. change (IZR (zz 679%bigZ)) with 679. change (IZR (zz 25%bigZ)) with 25. lra. change (IZR (zz 6361%bigZ)) with 6361. change (IZR (zz 1000%bigZ)) with 1000. lra. pose proof (hs_v d s (19/10) dp ltac:(lra) H). lra.
   - exists (1487/50),(14993/1000). repeat split; try reflexivity. change (IZR (zz 931%bigZ)) with 931. change (IZR (zz 25%bigZ)) with 25. lra. change (IZR (zz 14993%bigZ)) with 14993. change (IZR (zz 1000%bigZ)) with 1000. lra. pose proof (hs_v d s (23/10) dp ltac:(lra) H). lra.
   - exists 52,(93/2). repeat split; try reflexivity. change (IZR (zz 119%bigZ)) with 119. change (IZR (zz 2%bigZ)) with 2. lra. change (IZR (zz 93%bigZ)) with 93. change (IZR (zz 2%bigZ)) with 2. lra. pose proof (hs_v d s 3 dp ltac:(lra) H). lra.
   - exists (239/2),(1749/8). repeat split; try reflexivity. change (IZR (zz 127%bigZ)) with 127. change (IZR (zz 1%bigZ)) with 1. lra. change (IZR (zz 1749%bigZ)) with 1749. change (IZR (zz 8%bigZ)) with 8. lra. pose proof (hs_v d s (9/2) dp ltac:(lra) H). lra.
   - exists 292,(2021/2). repeat split; try reflexivity. change (IZR (zz 599%bigZ)) with 599. change (IZR (zz 2%bigZ)) with 2. lra. change (IZR (zz 2021%bigZ)) with 2021. change (IZR (zz 2%bigZ)) with 2. lra. pose proof (hs_v d s 7 dp ltac:(lra) H). lra. }
 destruct K as (k&t&b1&e1&e2&e3&e4). subst p. pose proof (rat3 _ _ _ b1 e2) as o4. pose proof (rat3 _ _ _ e1 e3) as o5.
 destruct (lig_ok C E1 b _ _ cT eT bT _ _ d0 a1 a2 a3 o4 o5 L) as [L1 L2]. apply (ligne_g C E1 E0 w d s k t (IZR (zz d0)/U)); auto. subst b. lra. Qed.
End Un.
