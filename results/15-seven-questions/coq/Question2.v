(* QUESTION 2 of Hristov, Hristova, Montgomery and Trettel (arXiv 2612.31057, December 2026): "Is every periodic brake orbit linearly unstable?"
   Answer: no. For the masses 8, 12, 15 there is a planar motion, without collision, which starts at rest, is periodic, and whose multipliers all lie on the unit circle.
   The definitions are in Statement15.v. The theorem is question_2, at the end of this file. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen5 Pas2 Boule2 Champ2 Flot2 Flot3 Chaine2 Long2 Dep2 Etats2 Inv2 Nomb2 Rel2 Iner2 Mult2 Tot2 Statement15. Import ListNotations. Open Scope R_scope.
Definition somz (l:list BigZ.t) : Z := fold_right (fun a s => (BigZ.to_Z a+s)%Z) 0%Z l.
Lemma duree_z l : duree l = 31/32*(IZR (somz l)/IZR (2^48)).
Proof. induction l as [|a l IH]. unfold duree,somz; cbn [fold_right]. unfold Rdiv. ring. unfold duree,somz in *. cbn [fold_right]. rewrite IH,plus_IZR. unfold TT,sig,HH. field. apply not_0_IZR. lia. Qed.
Lemma duree_l : duree lpas = 31/32*(195220621139600/281474976710656).
Proof. rewrite duree_z. replace (somz lpas) with 195220621139600%Z by (vm_compute; reflexivity). reflexivity. Qed.
Lemma dp : 0<duree lpas. Proof. rewrite duree_l. lra. Qed.
Lemma unP : Num.un P = IZR (2^200). Proof. unfold Num.un. apply (f_equal IZR). vm_compute. reflexivity. Qed.
Lemma petit_ : q (cY etat_0) <= /10^30.
Proof. unfold q. replace (BigZ.to_Z (cY etat_0)) with (2^70)%Z by (vm_compute; reflexivity). rewrite unP. replace (/10^30) with (/IZR (10^30)) by (f_equal; rewrite pow_IZR; reflexivity).
 apply Rmult_le_reg_r with (IZR (2^200)). apply IZR_lt; lia. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by (apply not_0_IZR; lia). apply Rmult_le_reg_l with (IZR (10^30)). apply IZR_lt; lia. rewrite <- Rmult_assoc,Rinv_r,Rmult_1_l by (apply not_0_IZR; lia). rewrite <- mult_IZR. apply IZR_le. vm_compute. discriminate. Qed.
Lemma qz_ k n : BigZ.to_Z (nz k (cc etat_0)) = n -> vc etat_0 k = IZR n/IZR (2^200).
Proof. intro H. unfold vc,q. rewrite H,unP. reflexivity. Qed.
(* the number a+ib runs over the multipliers: all of them have modulus 1, and their real part is 1 or one of two numbers c1 < c2 strictly between -1 and 1.
   The last line locates the motion: its period, and the triangle from which it starts. *)
Theorem question_2 : exists (q:motion)(T:R), 0<T /\ (forall t, newton 8 12 15 q t) /\ at_rest q 0 /\ ~aligned q 0 /\ (forall t, same_state q (t+T) t) /\
 (exists c1 c2, -7327/10000 < c1 < -7326/10000 /\ 4010/10000 < c2 < 4011/10000 /\ forall a b, multiplier 8 12 15 q T a b -> a^2+b^2 = 1 /\ (a = 1 \/ a = c1 \/ a = c2)) /\
 (Rabs (T-1.343778256519)<=/10^12 /\ Rabs (x2 q 0-x1 q 0+1)<=/10^12 /\ y2 q 0 = y1 q 0 /\ Rabs (x1 q 0-x3 q 0+0.713400890599)<=/10^12 /\ Rabs (y1 q 0-y3 q 0+0.195259568133)<=/10^12).
Proof. destruct (orbite_ex etat_0 etat_8 lpas J8 w_0 w_8 tout_ ex_ok_ dep0 st_ok_ dp) as [Q [p [pT O]]]. exists (mv Q),(duree lpas+duree lpas). split. pose proof dp; lra. split. exact (newton_ _ _ _ _ _ O). split. exact (arret_0 _ _ _ _ _ O). split. exact (non_alignes _ _ _ _ _ O). split. exact (periode_ _ _ _ _ _ O). split. exact (mult_ _ _ _ _ _ O).
 destruct O as [_ _ _ hQ0 _ _ _ _ _ _ hy hpos _ _]. pose proof petit_ as E. assert (T30: /10^30<=/10^13) by (apply Rinv_le_contravar; [apply pow_lt; lra|apply Rle_pow; [lra|lia]]).
 pose proof (hpos 0%nat ltac:(lia)) as h0. pose proof (hpos 1%nat ltac:(lia)) as h1. pose proof (hpos 2%nat ltac:(lia)) as h2.
 rewrite (qz_ 0 (-1146391031912245812487286763076769261967711499253736131403640)) in h0 by (vm_compute; reflexivity). rewrite (qz_ 1 (-313770028538417664168982598490793675466836476060665259770564)) in h1 by (vm_compute; reflexivity). rewrite (qz_ 2 (-1606938044258989486828425597964930768650961105412105974912435)) in h2 by (vm_compute; reflexivity).
 replace (IZR (2^200)) with 1606938044258990275541962092341162602522202993782792835301376 in h0,h1,h2 by reflexivity.
 rewrite duree_l. cbn [x1 y1 x2 y2 x3 y3 mv]. unfold lc. rewrite !hQ0 by lia. cbn [full]. rewrite hy. apply Rabs_le_between in h0,h1,h2.
 replace (/10^12) with (1/1000000000000) by (cbn; field). replace (/10^13) with (1/10000000000000) in T30 by (cbn; field). repeat split; try apply Rabs_le; lra. Qed.
