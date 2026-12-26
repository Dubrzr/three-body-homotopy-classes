(* Les quatre inegalites de forme, pour tout triangle : s_i = cote/r, somme des s_i^2 = 3 *)
From Coq Require Import Reals ZArith Lra Lia Psatz Bool List. From Bignums Require Import BigZ. Require Import Aff Forme Forme2 Forme3 Forme4. Open Scope R_scope.
Lemma un s : 0<s -> s*s = 1 -> s = 1. Proof. intros S E. assert ((s-1)*(s+1) = 0) by lra. apply Rmult_integral in H. destruct H; lra. Qed.
Lemma tri_max s1 s2 s3 : 0<s1 -> 0<s2 -> 0<s3 -> s1*s1+s2*s2+s3*s3 = 3 -> s1*s1*(s1*s1)+s2*s2*(s2*s2)+s3*s3*(s3*s3)<=9/2 -> Rabs (s2*s2-1)<=Rabs (s1*s1-1) -> Rabs (s3*s3-1)<=Rabs (s1*s1-1) -> But s1 s2 s3.
Proof. intros S1 S2 S3 E C M2 M3. set (x := s1*s1-1) in *. set (y := s2*s2-1) in *. set (z := s3*s3-1) in *. assert (E0: x+y+z = 0) by (unfold x,y,z; lra). assert (C0: x*x+y*y+z*z<=3/2) by (unfold x,y,z; lra).
 destruct (Req_dec x 0) as [X0|X0].
 { rewrite X0,Rabs_R0 in M2,M3. assert (y = 0) by (destruct (Req_dec y 0) as [Y0|Y0]; auto; pose proof (Rabs_pos_lt y Y0); lra). assert (z = 0) by lra. rewrite (un s1 S1),(un s2 S2),(un s3 S3) by (unfold x,y,z in *; lra). unfold But,Concl,cube. rewrite Rinv_1. repeat split; lra. }
 assert (x1: x*x<=1) by (assert (0<=(y-z)*(y-z)) by apply Rle_0_sqr; replace z with (-x-y) in * by lra; nra).
 set (e := Rabs x). set (pos := if Rle_dec 0 x then true else false). assert (Ex: x = sg pos*e). { unfold pos,e,sg. destruct (Rle_dec 0 x). rewrite Rabs_right; lra. rewrite Rabs_left; lra. } assert (e0: 0<e) by now apply Rabs_pos_lt.
 assert (sq: sg pos*sg pos = 1) by (destruct pos; cbn; ring). assert (e1: e<=1). { assert (e*e<=1) by (replace (e*e) with (sg pos*sg pos*(e*e)) by (rewrite sq; ring); replace (sg pos*sg pos*(e*e)) with (x*x) by (rewrite Ex; ring); exact x1). nra. }
 set (t := -(sg pos*y)/e). assert (Ty: y = -(sg pos*(t*e))). { unfold t. replace (sg pos*(-(sg pos*y)/e*e)) with (-(sg pos*sg pos*y)) by (field; lra). rewrite sq. ring. } assert (Tz: z = -(sg pos*((1-t)*e))) by (replace z with (-x-y) by lra; rewrite Ex,Ty; ring).
 assert (ay: Rabs y = Rabs t*e). { rewrite Ty,Rabs_Ropp,!Rabs_mult. rewrite (Rabs_right e) by lra. replace (Rabs (sg pos)) with 1 by (destruct pos; cbn [sg]; [rewrite Rabs_right; lra|rewrite Rabs_left; lra]). ring. }
 assert (az: Rabs z = Rabs (1-t)*e). { rewrite Tz,Rabs_Ropp,!Rabs_mult. rewrite (Rabs_right e) by lra. replace (Rabs (sg pos)) with 1 by (destruct pos; cbn [sg]; [rewrite Rabs_right; lra|rewrite Rabs_left; lra]). ring. }
 fold e in M2,M3. rewrite ay in M2. rewrite az in M3. assert (t1: Rabs t<=1) by (apply (Rmult_le_reg_r e); lra). assert (t2: Rabs (1-t)<=1) by (apply (Rmult_le_reg_r e); lra). assert (T: 0<=t<=1). { split. pose proof (Rle_abs (1-t)). lra. pose proof (Rle_abs t). lra. }
 assert (Cn: e*e*(1+t*t+(1-t)*(1-t))<=3/2). { replace (e*e*(1+t*t+(1-t)*(1-t))) with (sg pos*sg pos*(e*e)+sg pos*sg pos*(t*e*(t*e))+sg pos*sg pos*((1-t)*e*((1-t)*e))) by (rewrite sq; ring). apply Rle_trans with (2 := C0). right. rewrite Ex,Ty,Tz. ring. }
 destruct (Rle_dec (s1*s1) (1/9)) as [P|P]. { now apply petit. } apply Rnot_le_lt in P. assert (N: pos = false -> 1/9<=1-e). { intro F. rewrite F in Ex. cbn [sg] in Ex. unfold x in Ex. lra. }
 destruct (Rle_dec t (1/2)) as [H|H].
 - apply (alg pos e t s1 s2 s3); auto; try lra; unfold x,y,z in *; lra.
 - apply But_t. apply (alg pos e (1-t) s1 s3 s2); auto; try lra; replace (1-(1-t)) with t by ring; unfold x,y,z in *; lra. Qed.
Theorem forme s1 s2 s3 : 0<s1 -> 0<s2 -> 0<s3 -> s1*s1+s2*s2+s3*s3 = 3 -> s1*s1*(s1*s1)+s2*s2*(s2*s2)+s3*s3*(s3*s3)<=9/2 -> But s1 s2 s3.
Proof. intros S1 S2 S3 E C. set (a := Rabs (s1*s1-1)). set (b := Rabs (s2*s2-1)). set (c := Rabs (s3*s3-1)).
 assert (Kc: a<=c -> b<=c -> But s1 s2 s3). { intros A B. assert (K: But s3 s1 s2) by (apply tri_max; auto; lra). apply But_s in K. now apply But_t in K. }
 destruct (Rle_dec b a) as [H1|H1]; [destruct (Rle_dec c a) as [H2|H2]|destruct (Rle_dec c b) as [H3|H3]].
 - now apply tri_max. - apply Kc; lra. - apply But_s. apply tri_max; auto; try lra; fold a b c; lra. - apply Kc; lra. Qed.
