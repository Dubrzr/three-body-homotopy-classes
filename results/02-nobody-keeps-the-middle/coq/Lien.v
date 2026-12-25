(* NN est bien une forme quadratique en P ; conclusion : NN >= 0 et BB >= 0 pour des reels. *)
From Coq Require Import Reals ZArith List Bool Lra Lia Psatz Ring_polynom.
Require Import Moteur Certificat Cle Quotients Red Det1 Det2. Import ListNotations. Open Scope R_scope.
Definition rP (r:nat->R) (a b c:R) (n:nat) : R := match n with 6 => a | 7 => b | 8 => c | _ => r n end%nat.
Definition v16 (n:nat) : Po := pvar (Pos.of_succ_nat n).
Definition vP (a b c:Z) (n:nat) : Po := match n with 6 => Pc a | 7 => Pc b | 8 => Pc c | _ => v16 n end%nat.
Definition quadpol : Po := let f := fun a b c => co (vP a b c) NN in let v := v16 in
  let a := f 1%Z 0%Z 0%Z in let b := f 0%Z 1%Z 0%Z in let c := f 0%Z 0%Z 1%Z in
  psub (co v NN) (padd (padd (padd (pmul a (pmul (v 6%nat) (v 6%nat))) (pmul b (pmul (v 7%nat) (v 7%nat)))) (pmul c (pmul (v 8%nat) (v 8%nat))))
  (padd (padd (pmul (psub (psub (f 1%Z 1%Z 0%Z) a) b) (pmul (v 6%nat) (v 7%nat))) (pmul (psub (psub (f 1%Z 0%Z 1%Z) a) c) (pmul (v 6%nat) (v 8%nat)))) (pmul (psub (psub (f 0%Z 1%Z 1%Z) b) c) (pmul (v 7%nat) (v 8%nat))))).
Lemma quadzero : zero quadpol = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
Definition lr (r:nat->R) := map r (seq 0 16).
Ltac cas16 n := do 16 (destruct n as [|n]; [try reflexivity|]).
(* seules les variables 0..15 apparaissent *)
Fixpoint borne (e:ex) : bool := match e with C _ => true | V n => Nat.ltb n 16 | Ad a b|Su a b|Mu a b => borne a && borne b end.
Lemma re_ext16 r r' e : borne e = true -> (forall n, (n<16)%nat -> r n = r' n) -> re r e = re r' e.
Proof. intros B H; induction e; simpl in *; try (apply andb_prop in B as [B1 B2]; rewrite IHe1, IHe2; auto; fail); auto. apply H. now apply Nat.ltb_lt. Qed.
Lemma bNN : borne NN = true. Proof. vm_compute; reflexivity. Qed.
Lemma bBB : borne BB = true. Proof. vm_compute; reflexivity. Qed.
Ltac p16 := let n := fresh in let H := fresh in intros n H; do 16 (destruct n as [|n]; [cbn [vP rP]; unfold v16; simpl Pos.of_succ_nat; rewrite ?ev_var, ?ev_c; reflexivity|]); exfalso; lia.
Lemma quad r : re r NN = re (rP r 1 0 0) NN * (r 6%nat)^2 + re (rP r 0 1 0) NN * (r 7%nat)^2 + re (rP r 0 0 1) NN * (r 8%nat)^2
  + (re (rP r 1 1 0) NN - re (rP r 1 0 0) NN - re (rP r 0 1 0) NN) * (r 6%nat * r 7%nat)
  + (re (rP r 1 0 1) NN - re (rP r 1 0 0) NN - re (rP r 0 0 1) NN) * (r 6%nat * r 8%nat)
  + (re (rP r 0 1 1) NN - re (rP r 0 1 0) NN - re (rP r 0 0 1) NN) * (r 7%nat * r 8%nat).
Proof. pose proof (zero_ok _ (lr r) quadzero) as Z0. unfold quadpol in Z0. cbv zeta in Z0.
 rewrite ?ev_sub, ?ev_add, ?ev_mul, ?ev_sub in Z0. rewrite !co_ok in Z0.
 rewrite (re_ext16 _ r NN bNN) in Z0 by p16.
 rewrite (re_ext16 (fun n => ev (lr r) (vP 1 0 0 n)) (rP r 1 0 0) NN bNN) in Z0 by p16.
 rewrite (re_ext16 (fun n => ev (lr r) (vP 0 1 0 n)) (rP r 0 1 0) NN bNN) in Z0 by p16.
 rewrite (re_ext16 (fun n => ev (lr r) (vP 0 0 1 n)) (rP r 0 0 1) NN bNN) in Z0 by p16.
 rewrite (re_ext16 (fun n => ev (lr r) (vP 1 1 0 n)) (rP r 1 1 0) NN bNN) in Z0 by p16.
 rewrite (re_ext16 (fun n => ev (lr r) (vP 1 0 1 n)) (rP r 1 0 1) NN bNN) in Z0 by p16.
 rewrite (re_ext16 (fun n => ev (lr r) (vP 0 1 1 n)) (rP r 0 1 1) NN bNN) in Z0 by p16.
 replace (ev (lr r) (v16 6)) with (r 6%nat) in Z0 by (unfold v16; simpl Pos.of_succ_nat; rewrite ev_var; reflexivity).
 replace (ev (lr r) (v16 7)) with (r 7%nat) in Z0 by (unfold v16; simpl Pos.of_succ_nat; rewrite ev_var; reflexivity).
 replace (ev (lr r) (v16 8)) with (r 8%nat) in Z0 by (unfold v16; simpl Pos.of_succ_nat; rewrite ev_var; reflexivity).
 lra. Qed.

(* critere de Sylvester, a la main *)
Lemma sylv a b c d e f x y z : 0 < a -> 0 < a*c-e*e -> 0 <= a*(b*c-f*f)-d*(d*c-f*e)+e*(d*f-b*e) -> 0 <= a*x*x+b*y*y+c*z*z+2*d*x*y+2*e*x*z+2*f*y*z.
Proof. intros Ha Hm Hd. set (m := a*c-e*e) in *. set (D := a*(b*c-f*f)-d*(d*c-f*e)+e*(d*f-b*e)) in *. set (q := a*x*x+b*y*y+c*z*z+2*d*x*y+2*e*x*z+2*f*y*z).
 assert (I: a*m*q = m*(a*x+d*y+e*z)^2 + (m*z+(a*f-d*e)*y)^2 + a*D*y^2) by (unfold q,m,D; ring).
 assert (0 <= a*m*q). { rewrite I. pose proof (pow2_ge_0 (a*x+d*y+e*z)). pose proof (pow2_ge_0 (m*z+(a*f-d*e)*y)). pose proof (pow2_ge_0 y). assert (0<=m*(a*x+d*y+e*z)^2) by (apply Rmult_le_pos; lra). assert (0<=a*D*y^2) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra). lra. }
 assert (0 < a*m) by (apply Rmult_lt_0_compat; auto). destruct (Rle_or_lt 0 q); auto. exfalso. nra. Qed.

Section Cone.
Variables (u:nat->Po) (par:nat->ex) (l:list R) (r:nat->R).
Hypothesis H15 : forall a b c n, (n<16)%nat -> ev l (env u par a b c n) = rP r (IZR a) (IZR b) (IZR c) n.
Hypothesis Hl : ok bl l.
Lemma cone m : m = matr u par -> strict bl (maa m) = true -> strict bl (mi2 m) = true -> 0 <= ev l (det m) -> 0 <= re r NN.
Proof. intros E H1 H2 H3. apply (strict_ok _ _ _ Hl) in H1. apply (strict_ok _ _ _ Hl) in H2.
 assert (F: forall a b c, ev l (co (env u par a b c) NN) = re (rP r (IZR a) (IZR b) (IZR c)) NN) by (intros; rewrite co_ok; apply re_ext16; [apply bNN|apply H15]).
 unfold mi2 in H2. rewrite E in *. unfold det, matr in *. cbv zeta in *. cbn [maa mbb mcc mab mac mbc] in *.
 rewrite ?ev_sub, ?ev_add, ?ev_mul, ?ev_sub, ?ev_mul, ?ev_c, ?ev_sub, ?ev_mul, ?ev_c, ?ev_sub, ?F in *.
 rewrite quad. pose proof (sylv _ _ _ _ _ _ (r 6%nat) (r 7%nat) (r 8%nat) H1 H2 H3). lra. Qed.
End Cone.

(* valeurs reelles des parametres du cas general et du cas egal *)
Definition st (t1 t2 t3 u1 u2 u3 P1 P2 P3:R) (par:nat->ex) (n:nat) : R := let e := fun n => match n with 0=>t1|1=>t2|2=>t3|3=>u1|4=>u2|5=>u3|6=>P1|7=>P2|8=>P3|_=>0%R end%nat in
  match n with 9|10|11|12|13|14|15 => re e (par n) | _ => e n end%nat.
Ltac envt := let n := fresh in let H := fresh in intros ? ? ? n H; do 16 (destruct n as [|n]; [cbn [env rP st gen ega hh u1 u2 u3]; rewrite ?co_ok; cbn [re]; unfold uC1,uC2,uE,sum3,X; rewrite ?ev_add, ?ev_var, ?ev_c; cbn; try reflexivity; try ring|]); exfalso; lia.
Theorem cle_gen t1 t2 t3 u1 u2 u3 P1 P2 P3 : 0<t1 -> 0<t2 -> 0<t3 -> 0<u1 -> 0<u2 -> 0<u3 -> u2<=u1 -> u3<=u1 ->
  let r := st t1 t2 t3 u1 u2 u3 P1 P2 P3 gen in 0 <= re r NN /\ 0 <= re r BB.
Proof. intros H1 H2 H3 Hu1 Hu2 Hu3 L2 L3 r. destruct (Rle_dec u3 u2) as [L|L].
 - set (l := [t1;t2;t3;u1-u2;u2-u3;u3]). assert (Hl: ok bl l) by (unfold bl,l; repeat apply Forall2_cons; try apply Forall2_nil; split; intros; try lra; discriminate).
   assert (Hr: forall a b c n, (n<16)%nat -> ev l (env uC1 gen a b c n) = rP r (IZR a) (IZR b) (IZR c) n) by (unfold r, l; envt).
   pose proof tC1 as T. apply andb_prop in T as [T T3]. apply andb_prop in T as [T1 T2]. split.
   + apply (cone uC1 gen l r Hr Hl _ eC1 T1 T2). apply (dC1 l Hl); unfold X,l; rewrite ev_var; cbn; lra.
   + apply (nonneg_ok _ _ _ Hl) in T3. rewrite co_ok, (re_ext16 _ (rP r 0 0 0) _ bBB (Hr 0%Z 0%Z 0%Z)) in T3. exact T3.
 - set (l := [t1;t2;t3;u1-u3;u3-u2;u2]). assert (Hl: ok bl l) by (unfold bl,l; repeat apply Forall2_cons; try apply Forall2_nil; split; intros; try lra; discriminate).
   assert (Hr: forall a b c n, (n<16)%nat -> ev l (env uC2 gen a b c n) = rP r (IZR a) (IZR b) (IZR c) n) by (unfold r, l; envt).
   pose proof tC2 as T. apply andb_prop in T as [T T3]. apply andb_prop in T as [T1 T2]. split.
   + apply (cone uC2 gen l r Hr Hl _ eC2 T1 T2). apply (dC2 l Hl); unfold X,l; rewrite ev_var; cbn; lra.
   + apply (amgm_ok _ _ _ _ _ _ Hl) in T3. rewrite co_ok, (re_ext16 _ (rP r 0 0 0) _ bBB (Hr 0%Z 0%Z 0%Z)) in T3. exact T3. Qed.
Theorem cle_ega t1 t2 t3 P1 P2 P3 : 0<t1 -> 0<t2 -> 0<t3 -> let r := st t1 t2 t3 1 1 1 P1 P2 P3 ega in 0 <= re r NN /\ 0 <= re r BB.
Proof. intros H1 H2 H3 r. set (l := [t1;t2;t3;1;1;1]). assert (Hl: ok bl l) by (unfold bl,l; repeat apply Forall2_cons; try apply Forall2_nil; split; intros; lra).
   assert (Hr: forall a b c n, (n<16)%nat -> ev l (env uE ega a b c n) = rP r (IZR a) (IZR b) (IZR c) n) by (unfold r, l; envt).
   pose proof tE as T. apply andb_prop in T as [T T4]. apply andb_prop in T as [T T3]. apply andb_prop in T as [T1 T2]. split.
   + apply (cone uE ega l r Hr Hl _ eE T1 T2). apply (nonneg_ok _ _ _ Hl T3).
   + apply (nonneg_ok _ _ _ Hl) in T4. rewrite co_ok, (re_ext16 _ (rP r 0 0 0) _ bBB (Hr 0%Z 0%Z 0%Z)) in T4. exact T4. Qed.
