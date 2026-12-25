(* Polynomes a coefficients entiers (forme de Horner de la tactique ring) : calcul et tests de positivite, prouves corrects. *)
From Coq Require Import Reals ZArith List Bool Lia Lra Psatz Ring_polynom Ring_theory InitialRing Setoid BinList Morphisms.
Import ListNotations.
Open Scope R_scope.

Definition RS := Eqsth R.
Definition RE := Eq_ext Rplus Rmult Ropp.
Definition RA := Rth_ARth RS RE RTheory.
Lemma IZRm : ring_morph 0 1 Rplus Rmult Rminus Ropp (@eq R) 0%Z 1%Z Z.add Z.mul Z.sub Z.opp Z.eqb IZR.
Proof. constructor; intros; auto using plus_IZR, mult_IZR, minus_IZR, opp_IZR. apply Z.eqb_eq in H; now subst. Qed.

Notation Po := (Pol Z).
Definition padd : Po -> Po -> Po := @Padd Z 0%Z Z.add Z.eqb.
Definition psub : Po -> Po -> Po := @Psub Z 0%Z Z.add Z.sub Z.opp Z.eqb.
Definition pmul : Po -> Po -> Po := @Pmul Z 0%Z 1%Z Z.add Z.mul Z.eqb.
Definition pvar : positive -> Po := mk_X 0%Z 1%Z.
Definition ev (l:list R) (p:Po) : R := Pphi 0 Rplus Rmult IZR l p.

Lemma ev_add l p q : ev l (padd p q) = ev l p + ev l q.
Proof. apply (Padd_ok RS RE RA IZRm). Qed.
Lemma ev_sub l p q : ev l (psub p q) = ev l p - ev l q.
Proof. apply (Psub_ok RS RE RA IZRm). Qed.
Lemma ev_mul l p q : ev l (pmul p q) = ev l p * ev l q.
Proof. apply (Pmul_ok RS RE RA IZRm). Qed.
Lemma ev_var l i : ev l (pvar i) = BinList.nth 0 i l.
Proof. symmetry. apply (mkX_ok RS RE RA IZRm). Qed.
Lemma ev_c l c : ev l (Pc c) = IZR c. Proof. reflexivity. Qed.

(* expressions ; elles se lisent comme un reel, et se calculent comme un polynome apres substitution des variables *)
Inductive ex := C (z:Z) | V (n:nat) | Ad (a b:ex) | Su (a b:ex) | Mu (a b:ex).
Fixpoint re (r:nat->R) e : R := match e with C z => IZR z | V n => r n | Ad a b => re r a + re r b | Su a b => re r a - re r b | Mu a b => re r a * re r b end.
Fixpoint co (r:nat->Po) e : Po := match e with C z => Pc z | V n => r n | Ad a b => padd (co r a) (co r b) | Su a b => psub (co r a) (co r b) | Mu a b => pmul (co r a) (co r b) end.
Lemma co_ok l r e : ev l (co r e) = re (fun n => ev l (r n)) e.
Proof. induction e; simpl; rewrite ?ev_add, ?ev_sub, ?ev_mul, ?IHe1, ?IHe2; reflexivity. Qed.
Lemma re_ext r r' e : (forall n, r n = r' n) -> re r e = re r' e.
Proof. intro H; induction e; simpl; rewrite ?IHe1, ?IHe2, ?H; reflexivity. Qed.

Fixpoint nonneg (p:Po) : bool := match p with Pc c => (0 <=? c)%Z | Pinj _ q => nonneg q | PX q _ r => nonneg q && nonneg r end.
(* bl : variables strictement positives ; les autres sont positives ou nulles *)
Fixpoint strict (bl:list bool) (p:Po) : bool := match p with Pc c => (0 <? c)%Z | Pinj j q => strict (jump j bl) q
  | PX q _ r => nonneg q && nonneg r && (strict (List.tl bl) r || (List.hd false bl && strict bl q)) end.
Fixpoint zero (p:Po) : bool := match p with Pc c => (c =? 0)%Z | Pinj _ q => zero q | PX q _ r => zero q && zero r end.
Definition ok (bl:list bool) (l:list R) := Forall2 (fun b x => 0 <= x /\ (b = true -> 0 < x)) bl l.
Lemma ok_tl bl l : ok bl l -> ok (List.tl bl) (List.tl l). Proof. intros H; destruct H; simpl; auto; constructor. Qed.
Lemma ok_jump j : forall bl l, ok bl l -> ok (jump j bl) (jump j l).
Proof. induction j; intros; simpl; auto using ok_tl. Qed.
Lemma ok_hd bl l : ok bl l -> 0 <= List.hd 0 l /\ (List.hd false bl = true -> 0 < List.hd 0 l).
Proof. intros H; destruct H; simpl; [split; [lra|discriminate]|auto]. Qed.
Lemma pp_nn x i : 0 <= x -> 0 <= pow_pos Rmult x i.
Proof. intro. induction i; simpl; auto; repeat apply Rmult_le_pos; auto. Qed.
Lemma pp_pos x i : 0 < x -> 0 < pow_pos Rmult x i.
Proof. intro. induction i; simpl; auto; repeat apply Rmult_lt_0_compat; auto. Qed.
Lemma nonneg_ok p : forall bl l, ok bl l -> nonneg p = true -> 0 <= ev l p.
Proof. induction p; intros bl l H E; simpl in *.
 - change (0 <= IZR c). apply IZR_le. now apply Z.leb_le.
 - apply (IHp _ _ (ok_jump p bl l H) E).
 - apply andb_prop in E as [E1 E2]. change (0 <= ev l p1 * pow_pos Rmult (List.hd 0 l) p2 + ev (List.tl l) p3).
   pose proof (IHp1 _ _ H E1). pose proof (IHp2 _ _ (ok_tl _ _ H) E2). pose proof (pp_nn _ p2 (proj1 (ok_hd _ _ H))). nra. Qed.
Lemma strict_ok p : forall bl l, ok bl l -> strict bl p = true -> 0 < ev l p.
Proof. induction p; intros bl l H E; simpl in *.
 - change (0 < IZR c). apply IZR_lt. now apply Z.ltb_lt.
 - apply (IHp _ _ (ok_jump p bl l H) E).
 - apply andb_prop in E as [E0 E]. apply andb_prop in E0 as [E1 E2]. change (0 < ev l p1 * pow_pos Rmult (List.hd 0 l) p2 + ev (List.tl l) p3).
   pose proof (nonneg_ok _ _ _ H E1). pose proof (nonneg_ok _ _ _ (ok_tl _ _ H) E2). pose proof (pp_nn _ p2 (proj1 (ok_hd _ _ H))).
   apply orb_prop in E as [E|E]. + pose proof (IHp2 _ _ (ok_tl _ _ H) E). nra.
   + apply andb_prop in E as [Ea Eb]. pose proof (IHp1 _ _ H Eb). pose proof (pp_pos _ p2 (proj2 (ok_hd _ _ H) Ea)). nra. Qed.
Lemma zero_ok p : forall l, zero p = true -> ev l p = 0.
Proof. induction p; intros l E; simpl in *.
 - apply Z.eqb_eq in E; subst; reflexivity.
 - apply (IHp (jump p l) E).
 - apply andb_prop in E as [E1 E2]. change (ev l p1 * pow_pos Rmult (List.hd 0 l) p2 + ev (List.tl l) p3 = 0). rewrite IHp1, IHp2; auto; ring. Qed.

(* moyenne arithmetique, moyenne geometrique, avec poids entiers *)
Lemma amgm_unit a b p q : 0 < a -> 0 < b -> INR p * a + INR q * b = INR (p+q) -> a^p * b^q <= 1.
Proof. intros Ha Hb E.
 assert (K: forall n x, 0 < x -> x^n <= exp (INR n * (x-1))).
 { intros n x Hx. induction n. - simpl; rewrite Rmult_0_l, exp_0; lra.
   - rewrite S_INR, Rmult_plus_distr_r, exp_plus, Rmult_1_l. simpl. rewrite Rmult_comm. apply Rmult_le_compat; auto using pow_le, Rlt_le.
     pose proof (exp_ineq1_le (x-1)). lra. }
 apply Rle_trans with (exp (INR p*(a-1)) * exp (INR q*(b-1))).
 - apply Rmult_le_compat; auto using pow_le, Rlt_le.
 - rewrite <- exp_plus. replace (INR p*(a-1)+INR q*(b-1)) with 0. rewrite exp_0; lra. rewrite plus_INR in E. lra. Qed.
Lemma amgm X Y Z c1 c2 w p q : (0<p)%nat -> (0<q)%nat -> 0<=X -> 0<=Y -> 0<=Z -> 0<c1 -> 0<c2 -> 0<w ->
  Z^(p+q) = X^p*Y^q -> w^(p+q) * (INR p^p * INR q^q) <= INR (p+q)^(p+q) * (c1^p*c2^q) -> w*Z <= c1*X+c2*Y.
Proof. intros Hp Hq HX HY HZ H1 H2 Hw E K.
 destruct (Req_dec Z 0) as [->|NZ]. { assert (0<=c1*X) by nra. nra. }
 assert (PZ: 0<Z) by lra. assert (0 < X^p*Y^q) by (rewrite <- E; now apply pow_lt).
 assert (NX: X<>0) by (intros ->; rewrite pow_i in H by lia; lra). assert (NY: Y<>0) by (intros ->; rewrite (pow_i q) in H by lia; lra).
 assert (Xp: 0<X) by lra. assert (Yp: 0<Y) by lra.
 assert (Pp: 0<INR p) by (apply lt_0_INR; lia). assert (Qp: 0<INR q) by (apply lt_0_INR; lia). assert (Np: 0<INR (p+q)) by (apply lt_0_INR; lia).
 set (M := c1*X+c2*Y). assert (HM: 0<M) by (unfold M; nra).
 set (n := INR (p+q)) in *.
 pose proof (amgm_unit (n*c1*X/(INR p*M)) (n*c2*Y/(INR q*M)) p q) as U.
 assert (U': (n*c1*X/(INR p*M))^p * (n*c2*Y/(INR q*M))^q <= 1).
 { apply U. - apply Rdiv_lt_0_compat; repeat apply Rmult_lt_0_compat; auto. - apply Rdiv_lt_0_compat; repeat apply Rmult_lt_0_compat; auto.
   - fold n. unfold M. field. repeat split; try lra. fold M; lra. }
 assert (D: (n*c1*X/(INR p*M))^p * (n*c2*Y/(INR q*M))^q = (n^(p+q)*(c1^p*c2^q)*Z^(p+q))/((INR p^p*INR q^q)*M^(p+q))).
 { rewrite E. unfold Rdiv. rewrite !Rpow_mult_distr, !pow_inv, !Rpow_mult_distr, !pow_add. field. repeat split; apply pow_nonzero; lra. }
 rewrite D in U'. assert (Dp: 0 < (INR p^p*INR q^q)*M^(p+q)) by (repeat apply Rmult_lt_0_compat; now apply pow_lt).
 apply (Rmult_le_compat_r _ _ _ (Rlt_le _ _ Dp)) in U'. unfold Rdiv in U'. rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l in U' by lra.
 assert (Q: 0 < INR p^p*INR q^q) by (apply Rmult_lt_0_compat; now apply pow_lt).
 assert (F: (w*Z)^(p+q) <= M^(p+q)).
 { rewrite Rpow_mult_distr. apply Rmult_le_reg_l with (INR p^p*INR q^q); auto. eapply Rle_trans; [|exact U'].
   assert (0 < Z^(p+q)) by now apply pow_lt. replace (INR p^p*INR q^q*(w^(p+q)*Z^(p+q))) with (w^(p+q)*(INR p^p*INR q^q)*Z^(p+q)) by ring. apply Rmult_le_compat_r; lra. }
 destruct (Rle_or_lt (w*Z) M); auto. exfalso. assert (M^(p+q) < (w*Z)^(p+q)). { apply Rpow_lt_compat || idtac. revert H0. intro L. clear -L HM Hp. induction (p+q)%nat eqn:G. lia. destruct n. simpl; lra. 
   assert (forall k, M^(S k) < (w*Z)^(S k)). { induction k. simpl; lra. simpl in *. apply Rmult_le_0_lt_compat; try lra. assert (0<=M^k) by (apply pow_le; lra). nra. } apply H. } lra. Qed.

(* un monome x^e, exposants dans l'ordre des variables *)
Fixpoint pw (x:Po) (n:nat) : Po := match n with O => Pc 1%Z | S O => x | S n => pmul x (pw x n) end.
Fixpoint mono (i:positive) (e:list nat) : Po := match e with nil => Pc 1%Z | n::e => pmul (pw (pvar i) n) (mono (Pos.succ i) e) end.
Fixpoint rmono (l:list R) (i:positive) (e:list nat) : R := match e with nil => 1 | n::e => (BinList.nth 0 i l)^n * rmono l (Pos.succ i) e end.
Lemma pw_ok l x n : ev l (pw x n) = ev l x ^ n.
Proof. induction n. reflexivity. destruct n. simpl; ring. change (pw x (S (S n))) with (pmul x (pw x (S n))). rewrite ev_mul, IHn. reflexivity. Qed.
Lemma mono_ok l e : forall i, ev l (mono i e) = rmono l i e.
Proof. induction e; intro i; simpl. reflexivity. rewrite ev_mul, pw_ok, ev_var, IHe. reflexivity. Qed.
Lemma nth_nn l i : Forall (fun x => 0<=x) l -> 0 <= BinList.nth 0 i l.
Proof. revert l. assert (T: forall l, Forall (fun x => 0<=x) l -> Forall (fun x=>0<=x) (List.tl l)) by (intros l H; destruct H; simpl; auto).
 assert (J: forall j l, Forall (fun x => 0<=x) l -> Forall (fun x=>0<=x) (jump j l)) by (induction j; simpl; auto).
 induction i; simpl; auto. intros l H; destruct H; simpl; lra. Qed.
Lemma rmono_nn l e : Forall (fun x => 0<=x) l -> forall i, 0 <= rmono l i e.
Proof. intro H; induction e; intro i; simpl. lra. apply Rmult_le_pos; auto. apply pow_le, nth_nn; auto. Qed.

Record cert := K { ce:list nat; ce1:list nat; ce2:list nat; cp:nat; cq:nat; cc1:Z; cc2:Z; cw:Z }.
Fixpoint expo (p q:nat) (e e1 e2:list nat) : bool := match e,e1,e2 with nil,nil,nil => true | a::e,b::e1,c::e2 => Nat.eqb ((p+q)*a) (p*b+q*c) && expo p q e e1 e2 | _,_,_ => false end.
Definition cbon (k:cert) : bool := let p := cp k in let q := cq k in
  Nat.ltb 0 p && Nat.ltb 0 q && expo p q (ce k) (ce1 k) (ce2 k) && (0 <? cc1 k)%Z && (0 <? cc2 k)%Z && (0 <? cw k)%Z &&
  ((cw k)^Z.of_nat (p+q) * (Z.of_nat p^Z.of_nat p * Z.of_nat q^Z.of_nat q) <=? Z.of_nat (p+q)^Z.of_nat (p+q) * ((cc1 k)^Z.of_nat p * (cc2 k)^Z.of_nat q))%Z.
Definition cpol (k:cert) : Po := psub (padd (pmul (Pc (cc1 k)) (mono 1 (ce1 k))) (pmul (Pc (cc2 k)) (mono 1 (ce2 k)))) (pmul (Pc (cw k)) (mono 1 (ce k))).
Lemma expo_ok l p q e : forall e1 e2 i, expo p q e e1 e2 = true -> (rmono l i e)^(p+q) = (rmono l i e1)^p * (rmono l i e2)^q.
Proof. induction e; intros [|b e1] [|c e2] i H; simpl in H; try discriminate.
 - simpl. rewrite !pow1. ring.
 - apply andb_prop in H as [H H']. apply Nat.eqb_eq in H. simpl. rewrite !Rpow_mult_distr, (IHe _ _ _ H'), <- !pow_mult.
   replace (a*(p+q))%nat with (b*p+c*q)%nat by lia. rewrite pow_add. ring. Qed.
Lemma zp z n : IZR (z ^ Z.of_nat n) = IZR z ^ n. Proof. symmetry. apply pow_IZR. Qed.
Lemma cbon_ok l k : Forall (fun x=>0<=x) l -> cbon k = true -> 0 <= ev l (cpol k).
Proof. intros H E. unfold cbon in E. repeat (apply andb_prop in E; destruct E as [E ?]). apply Nat.ltb_lt in E. apply Nat.ltb_lt in H5.
 apply Z.ltb_lt in H1, H2, H3. apply Z.leb_le in H0. unfold cpol. rewrite ev_sub, ev_add, !ev_mul, !ev_c, !mono_ok.
 cut (IZR (cw k) * rmono l 1 (ce k) <= IZR (cc1 k) * rmono l 1 (ce1 k) + IZR (cc2 k) * rmono l 1 (ce2 k)). lra.
 apply amgm with (p:=cp k) (q:=cq k); auto using rmono_nn; try (now apply IZR_lt). now apply expo_ok.
 apply IZR_le in H0. rewrite !mult_IZR, !zp, <- !INR_IZR_INZ in H0. exact H0. Qed.
Fixpoint somme (n:nat) (L:list cert) : Po * list cert := match n with O => match L with nil => (Pc 0%Z,nil) | k::L => (cpol k, L) end
  | S n => let (a,L1) := somme n L in let (b,L2) := somme n L1 in (padd a b, L2) end.
Lemma somme_ok l n : Forall (fun x=>0<=x) l -> forall L, forallb cbon L = true -> 0 <= ev l (fst (somme n L)) /\ forallb cbon (snd (somme n L)) = true.
Proof. intros H. induction n; intros L E; simpl.
 - destruct L; simpl. split; auto. change (0<=0); lra. simpl in E. apply andb_prop in E as [E1 E2]. split; auto using cbon_ok.
 - destruct (somme n L) as [a L1] eqn:Ea. destruct (somme n L1) as [b L2] eqn:Eb. pose proof (IHn _ E) as [A B]. rewrite Ea in *. simpl in *.
   pose proof (IHn _ B) as [A' B']. rewrite Eb in *. simpl in *. rewrite ev_add. split; auto; lra. Qed.
(* d*p, moins une somme d'inegalites de moyennes, n'a que des coefficients positifs : donc p >= 0 *)
Definition amgm_test (d:Z) (n:nat) (L:list cert) (p:Po) : bool := (0 <? d)%Z && forallb cbon L && nonneg (psub (pmul (Pc d) p) (fst (somme n L))).
Lemma ok_nn bl l : ok bl l -> Forall (fun x=>0<=x) l. Proof. induction 1; constructor; tauto. Qed.
Lemma amgm_ok d n L p bl l : ok bl l -> amgm_test d n L p = true -> 0 <= ev l p.
Proof. intros H E. unfold amgm_test in E. apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2]. apply Z.ltb_lt in E1. apply IZR_lt in E1.
 pose proof (nonneg_ok _ _ _ H E3) as Q. rewrite ev_sub, ev_mul, ev_c in Q. pose proof (proj1 (somme_ok l n (ok_nn _ _ H) L E2)). nra. Qed.
