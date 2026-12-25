(* Positivite de HH, M2, Psi0 pour t1>=t2>0, t3>0 : matrice de Gram 6x6, elimination sans fractions, coefficients positifs dans cinq cones. *)
From Coq Require Import Reals ZArith List Bool Lra Lia Psatz Ring_polynom BinList.
Require Import Moteur Psi Donnees. Import ListNotations. Open Scope R_scope.
Definition two := pmul (Pc 2%Z).
Lemma z0 l p q : zero (psub p q) = true -> ev l p = ev l q. Proof. intro H. apply (zero_ok _ l) in H. rewrite ev_sub in H. lra. Qed.
(* composition d'un polynome (forme de Horner) avec des polynomes *)
Fixpoint comp (l:list Po) (p:Po) : Po := match p with Pc c => Pc c | Pinj j q => comp (jump j l) q
  | PX q i r => padd (pmul (comp l q) (pow_pos pmul (List.hd (Pc 0%Z) l) i)) (comp (List.tl l) r) end.
Lemma tl_map (f:Po->R) l : List.tl (map f l) = map f (List.tl l). Proof. now destruct l. Qed.
Lemma jump_map (f:Po->R) j : forall l, jump j (map f l) = map f (jump j l).
Proof. induction j; intro l; simpl; rewrite ?tl_map, ?IHj; auto. Qed.
Lemma ppm r x i : ev r (pow_pos pmul x i) = pow_pos Rmult (ev r x) i.
Proof. induction i; simpl; rewrite ?ev_mul, ?IHi; auto. Qed.
Lemma hd_map r l : ev r (List.hd (Pc 0%Z) l) = List.hd 0 (map (ev r) l). Proof. now destruct l. Qed.
Lemma comp_ok r p : forall l, ev r (comp l p) = ev (map (ev r) l) p.
Proof. induction p; intro l; cbn [comp]. - reflexivity. - rewrite IHp, <- jump_map. reflexivity.
 - rewrite ev_add, ev_mul, ppm, IHp1, IHp2, hd_map, <- tl_map. reflexivity. Qed.
(* ---- identite de Gram ---- *)
Definition mo (i:nat) : ex := match i with 0 => p3*p3 | 1 => p1*p3 | 2 => p2*p3 | 3 => p1*p1 | 4 => p2*p2 | _ => p1*p2 end%e%nat.
Definition mp i := co v6 (mo i).
Definition gramP : Po := let t := fun b i j => pmul b (pmul (mp i) (mp j)) in let d := fun b i j => two (t b i j) in
 padd (padd (padd (t b0_00 0 0) (padd (t b0_11 1 1) (t b0_22 2 2))) (padd (t b0_33 3 3) (padd (t b0_44 4 4) (t b0_55 5 5))))%nat
 (padd (padd (padd (d b0_01 0 1) (padd (d b0_02 0 2) (padd (d b0_03 0 3) (padd (d b0_04 0 4) (d b0_05 0 5))))) (padd (d b0_12 1 2) (padd (d b0_13 1 3) (padd (d b0_14 1 4) (d b0_15 1 5)))))
 (padd (padd (d b0_23 2 3) (padd (d b0_24 2 4) (d b0_25 2 5))) (padd (d b0_34 3 4) (padd (d b0_35 3 5) (d b0_45 4 5)))))%nat.
Lemma gram_test : zero (psub pHH (pmul (co v6 (C 2*s*DD)%e) gramP)) = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
(* ---- elimination ---- *)
Definition st (p a b c d e:Po) : bool := zero (psub (pmul p e) (psub (pmul a b) (pmul c d))). (* p*e = a*b - c*d *)
Definition u1 := Pc 1%Z.
Lemma el1 : (st u1 b0_00 b0_11 b0_01 b0_01 b1_11 && st u1 b0_00 b0_12 b0_01 b0_02 b1_12 && st u1 b0_00 b0_13 b0_01 b0_03 b1_13 && st u1 b0_00 b0_14 b0_01 b0_04 b1_14 && st u1 b0_00 b0_15 b0_01 b0_05 b1_15
 && st u1 b0_00 b0_22 b0_02 b0_02 b1_22 && st u1 b0_00 b0_23 b0_02 b0_03 b1_23 && st u1 b0_00 b0_24 b0_02 b0_04 b1_24 && st u1 b0_00 b0_25 b0_02 b0_05 b1_25
 && st u1 b0_00 b0_33 b0_03 b0_03 b1_33 && st u1 b0_00 b0_34 b0_03 b0_04 b1_34 && st u1 b0_00 b0_35 b0_03 b0_05 b1_35 && st u1 b0_00 b0_44 b0_04 b0_04 b1_44 && st u1 b0_00 b0_45 b0_04 b0_05 b1_45 && st u1 b0_00 b0_55 b0_05 b0_05 b1_55)%bool = true.
Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma el2 : (st b0_00 b1_11 b1_22 b1_12 b1_12 b2_22 && st b0_00 b1_11 b1_23 b1_12 b1_13 b2_23 && st b0_00 b1_11 b1_24 b1_12 b1_14 b2_24 && st b0_00 b1_11 b1_25 b1_12 b1_15 b2_25
 && st b0_00 b1_11 b1_33 b1_13 b1_13 b2_33 && st b0_00 b1_11 b1_34 b1_13 b1_14 b2_34 && st b0_00 b1_11 b1_35 b1_13 b1_15 b2_35 && st b0_00 b1_11 b1_44 b1_14 b1_14 b2_44 && st b0_00 b1_11 b1_45 b1_14 b1_15 b2_45 && st b0_00 b1_11 b1_55 b1_15 b1_15 b2_55)%bool = true.
Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma el3 : (st b1_11 b2_22 b2_33 b2_23 b2_23 b3_33 && st b1_11 b2_22 b2_34 b2_23 b2_24 b3_34 && st b1_11 b2_22 b2_35 b2_23 b2_25 b3_35 && st b1_11 b2_22 b2_44 b2_24 b2_24 b3_44 && st b1_11 b2_22 b2_45 b2_24 b2_25 b3_45 && st b1_11 b2_22 b2_55 b2_25 b2_25 b3_55)%bool = true.
Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma el4 : (st b2_22 b3_33 b3_44 b3_34 b3_34 b4_44 && st b2_22 b3_33 b3_45 b3_34 b3_35 b4_45 && st b2_22 b3_33 b3_55 b3_35 b3_35 b4_55)%bool = true.
Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma el5 : st b3_33 b4_44 b4_55 b4_45 b4_45 b5_55 = true.
Proof. vm_cast_no_check (eq_refl true). Time Qed.
(* ---- les six pivots, dans les cinq cones ---- *)
Definition li (a b c:Z) : Po := padd (padd (pmul (Pc a) (X 1)) (pmul (Pc b) (X 2))) (pmul (Pc c) (X 3)).
Definition cA := [li 1 1 5; li 0 1 1; li 0 0 2]. Definition cB := [li 5 1 1; li 1 1 1; li 2 0 2]. Definition cC := [li 1 5 1; li 0 1 0; li 0 2 1].
Definition cD := [li 5 1 1; li 1 1 0; li 2 2 1]. Definition cE := [li 1 1 0; li 0 1 0; li 1 2 1].
Definition f1 := [true;false;false]. Definition f2 := [false;true;false]. Definition f3 := [false;false;true].
Definition piv (P:Po->bool) : bool := P b0_00 && P b1_11 && P b2_22 && P b3_33 && P b4_44 && P b5_55.
Definition testA := piv (fun p => strict f3 (comp cA p)). Definition testB := piv (fun p => let q := comp cB p in strict f1 q && strict f3 q). Definition testC := piv (fun p => strict f2 (comp cC p)).
Definition testD := piv (fun p => let q := comp cD p in strict f1 q && strict f2 q). Definition testE := piv (fun p => strict f2 (comp cE p)).
Lemma tA : testA = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma tB : testB = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma tC : testC = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma tD : testD = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma tE : testE = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
