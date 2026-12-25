(* Determinant : les facteurs positifs evidents (z=h+4u3, r13 r23, t3, h^2) sont mis de cote, ce qui divise le calcul par quatre. *)
From Coq Require Import Reals ZArith List Bool Lra Lia Ring_polynom.
Require Import Moteur Certificat Cle Quotients. Import ListNotations. Open Scope R_scope.
Definition redD (z a b c d e f:Po) : Po := let a := pmul (Pc 2%Z) a in let b := pmul (Pc 2%Z) b in let c := pmul (Pc 2%Z) c in
  psub (pmul (psub (pmul a b) (pmul d d)) c)
       (pmul (pmul z (X 3)) (padd (pmul (psub (pmul a f) (pmul d e)) f) (pmul (psub (pmul b e) (pmul d f)) e))).
Definition hP (u:nat->Po) := padd (u 3%nat) (u 4%nat). Definition zP u := padd (hP u) (pmul (Pc 4%Z) (u 5%nat)).
Definition gP := pmul (padd (X 1) (X 3)) (padd (X 2) (X 3)).
Definition entrees (m:mat) (u:nat->Po) (a b c d e f:Po) : bool := let z := zP u in let h := hP u in let g := gP in let zg := pmul z g in let w := pmul zg (pmul (X 3) h) in
  let two := pmul (Pc 2%Z) in
  zero (psub (maa m) (two (pmul zg a))) && zero (psub (mbb m) (two (pmul zg b))) && zero (psub (mcc m) (two (pmul (pmul g (X 3)) (pmul (pmul h h) c))))
  && zero (psub (mab m) (pmul zg d)) && zero (psub (mac m) (pmul w e)) && zero (psub (mbc m) (pmul w f)).
Lemma z0 l p q : zero (psub p q) = true -> ev l p = ev l q. Proof. intro H. apply (zero_ok _ l) in H. rewrite ev_sub in H. lra. Qed.
Lemma red_ok m u a b c d e f l : entrees m u a b c d e f = true -> 0<=ev l (X 1) -> 0<=ev l (X 2) -> 0<=ev l (X 3) -> 0 <= ev l (redD (zP u) a b c d e f) -> 0 <= ev l (det m).
Proof. intros H P1 P2 P3 HD. unfold entrees in H. cbv zeta in H. repeat (apply andb_prop in H; destruct H as [H ?]). 
 apply (z0 l) in H,H0,H1,H2,H3,H4. destruct m as [A B C0 D E F]. cbn [maa mbb mcc mab mac mbc] in *. unfold det.
 rewrite ?ev_add,?ev_sub,?ev_mul,?ev_sub,?ev_mul in *. rewrite H,H0,H1,H2,H3,H4. unfold gP,redD in *. cbv zeta in HD. repeat (rewrite ?ev_sub,?ev_mul,?ev_add in *).
 set (z := ev l (zP u)) in *. set (h := ev l (hP u)) in *. set (x1 := ev l (X 1)) in *. set (x2 := ev l (X 2)) in *. set (x3 := ev l (X 3)) in *. change (ev l (Pc 2%Z)) with 2 in *.
 set (g := (x1+x3)*(x2+x3)). assert (0<=g) by (apply Rmult_le_pos; lra).
 match type of HD with (Rle _ ?dd) => apply Rle_trans with ((z*h)^2*(g^3*x3)*dd); [|apply Req_le; unfold g; ring] end.
 apply Rmult_le_pos; auto. apply Rmult_le_pos. apply pow2_ge_0. apply Rmult_le_pos; auto. now apply pow_le. Qed.
Lemma en1 : entrees mC1 uC1 qC1_00 qC1_11 qC1_22 qC1_01 qC1_02 qC1_12 = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma en2 : entrees mC2 uC2 qC2_00 qC2_11 qC2_22 qC2_01 qC2_02 qC2_12 = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
