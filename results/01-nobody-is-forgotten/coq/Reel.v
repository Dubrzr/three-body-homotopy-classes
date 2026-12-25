(* Des tests booleens aux reels : si NT <= 2 NU alors Psi0+Psi2+Psi4 >= 0, pour t1,t2,t3>0. *)
From Coq Require Import Reals ZArith List Bool Lra Lia Psatz Ring_polynom BinList.
Require Import Moteur Psi Donnees Elim Grand. Import ListNotations. Open Scope R_scope.
Global Opaque b0_00 b0_01 b0_02 b0_03 b0_04 b0_05 b0_11 b0_12 b0_13 b0_14 b0_15 b0_22 b0_23 b0_24 b0_25 b0_33 b0_34 b0_35 b0_44 b0_45 b0_55 b1_11 b1_12 b1_13 b1_14 b1_15 b1_22 b1_23 b1_24 b1_25 b1_33 b1_34 b1_35 b1_44 b1_45 b1_55 b2_22 b2_23 b2_24 b2_25 b2_33 b2_34 b2_35 b2_44 b2_45 b2_55 b3_33 b3_34 b3_35 b3_44 b3_45 b3_55 b4_44 b4_45 b4_55 b5_55 pHH pM2 pP0.
Definition st6 (a b c x y z:R) (n:nat) : R := match n with 0=>a|1=>b|2=>c|3=>x|4=>y|5=>z|_=>0%R end%nat.
Definition l6 (a b c x y z:R) := [a;b;c;x;y;z].
Fixpoint borne6 (e:ex) : bool := match e with C _ => true | V n => Nat.ltb n 6 | Ad a b|Su a b|Mu a b => borne6 a && borne6 b end.
Lemma re_ext6 r r' e : borne6 e = true -> (forall n, (n<6)%nat -> r n = r' n) -> re r e = re r' e.
Proof. intros B H; induction e; simpl in *; try (apply andb_prop in B as [B1 B2]; rewrite IHe1, IHe2; auto; fail); auto. apply H. now apply Nat.ltb_lt. Qed.
Lemma ev6 a b c x y z e : borne6 e = true -> ev (l6 a b c x y z) (co v6 e) = re (st6 a b c x y z) e.
Proof. intro B. rewrite co_ok. apply re_ext6; auto. intros n H. do 6 (destruct n as [|n]; [unfold v6; simpl Pos.of_succ_nat; rewrite ev_var; reflexivity|]). exfalso; lia. Qed.
(* un polynome qui n'utilise que les n premieres variables *)
Fixpoint dans (n:nat) (p:Po) : bool := match p with Pc _ => true | Pinj j q => Nat.leb (Pos.to_nat j) n && dans (n-Pos.to_nat j) q | PX q _ r => Nat.leb 1 n && dans n q && dans (n-1) r end.
Definition agree n (l l':list R) := forall i, (i<n)%nat -> List.nth i l 0 = List.nth i l' 0.
Lemma ag_tl n l l' : agree n l l' -> agree (n-1) (List.tl l) (List.tl l').
Proof. intros H i Hi. pose proof (H (S i) ltac:(lia)) as K. destruct l, l'; simpl in *; auto; destruct i; auto. Qed.
Lemma ag_jump j : forall n l l', agree n l l' -> agree (n-Pos.to_nat j) (jump j l) (jump j l').
Proof. induction j; intros n l l' H; simpl.
 - replace (n-Pos.to_nat j~1)%nat with (n-1-Pos.to_nat j-Pos.to_nat j)%nat by lia. apply IHj, IHj, ag_tl, H.
 - replace (n-Pos.to_nat j~0)%nat with (n-Pos.to_nat j-Pos.to_nat j)%nat by lia. apply IHj, IHj, H.
 - apply ag_tl, H. Qed.
Lemma dans_ok p : forall n l l', dans n p = true -> agree n l l' -> ev l p = ev l' p.
Proof. induction p; intros n l l' D H; cbn [dans] in D.
 - reflexivity.
 - apply andb_prop in D as [_ D]. apply (IHp _ _ _ D (ag_jump p n l l' H)).
 - apply andb_prop in D as [D D3]. apply andb_prop in D as [D1 D2]. apply Nat.leb_le in D1.
   change (ev l p1 * pow_pos Rmult (List.hd 0 l) p2 + ev (List.tl l) p3 = ev l' p1 * pow_pos Rmult (List.hd 0 l') p2 + ev (List.tl l') p3).
   assert (E3: List.hd 0 l = List.hd 0 l') by (pose proof (H 0%nat ltac:(lia)) as K; destruct l, l'; simpl in *; auto).
   rewrite (IHp1 _ _ _ D2 H), (IHp2 _ _ _ D3 (ag_tl _ _ _ H)), E3. reflexivity. Qed.
Lemma dansB : (dans 3 b0_00 && dans 3 b1_11 && dans 3 b2_22 && dans 3 b3_33 && dans 3 b4_44 && dans 3 b5_55)%bool = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma ag3 a b c x y z : agree 3 (l6 a b c x y z) [a;b;c]. Proof. intros i H. do 3 (destruct i; [reflexivity|]). lia. Qed.
(* les six pivots sont > 0 *)
Lemma cone (l:list Po) fl r t p : ok fl r -> map (ev r) l = t -> strict fl (comp l p) = true -> 0 < ev t p.
Proof. intros H E S. apply (strict_ok _ _ _ H) in S. rewrite comp_ok, E in S. exact S. Qed.
Lemma ev_li r a b c : ev r (li a b c) = IZR a*BinList.nth 0 1 r+IZR b*BinList.nth 0 2 r+IZR c*BinList.nth 0 3 r.
Proof. unfold li,X. rewrite !ev_add,!ev_mul,!ev_c,!ev_var. reflexivity. Qed.
Section Pivots.
Variables a b c:R. Hypotheses (H1:0<b) (H2:b<=a) (H3:0<c).
Definition tous (Q:Po->Prop) := Q b0_00 /\ Q b1_11 /\ Q b2_22 /\ Q b3_33 /\ Q b4_44 /\ Q b5_55.
Lemma piv_tous (P:Po->bool) (Q:Po->Prop) : piv P = true -> (forall p, P p = true -> Q p) -> tous Q.
Proof. unfold piv,tous. intros H K. repeat (apply andb_prop in H; destruct H as [H ?]). repeat split; auto. Qed.
Ltac okk := unfold f1,f2,f3; repeat apply Forall2_cons; try apply Forall2_nil; split; intros; try lra; try discriminate.
Ltac ev3 := cbn [map]; rewrite !ev_li; cbn [BinList.nth]; simpl; f_equal; [|f_equal; [|f_equal]]; lra.
Theorem pivots : tous (fun p => 0 < ev [a;b;c] p).
Proof. destruct (Rle_dec (a+b) c) as [h|h].
 { apply (piv_tous _ _ tE). intros p Hp. apply (cone cE f2 [a-b;b;c-a-b]); auto; [okk|unfold cE; ev3]. }
 destruct (Rle_dec (2*b) c) as [h2|h2].
 - destruct (Rle_dec (3*b+c) a) as [h3|h3].
   + apply (piv_tous _ _ tC). intros p Hp. apply (cone cC f2 [a-3*b-c;b;c-2*b]); auto; [okk|unfold cC; ev3].
   + apply (piv_tous _ _ tD). intros p Hp. cbv beta zeta in Hp. apply andb_prop in Hp as [Hp1 Hp2]. destruct (Rle_dec ((a+b-c)/4) 0) as [h4|h4].
     * apply (cone cD f2 [(a+b-c)/4;(3*b+c-a)/4;c-2*b]); auto; [okk|unfold cD; ev3].
     * apply (cone cD f1 [(a+b-c)/4;(3*b+c-a)/4;c-2*b]); auto; [okk|unfold cD; ev3].
 - destruct (Rle_dec (b+2*c) a) as [h3|h3].
   + apply (piv_tous _ _ tA). intros p Hp. apply (cone cA f3 [a-b-2*c;b-c/2;c/2]); auto; [okk|unfold cA; ev3].
   + apply (piv_tous _ _ tB). intros p Hp. cbv beta zeta in Hp. apply andb_prop in Hp as [Hp1 Hp2]. destruct (Rle_dec ((a-b)/4) 0) as [h4|h4].
     * apply (cone cB f3 [(a-b)/4;b-c/2;c/2-(a-b)/4]); auto; [okk|unfold cB; ev3].
     * apply (cone cB f1 [(a-b)/4;b-c/2;c/2-(a-b)/4]); auto; [okk|unfold cB; ev3]. Qed.
End Pivots.
(* HH >= 0 *)
Lemma st_ok l p a b c d e : st p a b c d e = true -> ev l p*ev l e = ev l a*ev l b-ev l c*ev l d.
Proof. intro H. apply (z0 l) in H. rewrite ev_mul,ev_sub,!ev_mul in H. exact H. Qed.
Lemma bHH : borne6 HH = true. Proof. vm_compute; reflexivity. Qed.
Theorem HH_pos a b c x y z : 0<b -> b<=a -> 0<c -> 0 <= re (st6 a b c x y z) HH.
Proof. intros H1 H2 H3. pose proof (pivots a b c H1 H2 H3) as [P0 [P1 [P2 [P3 [P4 P5]]]]].
 pose proof dansB as D. apply andb_prop in D as [D D5]. apply andb_prop in D as [D D4]. apply andb_prop in D as [D D3]. apply andb_prop in D as [D D2]. apply andb_prop in D as [D D1].
 set (l := l6 a b c x y z). assert (A3: agree 3 l [a;b;c]) by apply ag3.
 rewrite <- (dans_ok _ _ _ _ D A3) in P0. rewrite <- (dans_ok _ _ _ _ D1 A3) in P1. rewrite <- (dans_ok _ _ _ _ D2 A3) in P2. rewrite <- (dans_ok _ _ _ _ D3 A3) in P3. rewrite <- (dans_ok _ _ _ _ D4 A3) in P4. rewrite <- (dans_ok _ _ _ _ D5 A3) in P5.
 clear D D1 D2 D3 D4 D5. rewrite <- ev6 by apply bHH. rewrite <- eHH. fold l.
 pose proof gram_test as G. apply (z0 l) in G. rewrite G, ev_mul. clear G. unfold l at 1. rewrite ev6 by (vm_compute; reflexivity).
 apply Rmult_le_pos.
 { cbn [re st6 Psi.s DD r12 r13 r23 Psi.t1 Psi.t2 Psi.t3]. assert (0<a) by lra. repeat apply Rmult_le_pos; lra. }
 set (m := fun i => ev l (mp i)).
 assert (E: ev l gramP = Q0 (ev l b0_00) (ev l b0_01) (ev l b0_02) (ev l b0_03) (ev l b0_04) (ev l b0_05) (ev l b0_11) (ev l b0_12) (ev l b0_13) (ev l b0_14) (ev l b0_15) (ev l b0_22) (ev l b0_23) (ev l b0_24) (ev l b0_25) (ev l b0_33) (ev l b0_34) (ev l b0_35) (ev l b0_44) (ev l b0_45) (ev l b0_55) (m 0%nat) (m 1%nat) (m 2%nat) (m 3%nat) (m 4%nat) (m 5%nat)).
 { unfold gramP,two. cbv zeta beta. repeat (rewrite ?ev_add,?ev_mul,?ev_c). unfold Q0,m. ring. }
 rewrite E. clearbody m. clear E.
 pose proof el1 as K1. pose proof el2 as K2. pose proof el3 as K3. pose proof el4 as K4. pose proof el5 as K5.
 apply andb_prop in K1 as [K1 J1_0]. apply (st_ok l) in J1_0. apply andb_prop in K1 as [K1 J1_1]. apply (st_ok l) in J1_1. apply andb_prop in K1 as [K1 J1_2]. apply (st_ok l) in J1_2. apply andb_prop in K1 as [K1 J1_3]. apply (st_ok l) in J1_3. apply andb_prop in K1 as [K1 J1_4]. apply (st_ok l) in J1_4. apply andb_prop in K1 as [K1 J1_5]. apply (st_ok l) in J1_5. apply andb_prop in K1 as [K1 J1_6]. apply (st_ok l) in J1_6. apply andb_prop in K1 as [K1 J1_7]. apply (st_ok l) in J1_7. apply andb_prop in K1 as [K1 J1_8]. apply (st_ok l) in J1_8. apply andb_prop in K1 as [K1 J1_9]. apply (st_ok l) in J1_9. apply andb_prop in K1 as [K1 J1_10]. apply (st_ok l) in J1_10. apply andb_prop in K1 as [K1 J1_11]. apply (st_ok l) in J1_11. apply andb_prop in K1 as [K1 J1_12]. apply (st_ok l) in J1_12. apply andb_prop in K1 as [K1 J1_13]. apply (st_ok l) in J1_13. apply (st_ok l) in K1.
 apply andb_prop in K2 as [K2 J2_0]. apply (st_ok l) in J2_0. apply andb_prop in K2 as [K2 J2_1]. apply (st_ok l) in J2_1. apply andb_prop in K2 as [K2 J2_2]. apply (st_ok l) in J2_2. apply andb_prop in K2 as [K2 J2_3]. apply (st_ok l) in J2_3. apply andb_prop in K2 as [K2 J2_4]. apply (st_ok l) in J2_4. apply andb_prop in K2 as [K2 J2_5]. apply (st_ok l) in J2_5. apply andb_prop in K2 as [K2 J2_6]. apply (st_ok l) in J2_6. apply andb_prop in K2 as [K2 J2_7]. apply (st_ok l) in J2_7. apply andb_prop in K2 as [K2 J2_8]. apply (st_ok l) in J2_8. apply (st_ok l) in K2.
 apply andb_prop in K3 as [K3 J3_0]. apply (st_ok l) in J3_0. apply andb_prop in K3 as [K3 J3_1]. apply (st_ok l) in J3_1. apply andb_prop in K3 as [K3 J3_2]. apply (st_ok l) in J3_2. apply andb_prop in K3 as [K3 J3_3]. apply (st_ok l) in J3_3. apply andb_prop in K3 as [K3 J3_4]. apply (st_ok l) in J3_4. apply (st_ok l) in K3.
 apply andb_prop in K4 as [K4 J4_0]. apply (st_ok l) in J4_0. apply andb_prop in K4 as [K4 J4_1]. apply (st_ok l) in J4_1. apply (st_ok l) in K4. apply (st_ok l) in K5.
 change (ev l u1) with 1 in *. clearbody l.
 eapply (pas0 1); [exact K1|eassumption..| | |]; auto; try lra.
 eapply (pas1 (ev l b0_00)); [exact K2|eassumption..| | |]; auto; try lra.
 eapply (pas2 (ev l b1_11)); [exact K3|eassumption..| | |]; auto; try lra.
 eapply (pas3 (ev l b2_22)); [exact K4|eassumption..| | |]; auto; try lra.
 eapply (pas4 (ev l b3_33)); [exact K5| | |]; auto; try lra.
 unfold Q5. apply Rmult_le_pos; [lra|]. pose proof (Rle_0_sqr (m 5%nat)) as S. exact S. Qed.
