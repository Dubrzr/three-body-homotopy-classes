(* Resultat VI : les mots w, v, H, X(n), W(n) et ce qu'on en deduit pour tout n (combinatoire pure). *)
From Coq Require Import ZArith Lia List Bool PeanoNat. Require Import Enum.
Import ListNotations. Open Scope nat_scope.
Definition s_ (k:nat) : nat := match k with 1 => 2 | 2 => 3 | 3 => 1 | _ => k end.
Definition e13 (k:nat) : nat := match k with 1 => 3 | 3 => 1 | _ => k end.
Definition mot_w : list nat := [1;2;3;1;3;2;1;3;2;1;3;2;3;1;2;3].
Definition mot_v : list nat := mot_w++mot_w++mot_w++[1;2;3;1;3;2;1;3;1;2;3;1;2].
Definition mot_H : list nat := mot_v++map e13 (tl (rev mot_v))++[1].
Fixpoint rep {A} (n:nat) (l:list A) : list A := match n with O => [] | S n => l++rep n l end.
Definition X_ (n:nat) : list nat := rep n mot_w++mot_H.
Definition W_ (n:nat) : list nat := X_ n++map s_ (X_ n)++map s_ (map s_ (X_ n)).
(* repetitions *)
Lemma rep_app {A} n m (l:list A) : rep (n+m) l = rep n l++rep m l. Proof. induction n; simpl; auto. now rewrite IHn,app_assoc. Qed.
Lemma rep_len {A} n (l:list A) : length (rep n l) = n*length l. Proof. induction n; simpl; auto. now rewrite app_length,IHn. Qed.
Lemma rep_map {A B} (f:A->B) n l : map f (rep n l) = rep n (map f l). Proof. induction n; simpl; auto. now rewrite map_app,IHn. Qed.
Lemma rep_S {A} n (l:list A) : rep n l++l = l++rep n l. Proof. induction n; simpl. now rewrite app_nil_r. now rewrite <- app_assoc,IHn. Qed.
Lemma rep_rev {A} n (l:list A) : rev (rep n l) = rep n (rev l). Proof. induction n; simpl; auto. now rewrite rev_app_distr,IHn,rep_S. Qed.
Lemma len_X n : length (X_ n) = 122+16*n. Proof. unfold X_. rewrite app_length,rep_len. change (length mot_w) with 16. change (length mot_H) with 122. lia. Qed.
Lemma len_W n : length (W_ n) = 3*(122+16*n). Proof. unfold W_. rewrite !app_length,!map_length,len_X. lia. Qed.
(* s^j, j entier relatif *)
Definition sj (j:Z) (k:nat) : nat := match (j mod 3)%Z with 0%Z => k | 1%Z => s_ k | _ => s_ (s_ k) end.
Lemma s3 k : s_ (s_ (s_ k)) = k. Proof. destruct k as [|[|[|[|k]]]]; reflexivity. Qed.
Lemma sj_S j k : sj (j+1) k = s_ (sj j k).
Proof. unfold sj. pose proof (Z.mod_pos_bound j 3 ltac:(lia)) as B. rewrite Zplus_mod. assert (E: (j mod 3 = 0 \/ j mod 3 = 1 \/ j mod 3 = 2)%Z) by lia. destruct E as [-> | [-> | ->]]; cbn; auto. now rewrite s3. Qed.
Lemma sj_S' j k : sj (j+1) k = sj j (s_ k).
Proof. unfold sj. pose proof (Z.mod_pos_bound j 3 ltac:(lia)) as B. rewrite Zplus_mod. assert (E: (j mod 3 = 0 \/ j mod 3 = 1 \/ j mod 3 = 2)%Z) by lia. destruct E as [-> | [-> | ->]]; cbn; auto. now rewrite s3. Qed.
Lemma sj_0 k : sj 0 k = k. Proof. reflexivity. Qed.
Lemma sj_per j k : sj (j+3) k = sj j k. Proof. unfold sj. replace ((j+3) mod 3)%Z with (j mod 3)%Z; auto. rewrite <- (Z_mod_plus_full j 1 3). f_equal. Qed.
(* la suite periodique de W(n), bloc par bloc *)
Lemma nth_map0 (f:nat->nat) l i : i<length l -> nth i (map f l) 0 = f (nth i l 0).
Proof. intro H. rewrite (nth_indep _ 0 (f 0)) by now rewrite map_length. apply map_nth. Qed.
Lemma sig_W n (j:Z) i : i<122+16*n -> sig (W_ n) (j*Z.of_nat (122+16*n)+Z.of_nat i)%Z = sj j (nth i (X_ n) 0).
Proof. intro H. unfold sig. rewrite len_W. set (m := 122+16*n) in *. pose proof (len_X n) as LX. fold m in LX. pose proof (Z.mod_pos_bound j 3 ltac:(lia)) as B. pose proof (Z.div_mod j 3 ltac:(lia)) as D.
 replace ((j*Z.of_nat m+Z.of_nat i) mod Z.of_nat (3*m))%Z with ((j mod 3)*Z.of_nat m+Z.of_nat i)%Z.
 2:{ apply (Z.mod_unique _ _ (j/3)%Z). left. nia. rewrite Nat2Z.inj_mul. change (Z.of_nat 3) with 3%Z. nia. }
 unfold sj, W_. assert (E: (j mod 3 = 0 \/ j mod 3 = 1 \/ j mod 3 = 2)%Z) by lia. destruct E as [E|[E|E]]; rewrite E.
 - replace (Z.to_nat (0*Z.of_nat m+Z.of_nat i)) with i by lia. now rewrite app_nth1 by lia.
 - replace (Z.to_nat (1*Z.of_nat m+Z.of_nat i)) with (m+i) by lia. rewrite app_nth2 by lia. rewrite LX. replace (m+i-m) with i by lia. rewrite app_nth1 by (rewrite map_length; lia). apply nth_map0. lia.
 - replace (Z.to_nat (2*Z.of_nat m+Z.of_nat i)) with (m+(m+i)) by lia. rewrite app_nth2 by lia. rewrite LX. replace (m+(m+i)-m) with (m+i) by lia. rewrite app_nth2 by (rewrite map_length; lia). rewrite map_length,LX. replace (m+i-m) with i by lia. rewrite nth_map0 by (rewrite map_length; lia). f_equal. apply nth_map0. lia. Qed.
Lemma sig_W_s n l : sig (W_ n) (l+Z.of_nat (122+16*n))%Z = s_ (sig (W_ n) l).
Proof. set (m := 122+16*n). pose proof (Z.div_mod l (Z.of_nat m) ltac:(lia)) as D. pose proof (Z.mod_pos_bound l (Z.of_nat m) ltac:(lia)) as B. set (j := (l/Z.of_nat m)%Z) in *. set (i := Z.to_nat (l mod Z.of_nat m)%Z).
 replace l with (j*Z.of_nat m+Z.of_nat i)%Z by (unfold i; rewrite Z2Nat.id by lia; lia). replace (j*Z.of_nat m+Z.of_nat i+Z.of_nat m)%Z with ((j+1)*Z.of_nat m+Z.of_nat i)%Z by lia. unfold m. rewrite !sig_W by (unfold i,m in *; lia). apply sj_S. Qed.
