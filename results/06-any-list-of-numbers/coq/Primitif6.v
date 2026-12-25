(* Resultat VI : pour tout n, la suite W(n) n'a pas deux lettres voisines egales, n'est la repetition d'aucun mot plus court, et deux n differents donnent deux suites differentes. *)
From Coq Require Import ZArith Lia List Bool PeanoNat. Require Import Enum Mots6.
Import ListNotations. Open Scope nat_scope.
Definition H' : list nat := skipn 48 mot_H.
Definition LL : list nat := (mot_w++H')++map s_ mot_w.
Lemma X_3 n : X_ n = rep (n+2) mot_w++(mot_w++H').
Proof. unfold X_. rewrite rep_app,<- app_assoc. f_equal. Qed.
Lemma nth_w a N t (R:list nat) : a+2<=N -> t<32 -> nth (16*a+t) (rep N mot_w++R) 0 = nth t (mot_w++mot_w) 0.
Proof. intros H Ht. replace N with (a+(2+(N-a-2))) by lia. rewrite rep_app,rep_app,<- !app_assoc. rewrite app_nth2 by (rewrite rep_len; change (length mot_w) with 16; lia). rewrite rep_len. change (length mot_w) with 16. replace (16*a+t-a*16) with t by lia.
 change (rep 2 mot_w) with ((mot_w++mot_w)++[]) at 1. rewrite app_nil_r. rewrite app_nth1. reflexivity. change (length (mot_w++mot_w)) with 32. lia. Qed.
Definition mW (n:nat) := 122+16*n.
Lemma decM n p : exists j i, i<mW n /\ p = (j*Z.of_nat (mW n)+Z.of_nat i)%Z.
Proof. assert (M: (0<Z.of_nat (mW n))%Z) by (unfold mW; lia). exists (p/Z.of_nat (mW n))%Z,(Z.to_nat (p mod Z.of_nat (mW n))). pose proof (Z.div_mod p (Z.of_nat (mW n)) ltac:(lia)). pose proof (Z.mod_pos_bound p (Z.of_nat (mW n)) M). split; lia. Qed.
(* une fenetre d'au plus 12 lettres : ou bien dans une suite de tours, ou bien a une place r < 90 au voisinage de la figure *)
Lemma fenetre n p : exists j, (exists b, b<16 /\ forall k, k<12 -> sig (W_ n) (p+Z.of_nat k)%Z = sj j (nth (b+k) (mot_w++mot_w) 0)) \/
 (exists r, r<90 /\ p = (j*Z.of_nat (mW n)+Z.of_nat (16*(n+2)+r))%Z /\ forall k, k<12 -> sig (W_ n) (p+Z.of_nat k)%Z = sj j (nth (r+k) LL 0)).
Proof. destruct (decM n p) as [j [i [Hi ->]]]. exists j. unfold mW in *. destruct (Nat.lt_ge_cases i (16*(n+2))) as [H|H].
 - left. exists (i mod 16). pose proof (Nat.mod_upper_bound i 16 ltac:(lia)) as B. pose proof (Nat.div_mod i 16 ltac:(lia)) as D. split; auto. intros k Hk. replace (j*Z.of_nat (122+16*n)+Z.of_nat i+Z.of_nat k)%Z with (j*Z.of_nat (122+16*n)+Z.of_nat (i+k))%Z by lia. rewrite sig_W by lia. f_equal.
   rewrite X_3. replace (rep (n+2) mot_w++mot_w++H') with (rep (n+3) mot_w++H') by (replace (n+3) with (n+2+1) by lia; rewrite (rep_app (n+2) 1),<- app_assoc; f_equal). replace (i+k) with (16*(i/16)+(i mod 16+k)) by lia. apply nth_w; lia.
 - right. exists (i-16*(n+2)). split. lia. split. f_equal. lia. intros k Hk. assert (LX: length (mot_w++H') = 90) by reflexivity. unfold LL. destruct (Nat.lt_ge_cases (i+k) (122+16*n)) as [K|K].
   + replace (j*Z.of_nat (122+16*n)+Z.of_nat i+Z.of_nat k)%Z with (j*Z.of_nat (122+16*n)+Z.of_nat (i+k))%Z by lia. rewrite sig_W by lia. f_equal. rewrite X_3. rewrite app_nth2 by (rewrite rep_len; change (length mot_w) with 16; lia). rewrite rep_len. change (length mot_w) with 16. rewrite (app_nth1 (mot_w++H')) by lia. f_equal. lia.
   + replace (j*Z.of_nat (122+16*n)+Z.of_nat i+Z.of_nat k)%Z with ((j+1)*Z.of_nat (122+16*n)+Z.of_nat (i+k-(122+16*n)))%Z by lia. rewrite sig_W by lia. rewrite sj_S'. f_equal. rewrite (app_nth2 (mot_w++H')) by lia. rewrite LX. rewrite nth_map0 by (change (length mot_w) with 16; lia). f_equal.
     rewrite X_3. replace (rep (n+2) mot_w) with (mot_w++rep (n+1) mot_w) by (replace (n+2) with (S (n+1)) by lia; reflexivity). rewrite <- app_assoc. rewrite app_nth1 by (change (length mot_w) with 16; lia). f_equal. lia. Qed.
Lemma sj_inj j a b : sj j a = sj j b -> a = b.
Proof. assert (I: forall x y, s_ x = s_ y -> x = y) by (intros x y E; rewrite <- (s3 x),<- (s3 y),E; reflexivity). unfold sj. destruct (j mod 3)%Z as [|[q|q|]|q]; auto; intro E; apply I; auto; now apply I. Qed.
Theorem reduit_W n l : sig (W_ n) l<>sig (W_ n) (l+1)%Z.
Proof. destruct (fenetre n l) as [j [[b [Hb F]]|[r [Hr [_ F]]]]]; pose proof (F 0 ltac:(lia)) as f0; pose proof (F 1 ltac:(lia)) as f1; rewrite Z.add_0_r in f0; change (Z.of_nat 1) with 1%Z in f1; rewrite f0,f1; intro E; apply sj_inj in E.
 - assert (T: forallb (fun b => negb (Nat.eqb (nth (b+0) (mot_w++mot_w) 0) (nth (b+1) (mot_w++mot_w) 0))) (seq 0 16) = true) by (vm_compute; reflexivity). rewrite forallb_forall in T. specialize (T b). rewrite in_seq,E,Nat.eqb_refl in T. specialize (T ltac:(lia)). discriminate.
 - assert (T: forallb (fun r => negb (Nat.eqb (nth (r+0) LL 0) (nth (r+1) LL 0))) (seq 0 90) = true) by (vm_compute; reflexivity). rewrite forallb_forall in T. specialize (T r). rewrite in_seq,E,Nat.eqb_refl in T. specialize (T ltac:(lia)). discriminate. Qed.
(* le motif M, vu une seule fois par periode *)
Definition mot_M : list nat := [1;2;3;1;2;3;1;2;3;1;3].
Definition occ (n:nat) (p:Z) := forall k, k<11 -> sig (W_ n) (p+Z.of_nat k)%Z = nth k mot_M 0.
Definition leq (f g:nat->nat) := forallb (fun k => Nat.eqb (f k) (g k)) (seq 0 11).
Lemma leq_ok f g : (forall k, k<11 -> f k = g k) <-> leq f g = true.
Proof. unfold leq. rewrite forallb_forall. split. intros H k Hk. apply in_seq in Hk. apply Nat.eqb_eq,H. lia. intros H k Hk. apply Nat.eqb_eq,H,in_seq. lia. Qed.
Definition sj3 (a:nat) (k:nat) := match a with 0 => k | 1 => s_ k | _ => s_ (s_ k) end.
Lemma sj_3 j k : sj j k = sj3 (Z.to_nat (j mod 3)) k.
Proof. unfold sj. pose proof (Z.mod_pos_bound j 3 ltac:(lia)) as B. assert (E: (j mod 3 = 0 \/ j mod 3 = 1 \/ j mod 3 = 2)%Z) by lia. destruct E as [-> | [-> | ->]]; reflexivity. Qed.
(* place du motif *)
Definition placeM : nat*nat := match filter (fun x => leq (fun k => sj3 (fst x) (nth (snd x+k) LL 0)) (fun k => nth k mot_M 0)) (list_prod [0;1;2] (seq 0 90)) with x::_ => x | [] => (0,0) end.
Definition jM := fst placeM. Definition rM := snd placeM.
Lemma M_tours a b : a<3 -> b<16 -> leq (fun k => sj3 a (nth (b+k) (mot_w++mot_w) 0)) (fun k => nth k mot_M 0) = false.
Proof. intros Ha Hb. assert (T: forallb (fun a => forallb (fun b => negb (leq (fun k => sj3 a (nth (b+k) (mot_w++mot_w) 0)) (fun k => nth k mot_M 0))) (seq 0 16)) (seq 0 3) = true) by (vm_compute; reflexivity).
 rewrite forallb_forall in T. specialize (T a ltac:(apply in_seq; lia)). rewrite forallb_forall in T. specialize (T b ltac:(apply in_seq; lia)). now apply negb_true_iff. Qed.
Lemma M_figure a r : a<3 -> r<90 -> leq (fun k => sj3 a (nth (r+k) LL 0)) (fun k => nth k mot_M 0) = (Nat.eqb a jM && Nat.eqb r rM)%bool.
Proof. intros Ha Hr. assert (T: forallb (fun a => forallb (fun r => eqb (leq (fun k => sj3 a (nth (r+k) LL 0)) (fun k => nth k mot_M 0)) (Nat.eqb a jM && Nat.eqb r rM)) (seq 0 90)) (seq 0 3) = true) by (vm_compute; reflexivity).
 rewrite forallb_forall in T. specialize (T a ltac:(apply in_seq; lia)). rewrite forallb_forall in T. specialize (T r ltac:(apply in_seq; lia)). now apply eqb_prop. Qed.
Lemma jM3 : jM<3 /\ rM<90. Proof. vm_compute. lia. Qed.
Definition pM (n:nat) : Z := (Z.of_nat jM*Z.of_nat (mW n)+Z.of_nat (16*(n+2)+rM))%Z.
Lemma occ_seul n p : occ n p -> exists c, p = (pM n+c*Z.of_nat (3*mW n))%Z.
Proof. intro H. destruct (fenetre n p) as [j [[b [Hb F]]|[r [Hr [E F]]]]]; pose proof (Z.mod_pos_bound j 3 ltac:(lia)) as B; pose proof (Z.div_mod j 3 ltac:(lia)) as D.
 - exfalso. assert (T: leq (fun k => sj3 (Z.to_nat (j mod 3)) (nth (b+k) (mot_w++mot_w) 0)) (fun k => nth k mot_M 0) = true). { apply leq_ok. intros k Hk. rewrite <- sj_3,<- F by lia. now apply H. } rewrite M_tours in T by lia. discriminate.
 - assert (T: leq (fun k => sj3 (Z.to_nat (j mod 3)) (nth (r+k) LL 0)) (fun k => nth k mot_M 0) = true). { apply leq_ok. intros k Hk. rewrite <- sj_3,<- F by lia. now apply H. } rewrite M_figure in T by lia. apply andb_true_iff in T. destruct T as [T1 T2]. apply Nat.eqb_eq in T1,T2. exists (j/3)%Z. rewrite E. unfold pM. rewrite <- T1,<- T2. nia. Qed.
Lemma occ_pM n : occ n (pM n).
Proof. intros k Hk. destruct jM3 as [J R]. unfold pM. replace (Z.of_nat jM*Z.of_nat (mW n)+Z.of_nat (16*(n+2)+rM)+Z.of_nat k)%Z with (Z.of_nat jM*Z.of_nat (mW n)+Z.of_nat (16*(n+2)+(rM+k)))%Z by lia.
 assert (R2: rM+k<90) by (assert (rM+10<90) by (vm_compute; lia); lia). unfold mW. rewrite sig_W by lia. rewrite X_3. rewrite app_nth2 by (rewrite rep_len; change (length mot_w) with 16; lia). rewrite rep_len. change (length mot_w) with 16. replace (16*(n+2)+(rM+k)-(n+2)*16) with (rM+k) by lia.
 pose proof (M_figure jM rM J R) as T. rewrite !Nat.eqb_refl in T. simpl andb in T. pose proof (proj2 (leq_ok _ _) T k Hk) as q. cbv beta in q. rewrite <- q. rewrite sj_3. replace (Z.to_nat (Z.of_nat jM mod 3)) with jM by (rewrite Z.mod_small by lia; lia). f_equal. unfold LL. rewrite (app_nth1 (mot_w++H')). reflexivity. change (length (mot_w++H')) with 90. lia. Qed.
Theorem primitif_W n d : (forall l, sig (W_ n) (l+d)%Z = sig (W_ n) l) -> (Z.of_nat (length (W_ n))|d)%Z.
Proof. intro H. rewrite len_W. destruct (occ_seul n (pM n+d)%Z) as [c E]. intros k Hk. replace (pM n+d+Z.of_nat k)%Z with (pM n+Z.of_nat k+d)%Z by lia. rewrite H. now apply occ_pM. exists c. unfold mW in E. lia. Qed.
Lemma per_W n l : sig (W_ n) (l+Z.of_nat (length (W_ n)))%Z = sig (W_ n) l.
Proof. unfold sig. f_equal. f_equal. replace (l+Z.of_nat (length (W_ n)))%Z with (l+1*Z.of_nat (length (W_ n)))%Z by lia. apply Z_mod_plus_full. Qed.
Theorem distincts_W n m k : (forall l, sig (W_ n) (l+k)%Z = sig (W_ m) l) -> n = m.
Proof. intro H. assert (A: (Z.of_nat (length (W_ m))|Z.of_nat (length (W_ n)))%Z). { apply primitif_W. intro l. rewrite <- !H. replace (l+Z.of_nat (length (W_ n))+k)%Z with (l+k+Z.of_nat (length (W_ n)))%Z by lia. apply per_W. }
 assert (B: (Z.of_nat (length (W_ n))|Z.of_nat (length (W_ m)))%Z). { apply primitif_W. intro l. replace (l+Z.of_nat (length (W_ m)))%Z with (l-k+Z.of_nat (length (W_ m))+k)%Z by lia. rewrite H,per_W,<- H. f_equal. lia. }
 rewrite !len_W in *. pose proof (Z.divide_antisym_nonneg (Z.of_nat (3*(122+16*n))) (Z.of_nat (3*(122+16*m))) ltac:(lia) ltac:(lia) B A) as E. lia. Qed.
