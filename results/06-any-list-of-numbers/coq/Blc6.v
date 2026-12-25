(* Resultat VI : le bloc de maillons « une figure, puis n+6 tours de manege » : ses raccords et ses lettres, pour tout n >= 4. *)
From Coq Require Import Reals ZArith Lia List Bool PeanoNat. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Bouts Sym Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin6 Real6 Mots6 Blocs6.
Import ListNotations. Open Scope nat_scope.
Definition kPl : list nat := [1;2;1;2;2;1;2;1].
Definition lapl : list nat := kPl++[2;1;2;1;1;2;1;2].
Definition kQl : list nat := rep 5 lapl++[1;2;1;2;2;1;2;1;1;2;1;2;1].
Definition kP (i:nat) := nth i kPl 1. Definition kQ (i:nat) := nth i kQl 1.
Definition kt0 := kt kP kQ.
Definition tour : list lt6 := map LP (seq 0 8)++map LPr (rev (seq 0 8)).
Definition aller : list lt6 := map LQ (seq 0 93).
Definition retour : list lt6 := map LQr (rev (seq 0 93)).
Definition Bl (n:nat) : list lt6 := skipn 61 retour++rep (n-4) tour++aller++firstn 61 retour.
Definition per (n:nat) : list lt6 := retour++rep (n-4) tour++aller.
(* raccords, par un test calculable *)
Definition eq6 (a b:lt6) : bool := match a,b with LP i,LP j => Nat.eqb i j | LQ i,LQ j => Nat.eqb i j | LPr i,LPr j => Nat.eqb i j | LQr i,LQr j => Nat.eqb i j | _,_ => false end.
Lemma eq6_ok a b : eq6 a b = true -> a = b. Proof. destruct a,b; simpl; intro H; try discriminate; apply Nat.eqb_eq in H; congruence. Qed.
Definition compb (a b:lt6) : bool := match a with
 | LP i => if Nat.eqb (S i) nP then eq6 b (LPr i) else eq6 b (LP (S i))
 | LQ i => if Nat.eqb (S i) nQ then eq6 b (LQr i) else eq6 b (LQ (S i))
 | LPr O | LQr O => eq6 b (LP 0) || eq6 b (LQ 0)
 | LPr (S i) => eq6 b (LPr i) | LQr (S i) => eq6 b (LQr i) end.
Lemma compb_ok a b : compb a b = true -> comp6 a b.
Proof. destruct a as [i|i|[|i]|[|i]]; cbn [compb comp6]; intro H.
 - destruct (Nat.eqb (S i) nP); now apply eq6_ok. - destruct (Nat.eqb (S i) nQ); now apply eq6_ok.
 - apply orb_true_iff in H. destruct H as [H|H]; [left|right]; now apply eq6_ok. - now apply eq6_ok.
 - apply orb_true_iff in H. destruct H as [H|H]; [left|right]; now apply eq6_ok. - now apply eq6_ok. Qed.
Definition bonb (a:lt6) : bool := match a with LP i|LPr i => Nat.ltb i nP | LQ i|LQr i => Nat.ltb i nQ end.
Lemma bonb_ok a : bonb a = true -> bon6 a. Proof. destruct a; apply Nat.ltb_lt. Qed.
Fixpoint chb (a:lt6) (l:list lt6) : bool := match l with [] => true | b::r => bonb b && compb a b && chb b r end.
Fixpoint der (a:lt6) (l:list lt6) : lt6 := match l with [] => a | b::r => der b r end.
Lemma der_app l1 : forall a l2, der a (l1++l2) = der (der a l1) l2. Proof. induction l1; intros; simpl; auto. Qed.
Lemma chb_app l1 : forall a l2, chb a (l1++l2) = chb a l1 && chb (der a l1) l2. Proof. induction l1 as [|b r IH]; intros a l2; simpl; auto. now rewrite IH,!andb_assoc. Qed.
Lemma chb_nth d l : forall a, chb a l = true -> forall i, i<length l -> bon6 (nth i l d) /\ comp6 (match i with O => a | S i => nth i l d end) (nth i l d).
Proof. induction l as [|b r IH]; intros a H i Hi; simpl in Hi. lia. cbn [chb] in H. rewrite !andb_true_iff in H. destruct H as [[H1 H2] H3]. destruct i as [|i]. split. now apply bonb_ok. now apply compb_ok.
 destruct (IH b H3 i ltac:(lia)) as [q1 q2]. split. exact q1. cbn [nth]. destruct i; exact q2. Qed.
Lemma der_nth d l : forall a, l<>[] -> der a l = nth (length l-1) l d.
Proof. induction l as [|b r IH]; intros a H. congruence. destruct r as [|c r]. reflexivity. change (der a (b::c::r)) with (der b (c::r)). rewrite (IH b ltac:(discriminate)). replace (length (b::c::r)-1) with (S (length (c::r)-1)) by (simpl; lia). reflexivity. Qed.
(* une suite bi-infinie de blocs qui se raccordent *)
Section Cat.
Variables (bl:Z->list lt6) (e:lt6). Hypotheses (Lp:forall j, bl j<>[])(H1:forall j, chb e (bl j) = true)(H2:forall j, der e (bl j) = e).
Notation ty := (cat lt6 (LP 0) bl).
Lemma cat_bon l : bon6 (ty l).
Proof. destruct (cat_tout lt6 bl Lp l) as [j [i [Hi ->]]]. rewrite (cat_ok lt6 (LP 0) bl Lp j i Hi). apply (chb_nth (LP 0) _ e (H1 j) i Hi). Qed.
Lemma cat_comp l : comp6 (ty l) (ty (l+1)%Z).
Proof. destruct (cat_tout lt6 bl Lp l) as [j [i [Hi ->]]]. rewrite (cat_ok lt6 (LP 0) bl Lp j i Hi). destruct (Nat.eq_dec (S i) (length (bl j))) as [E|N].
 - replace (dd lt6 bl j+Z.of_nat i+1)%Z with (dd lt6 bl (j+1)%Z+Z.of_nat 0)%Z by (rewrite dd_S; unfold len; lia). assert (L0: 0<length (bl (j+1)%Z)) by (pose proof (Lp (j+1)%Z); destruct (bl (j+1)%Z); [congruence|simpl; lia]). rewrite (cat_ok lt6 (LP 0) bl Lp (j+1)%Z 0 L0).
   pose proof (H2 j) as D. rewrite (der_nth (LP 0) (bl j) e (Lp j)) in D. replace (length (bl j)-1) with i in D by lia. rewrite D. exact (proj2 (chb_nth (LP 0) _ e (H1 (j+1)%Z) 0 L0)).
 - replace (dd lt6 bl j+Z.of_nat i+1)%Z with (dd lt6 bl j+Z.of_nat (S i))%Z by lia. rewrite (cat_ok lt6 (LP 0) bl Lp j (S i) ltac:(lia)). exact (proj2 (chb_nth (LP 0) _ e (H1 j) (S i) ltac:(lia))). Qed.
End Cat.
Definition enB (a:lt6) := a = LPr 0 \/ a = LQr 0.
Lemma tours_ok k : forall a, enB a -> chb a (rep k tour) = true /\ enB (der a (rep k tour)).
Proof. induction k as [|k IH]; intros a Ha. split; auto. change (rep (S k) tour) with (tour++rep k tour). rewrite chb_app,der_app. assert (T: chb a tour = true /\ der a tour = LPr 0) by (destruct Ha as [-> | ->]; split; vm_compute; reflexivity). destruct T as [-> ->]. apply IH. now left. Qed.
Lemma Bl_ok n : chb (LQr 32) (Bl n) = true /\ der (LQr 32) (Bl n) = LQr 32.
Proof. unfold Bl. rewrite chb_app,der_app,chb_app,der_app. replace (chb (LQr 32) (skipn 61 retour)) with true by (vm_compute; reflexivity). replace (der (LQr 32) (skipn 61 retour)) with (LQr 0) by (vm_compute; reflexivity).
 destruct (tours_ok (n-4) (LQr 0) (or_intror eq_refl)) as [-> [-> | ->]]; split; vm_compute; reflexivity. Qed.
Lemma per_ok n : chb (LQ 92) (per n) = true /\ der (LQ 92) (per n) = LQ 92.
Proof. unfold per. rewrite chb_app,der_app,chb_app,der_app. replace (chb (LQ 92) retour) with true by (vm_compute; reflexivity). replace (der (LQ 92) retour) with (LQr 0) by (vm_compute; reflexivity).
 destruct (tours_ok (n-4) (LQr 0) (or_intror eq_refl)) as [-> [-> | ->]]; split; vm_compute; reflexivity. Qed.
Lemma len_Bl n : 4<=n -> length (Bl n) = 122+16*n.
Proof. intro H. unfold Bl. rewrite !app_length,rep_len. change (length tour) with 16. replace (length (skipn 61 retour)) with 32 by (vm_compute; reflexivity). replace (length aller) with 93 by (vm_compute; reflexivity). replace (length (firstn 61 retour)) with 61 by (vm_compute; reflexivity). lia. Qed.
Lemma len_per n : 4<=n -> length (per n) = 122+16*n.
Proof. intro H. unfold per. rewrite !app_length,rep_len. change (length tour) with 16. replace (length retour) with 93 by (vm_compute; reflexivity). replace (length aller) with 93 by (vm_compute; reflexivity). lia. Qed.
(* lettres apres chaque vol *)
Fixpoint lets (s:et3) (l:list nat) : list nat := match l with [] => [] | k::r => tiers3 (pas6 s k)::lets (pas6 s k) r end.
Fixpoint fs (s:et3) (l:list nat) : et3 := match l with [] => s | k::r => fs (pas6 s k) r end.
Definition map3 (f:nat->nat) (s:et3) : et3 := let '(a,b,c) := s in (f a,f b,f c).
Lemma fs_app l1 : forall s l2, fs s (l1++l2) = fs (fs s l1) l2. Proof. induction l1; intros; simpl; auto. Qed.
Lemma lets_app l1 : forall s l2, lets s (l1++l2) = lets s l1++lets (fs s l1) l2. Proof. induction l1; intros; simpl; auto. now rewrite IHl1. Qed.
Lemma pas6_map f s k : pas6 (map3 f s) k = map3 f (pas6 s k). Proof. destruct s as [[a b] c]. destruct k as [|[|[|k]]]; reflexivity. Qed.
Lemma fs_map f l : forall s, fs (map3 f s) l = map3 f (fs s l). Proof. induction l; intros; simpl; auto. now rewrite pas6_map,IHl. Qed.
Lemma lets_map f l : forall s, lets (map3 f s) l = map f (lets s l). Proof. induction l; intros; simpl; auto. rewrite pas6_map,IHl. f_equal. destruct (pas6 s a) as [[x y] z]. reflexivity. Qed.
Lemma lets_len l : forall s, length (lets s l) = length l. Proof. induction l; intros; simpl; auto. Qed.
Lemma lets_rep s l u k : fs s l = s -> lets s l = u -> fs s (rep k l) = s /\ lets s (rep k l) = rep k u.
Proof. intros H1 H2. induction k as [|k [I1 I2]]; simpl. auto. rewrite fs_app,lets_app,H1,H2,I2. auto. Qed.
Definition kss (n:nat) := map kt0 (Bl n).
Definition ksp (n:nat) := map kt0 (per n).
Theorem lets_Bl n : 4<=n -> lets (1,2,3) (kss n) = X_ n /\ fs (1,2,3) (kss n) = (2,3,1).
Proof. intro H. unfold kss,Bl. rewrite !map_app,rep_map. rewrite !fs_app,!lets_app. set (S1 := fs (1,2,3) (map kt0 (skipn 61 retour))). assert (E1: S1 = (1,2,3)) by (vm_compute; reflexivity). rewrite E1.
 destruct (lets_rep (1,2,3) (map kt0 tour) mot_w (n-4) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as [-> ->]. split; [|vm_compute; reflexivity].
 unfold X_. replace (rep n mot_w) with (rep 2 mot_w++rep (n-4) mot_w++rep 2 mot_w) by (rewrite <- !rep_app; f_equal; lia). rewrite <- !app_assoc. f_equal; try (vm_compute; reflexivity); try (f_equal; vm_compute; reflexivity). Qed.
Theorem lets_per n : 4<=n -> lets (1,3,2) (ksp n) = skipn 61 mot_H++map s_ (rep n mot_w++firstn 61 mot_H) /\ fs (1,3,2) (ksp n) = (2,1,3).
Proof. intro H. unfold ksp,per. rewrite !map_app,rep_map. rewrite !fs_app,!lets_app. set (S1 := fs (1,3,2) (map kt0 retour)). assert (E1: S1 = (2,3,1)) by (vm_compute; reflexivity). rewrite E1.
 destruct (lets_rep (2,3,1) (map kt0 tour) (map s_ mot_w) (n-4) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as [-> ->]. split; [|vm_compute; reflexivity].
 replace (rep n mot_w) with (rep 2 mot_w++rep (n-4) mot_w++rep 2 mot_w) by (rewrite <- !rep_app; f_equal; lia). rewrite !map_app,!rep_map,<- !app_assoc. rewrite (app_assoc (skipn 61 mot_H)). f_equal; try (vm_compute; reflexivity); try (f_equal; vm_compute; reflexivity). Qed.
