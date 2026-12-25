(* In English: for every infinite sequence u of letters there is a solution which is at rest at the time 0 and then follows u: after k n syzygies, the
   word reduces to u_0 ... u_(n-1) followed by a fixed tail. If u has no two equal neighbours, the solution is never at rest again. *)
(* DE L'ARRET, UNE DANSE SANS FIN. Pour toute suite infinie u de 1, 2, 3, un mouvement qui part de l'arret et dont la suite d'alignements suit u, une fois les doublons effaces.
   Si u n'a pas de lettre double, les trois corps ne sont plus jamais a l'arret. *)
From Coq Require Import Reals ZArith Lra Lia List Bool Arith. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Arc Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Vols6 Point6 Real9 Chemin9 Repos9 Atlas9 Miroir10 Boucle10 Reseau10 Reduit10 Figures10 Atlas10 Familles10.
Require Import Mots13 Red13. Require Frein13 Infini13. Import ListNotations. Open Scope R_scope.
Definition segm (e:Z->nat) (n:nat) : list nat := map (fun j => e (Z.of_nat j)) (seq 0 n).
Lemma segm_app e a b : segm e (a+b) = segm e a++map (fun j => e (Z.of_nat (a+j))) (seq 0 b).
Proof. unfold segm. rewrite seq_app,map_app. f_equal. rewrite Nat.add_0_l. rewrite <- (Nat.add_0_r a) at 1. rewrite <- (seq_shift_n a b 0) || idtac. clear. generalize 0%nat as s. induction b as [|b IH]; intro s; cbn [seq map]. reflexivity. f_equal. replace (S (a+s)) with (a+S s)%nat by lia. apply IH. Qed.
(* une suite periodique, dont chaque periode est un mot suivi du meme mot a l'envers, se reduit toujours en un mot court *)
Lemma court (e:Z->nat) (l:nat) : (1<=l)%nat -> (forall i, e (i+2*Z.of_nat l)%Z = e i) -> (forall j:nat, e (Z.of_nat l+Z.of_nat j)%Z = e (Z.of_nat l-1-Z.of_nat j)%Z) -> forall m, (length (red (segm e m))<2*l)%nat.
Proof. intros L P Sy. assert (A: rl (segm e (2*l)) []).
 { replace (2*l)%nat with (l+l)%nat by lia. rewrite segm_app. assert (E: map (fun j => e (Z.of_nat (l+j))) (seq 0 l) = List.rev (segm e l)).
   { apply (nth_ext _ _ 0%nat 0%nat). now rewrite rev_length; unfold segm; rewrite !map_length. intros i Hi. rewrite map_length,seq_length in Hi. rewrite rev_nth by (unfold segm; rewrite map_length,seq_length; exact Hi). unfold segm. rewrite map_length,seq_length.
     rewrite (nth_indep _ 0%nat (e (Z.of_nat (l+0)))) by (rewrite map_length,seq_length; exact Hi). rewrite (map_nth (fun j => e (Z.of_nat (l+j))) (seq 0 l) 0%nat i),seq_nth by exact Hi.
     rewrite (nth_indep _ 0%nat (e (Z.of_nat 0))) by (rewrite map_length,seq_length; lia). rewrite (map_nth (fun j => e (Z.of_nat j)) (seq 0 l) 0%nat (l-S i)),seq_nth by lia.
     replace (Z.of_nat (l+(0+i))) with (Z.of_nat l+Z.of_nat i)%Z by lia. rewrite Sy. f_equal. lia. }
   rewrite E. pose proof (rl_revf (List.rev (segm e l))) as q. now rewrite rev_involutive in q. }
 assert (B: forall k, rl (segm e (k*(2*l))) []).
 { induction k as [|k IH]. constructor. replace (S k*(2*l))%nat with (2*l+k*(2*l))%nat by lia. rewrite segm_app. replace (map (fun j => e (Z.of_nat (2*l+j))) (seq 0 (k*(2*l)))) with (segm e (k*(2*l))). exact (rl_app _ _ _ _ A IH). unfold segm. apply map_ext. intro j. rewrite <- (P (Z.of_nat j)). f_equal. lia. }
 intro m. pose proof (Nat.div_mod m (2*l) ltac:(lia)) as D. pose proof (Nat.mod_upper_bound m (2*l) ltac:(lia)) as U. rewrite D. rewrite (Nat.mul_comm (2*l)),segm_app. set (r := (m mod (2*l))%nat) in *.
 set (Y := map (fun j => e (Z.of_nat (m/(2*l)*(2*l)+j))) (seq 0 r)). rewrite (red_rl _ Y). pose proof (red_len Y) as q. unfold Y in *. rewrite map_length,seq_length in q. lia. exact (rl_app _ _ _ _ (B _) (rl_fin Y)). Qed.
Lemma sd_seq (u:nat->nat) : (forall i, u i<>u (S i)) -> forall n, sd (List.rev (map u (seq 0 n))).
Proof. intros H. induction n as [|n IH]. exact I. rewrite seq_S,map_app,rev_app_distr. cbn [map rev app]. destruct n as [|n]. exact I. rewrite seq_S,map_app,rev_app_distr in *. cbn [map rev app] in *. split. apply not_eq_sym,H. exact IH. Qed.
Section L.
Variables (T:Type)(d:T)(Pn:nat->list T). Hypothesis PS : forall n, exists r, r<>[] /\ Pn (S n) = Pn n++r.
Lemma P_len n : (n<=length (Pn n))%nat. Proof. induction n as [|n IH]. lia. destruct (PS n) as [r [R E]]. rewrite E,app_length. destruct r; [congruence|]. cbn [length]. lia. Qed.
Lemma P_mon n m : (n<=m)%nat -> exists r, Pn m = Pn n++r. Proof. induction 1 as [|m _ [r E]]. exists []. now rewrite app_nil_r. destruct (PS m) as [r' [_ E']]. exists (r++r'). now rewrite E',E,app_assoc. Qed.
Definition lim (i:nat) : T := nth i (Pn (S i)) d.
Lemma lim_ok n i : (i<length (Pn n))%nat -> lim i = nth i (Pn n) d.
Proof. intro L. unfold lim. destruct (Nat.le_ge_cases n (S i)) as [q|q]. destruct (P_mon n (S i) q) as [r E]. rewrite E. now apply app_nth1. destruct (P_mon (S i) n q) as [r E]. rewrite E. symmetry. apply app_nth1. pose proof (P_len (S i)). lia. Qed.
End L.
Lemma map_lu (T:Type) (g:T->nat) (F:nat->T) (l:list T) (d:T) : (forall i, (i<length l)%nat -> F i = nth i l d) -> map (fun j => g (F j)) (seq 0 (length l)) = map g l.
Proof. revert F. induction l as [|x l IH]; intros F H. reflexivity. cbn [length seq map]. f_equal. f_equal. exact (H 0%nat ltac:(cbn; lia)). rewrite <- seq_shift,map_map. apply (IH (fun j => F (S j))). intros i Hi. exact (H (S i) ltac:(cbn [length]; lia)). Qed.
Lemma segm_lu (e:Z->nat) (l:list nat) : (forall i, (i<length l)%nat -> e (Z.of_nat i) = nth i l 0%nat) -> segm e (length l) = l.
Proof. intro H. unfold segm. rewrite <- (map_id l) at 2. exact (map_lu nat (fun x => x) (fun j => e (Z.of_nat j)) l 0%nat H). Qed.
Theorem de_l_arret_sans_fin : forall u:nat->nat, (forall i, lettre (u i)) -> exists (q:mouvement) (tau:Z->R) (e:Z->nat) (k:nat->nat), solution_globale 1 1 1 q /\ arret q 0 /\ sens q 0<>0 /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, type (e l) q (tau l)) /\ (forall t j, type j q t -> exists l, tau l = t /\ e l = j) /\
 (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\ tau (-1)%Z<0<tau 0%Z /\
 (forall n, (k n<k (S n))%nat) /\ (forall n, rl (segm e (k n)) (map u (seq 0 n)++List.rev f_)) /\ ((forall i, u i<>u (S i)) -> forall t, t<>0 -> ~arret q t).
Proof.
 intros u Hu. destruct atlas9 as [NP [NF [NB [TP [TF [TB [HP [HF [HB HR]]]]]]]]]. destruct atlasY as [NY [TY HY]]. destruct atlasZ as [NZ [TZ HZ]].
 set (vn := fun n => de1++map u (seq 0 n)). assert (Vl: forall n a, In a (vn n) -> lettre a). { intros n a Ha. unfold vn in Ha. apply in_app_or in Ha. destruct Ha as [Ha|Ha]. exact (de1_l a Ha). rewrite in_map_iff in Ha. destruct Ha as [j [<- _]]. apply Hu. }
 set (MT := Figures10.mot kP9 kF9 kY kZ nP nF nY nZ cP9 cF9 cY cZ NP NF NY NZ NB TP TF TY TZ TB). set (LFl := Figures10.LF kF9 nF cF9 NF TF). set (Al := List.rev (map rvl LFl)).
 assert (MTa: forall a m b, MT m (a++b) = MT m a++MT (fin_m m a) b). { induction a as [|x a IH]; intros m b. reflexivity. cbn [app]. unfold MT in *. cbn [Figures10.mot fin_m]. now rewrite IH,app_assoc. }
 assert (MTk: forall bs m, map lk (MT m bs) = mk m bs) by (intros; exact (Figures10.lk_mot kP9 kF9 kY kZ nP nF nY nZ cP9 cF9 cY cZ NP NF NY NZ NB TP TF TY TZ TB bs m)).
 assert (MTc: forall bs m, chem tm9 (base cP9 m) (MT m bs) (base cP9 (fin_m m bs))) by (intros; exact (Figures10.mot_ok kP9 kF9 kY kZ nP nF nY nZ cP9 cF9 cY cZ NP NF NY NZ NB TP TF TY TZ TB tm9 HP HF HB HY HZ eq_refl eq_refl eq_refl S0 S1 SY SZ bs m)).
 assert (CF: chem tm9 (cP9 0%nat) LFl (cF9 nF)) by exact (Figures10.chem_suite tm9 kF9 cF9 NF TF nF HF).
 assert (CA: chem tm9 (rC (cF9 nF)) Al (cP9 0%nat)). { pose proof (chem_rvl tm9 LFl _ _ CF) as q. rewrite S0 in q. exact q. }
 set (Pn := fun n => Al++MT false (flat_map bl (vn n))). assert (CP: forall n, chem tm9 (rC (cF9 nF)) (Pn n) (base cP9 (fin_m false (flat_map bl (vn n))))) by (intro n; exact (chem_app tm9 _ _ _ _ _ CA (MTc _ false))).
 assert (PS: forall n, exists r, r<>[] /\ Pn (S n) = Pn n++r).
 { intro n. exists (MT (fin_m false (flat_map bl (vn n))) (bl (u n))). split. { intro E. apply (f_equal (map lk)) in E. rewrite MTk in E. cbn [map] in E. destruct (Hu n) as [q|[q|q]]; rewrite q in E; destruct (fin_m false (flat_map bl (vn n))); discriminate E. }
   assert (E1: flat_map bl (vn (S n)) = flat_map bl (vn n)++bl (u n)). { unfold vn. rewrite seq_S,map_app,app_assoc,flat_map_app. cbn [map flat_map]. rewrite app_nil_r. reflexivity. }
   unfold Pn. rewrite E1,MTa. now rewrite app_assoc. }
 set (d := Li 0 (cF9 nF) (cF9 nF) (fun _ _ _ _ => 0) (fun _ => 0)). set (Fl := lim lien d Pn). assert (LO: forall n i, (i<length (Pn n))%nat -> Fl i = nth i (Pn n) d) by (intros; now apply lim_ok). assert (LL: forall n, (n<=length (Pn n))%nat) by (intro; now apply P_len).
 assert (FB: forall i, bonl tm9 (Fl i)). { intro i. pose proof (LL (S i)). rewrite (LO (S i)) by lia. apply (chem_nth tm9 d _ _ _ (CP (S i))). lia. }
 assert (F0: lg (Fl 0%nat) = rC (cF9 nF)). { pose proof (LL 1%nat). rewrite (LO 1%nat) by lia. apply (chem_nth tm9 d _ _ _ (CP 1%nat) 0%nat). lia. reflexivity. }
 assert (FS: forall i, ld (Fl i) = lg (Fl (S i))). { intro i. pose proof (LL (S (S i))). rewrite !(LO (S (S i))) by lia. apply (chem_nth tm9 d _ _ _ (CP (S (S i))) i); lia. }
 destruct (Infini13.existe tm9 (cF9 nF) NB TB Fl HB FB F0 FS) as [z [s HS]]. assert (T2: tous2 [2%nat]) by (intros k [<-|[]]; right; now left).
 destruct (Infini13.infini_ tm9 (cF9 nF) NB TB Fl tm9_0 HB HR FB F0 FS z s HS [2%nat] T2) as [G1 [G2 [G3 [G4 [G5 [G6 [G7 [G8 G9]]]]]]]].
 pose proof (Infini13.ea_lu tm9 (cF9 nF) NB TB Fl HB FB F0 FS z s HS [2%nat]) as RD. change (im3 [2%nat]) with (1,3,2)%nat in RD.
 set (q := mv 1 (Infini13.Qa (cF9 nF) NB TB Fl z s [2%nat])) in *. set (tau := Infini13.ta (cF9 nF) NB TB Fl s) in *. set (e := Infini13.ea (cF9 nF) NB TB Fl [2%nat]) in *.
 set (k := fun n => S (length (Pn n))).
 assert (SG: forall n, segm e (k n) = lets (1,3,2)%nat (3%nat::map lk (Pn n))).
 { intro n. pose proof (map_lu lien lk Fl (Pn n) d (LO n)) as E2. assert (E3: k n = length (lets (1,3,2)%nat (3%nat::map lk (Pn n)))) by (rewrite lets_len; cbn [length]; rewrite map_length; reflexivity). rewrite E3. apply segm_lu. intros i Hi. rewrite <- E3 in Hi. rewrite (RD i (length (Pn n))) by (unfold k in Hi; lia). rewrite E2. reflexivity. }
 assert (RR0: forall n, rl (segm e (k n)) (map u (seq 0 n)++List.rev f_)).
 { intro n. rewrite SG. unfold Pn. rewrite map_app,MTk. assert (Ea: map lk Al = List.rev (map rk lkF9)). { unfold Al. rewrite Figures10.lk_rvl. unfold LFl,Figures10.LF. now rewrite Figures10.lk_suite. } rewrite Ea.
   change (3%nat::List.rev (map rk lkF9)++mk false (flat_map bl (vn n))) with ((3%nat::List.rev (map rk lkF9))++mk false (flat_map bl (vn n))). rewrite lets_app,a0_noms,a0_def.
   destruct (tous kP9 kF9 kY kZ nP nF nY nZ bl (fun a Ha => proj1 (fin_ok a Ha)) (fun a Ha => proj2 (fin_ok a Ha)) (vn n) (Vl n) false) as [e1 _]. change (lets (1,2,3)%nat (mk false (flat_map bl (vn n))) = concat (map (V kP9 kF9 kY kZ nP nF nY nZ bl) (vn n))) in e1. rewrite e1.
   assert (N: vn n<>[]) by (unfold vn; intro Z; apply app_eq_nil in Z; exact (de1_n (proj1 Z))). eapply rl_trans. exact (rl_app _ _ _ _ (rl_fin a0) (rl_concat _ f_ lettre mots_ok (vn n) N (Vl n))). unfold vn.
   replace (a0++f_++(de1++map u (seq 0 n))++List.rev f_) with ((a0++f_++de1)++map u (seq 0 n)++List.rev f_) by (now rewrite <- !app_assoc). exact (rl_app _ _ _ _ bord1 (rl_fin _)). }
 exists q,tau,e,k. split. exact G1. split. exact G2. split. exact G8. split. exact G3. split. exact G4. split. exact G5. split. exact G6. split. exact G7.
 split. { intro n. unfold k. destruct (PS n) as [r [R E]]. rewrite E,app_length. destruct r; [congruence|]. cbn [length]. lia. }
 split. exact RR0. intros Nd t Nt A. destruct (G9 t Nt A) as [l [l1 [p1 p2]]]. set (n := (2*l+length (List.rev f_))%nat). pose proof (court e l l1 p1 p2 (k n)) as C1. rewrite (red_rl _ _ (RR0 n)) in C1. pose proof (red_long (map u (seq 0 n)) (List.rev f_) (sd_seq u Nd n)) as C2. rewrite map_length,seq_length in C2. unfold n in *. lia. Qed.
Print Assumptions de_l_arret_sans_fin.
