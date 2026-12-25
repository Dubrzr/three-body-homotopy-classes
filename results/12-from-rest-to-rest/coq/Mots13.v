(* In English: the words. Given u, the list of loops around the merry-go-round (chemin) whose word, between two rests, reduces to u by erasing
   only (lecture); a detour with a trivial element creates one longest gap (detour_ok, trous). All computations are done by Coq's kernel. *)
(* Les mots du theoreme des arrets, avec les quatre blocs du resultat X. Tous les calculs de mots sont faits par le noyau. *)
From Coq Require Import List Arith Bool ZArith Lia.
Require Frein13. Require Import Norm6 Real9 Chemin9 Boucle10 Reduit10 Don9 Atlas9 Atlas10 Figures10 Familles10.
Import ListNotations. Open Scope nat_scope.
Notation mk := (motk lkP9 lkF9 lkY lkZ).
Notation kbl := (kb lkP9 lkF9 lkY lkZ).
Definition nt := (1,2,3). Definition nt' := (2,1,3).
Definition w_ : list nat := [1;2;3;1;3;2;1;3;2;1;3;2;3;1;2;3]. Definition w'_ : list nat := [2;1;3;2;3;1;2;3;1;2;3;1;3;2;1;3].
Definition puis (m:nat) (l:list nat) : list nat := concat (repeat l m).
Lemma tour_n : lets nt (kbl Tm) = w_ /\ fs nt (kbl Tm) = nt. Proof. split; vm_compute; reflexivity. Qed.
Lemma tour_n' : lets nt' (kbl Tm) = w'_ /\ fs nt' (kbl Tm) = nt'. Proof. split; vm_compute; reflexivity. Qed.
Lemma arret_n : red (lets nt (kbl Fr)) = [3] /\ fs nt (kbl Fr) = nt'. Proof. split; vm_compute; reflexivity. Qed.
Lemma arret_n' : red (lets nt' (kbl Fr)) = [3] /\ fs nt' (kbl Fr) = nt. Proof. split; vm_compute; reflexivity. Qed.
Lemma mk_cons b l : retourne_miroir b = false -> mk false (b::l) = kbl b++mk false l. Proof. intro H. cbn [motk xorb]. now rewrite H. Qed.
Lemma tours_n s w : lets s (kbl Tm) = w -> fs s (kbl Tm) = s -> forall m l, lets s (mk false (repeat Tm m++l)) = puis m w++lets s (mk false l) /\ fs s (mk false (repeat Tm m++l)) = fs s (mk false l).
Proof. intros H1 H2. induction m as [|m IH]; intro l. split; reflexivity. cbn [repeat app]. rewrite mk_cons by reflexivity. rewrite lets_app,fs_app,H1,H2. destruct (IH l) as [a b]. rewrite a,b. split; [|reflexivity]. unfold puis. cbn [repeat concat]. now rewrite app_assoc. Qed.
Lemma puis_d m l : puis (S m) l = l++puis m l. Proof. reflexivity. Qed.
Lemma puis_S m l : puis (S m) l = puis m l++l.
Proof. induction m as [|m IH]. unfold puis. cbn [repeat concat app]. now rewrite app_nil_r. rewrite (puis_d (S m)),IH. rewrite app_assoc. f_equal. rewrite <- puis_d. exact IH. Qed.
Lemma sandwich : [3]++w'_ = rev w_++[3]. Proof. reflexivity. Qed.
Lemma sandwich_m m : [3]++puis m w'_ = puis m (rev w_)++[3].
Proof. induction m as [|m IH]. reflexivity. rewrite !puis_d. rewrite app_assoc,sandwich,<- !app_assoc. f_equal. exact IH. Qed.
Lemma defait m : rl (puis m w_++puis m (rev w_)) [].
Proof. induction m as [|m IH]. constructor. rewrite puis_S,(puis_d m (rev w_)). eapply rl_trans; [|exact IH]. replace ((puis m w_++w_)++rev w_++puis m (rev w_)) with (puis m w_++(w_++rev w_)++puis m (rev w_)) by (now rewrite <- !app_assoc).
 pose proof (rl_revf (rev w_)) as H. rewrite rev_involutive in H. exact (rl_ctx (puis m w_) (puis m (rev w_)) _ _ H). Qed.
(* un detour qui ne change rien au mot : M tours, l'arret, M+1 tours, l'arret, un tour. Il cree un seul plus long trou entre deux arrets *)
Definition detour (M:nat) : list bloc := repeat Tm M++[Fr]++repeat Tm (S M)++[Fr;Tm].
Lemma detour_ok M l : rl (lets nt (mk false (detour M++l))) (lets nt (mk false l)) /\ fs nt (mk false (detour M++l)) = fs nt (mk false l).
Proof. destruct tour_n as [a1 a2]. destruct tour_n' as [b1 b2]. destruct arret_n as [c1 c2]. destruct arret_n' as [d1 d2].
 unfold detour. rewrite <- !app_assoc. destruct (tours_n nt w_ a1 a2 M ([Fr]++repeat Tm (S M)++[Fr;Tm]++l)) as [e1 e2]. rewrite e1,e2. change ([Fr]++repeat Tm (S M)++[Fr;Tm]++l) with (Fr::(repeat Tm (S M)++[Fr;Tm]++l)). rewrite mk_cons by reflexivity. rewrite lets_app,fs_app,c2.
 destruct (tours_n nt' w'_ b1 b2 (S M) ([Fr;Tm]++l)) as [f1 f2]. rewrite f1,f2. change ([Fr;Tm]++l) with (Fr::Tm::l). rewrite mk_cons by reflexivity. rewrite lets_app,fs_app,d2. rewrite mk_cons by reflexivity. rewrite lets_app,fs_app,a1,a2. split; [|reflexivity].
 pose proof (red_ok (lets nt (kbl Fr))) as r1. rewrite c1 in r1. pose proof (red_ok (lets nt' (kbl Fr))) as r2. rewrite d1 in r2. set (V := lets nt (mk false l)).
 eapply rl_trans. apply (rl_app _ (puis M w_) _ ([3]++puis (S M) w'_++[3]++w_++V) (rl_fin _)). apply (rl_app _ [3] _ (puis (S M) w'_++[3]++w_++V) r1). apply (rl_app _ (puis (S M) w'_) _ ([3]++w_++V) (rl_fin _)). apply (rl_app _ [3] _ (w_++V) r2). constructor.
 replace ([3]++puis (S M) w'_++[3]++w_++V) with (([3]++puis (S M) w'_)++[3]++w_++V) by (now rewrite <- !app_assoc). rewrite sandwich_m,puis_S.
 replace (puis M w_++((puis M (rev w_)++rev w_)++[3])++[3]++w_++V) with ((puis M w_++puis M (rev w_)++rev w_)++3::3::(w_++V)) by (now rewrite <- !app_assoc). constructor.
 replace ((puis M w_++puis M (rev w_)++rev w_)++w_++V) with ((puis M w_++puis M (rev w_))++(rev w_++w_)++V) by (now rewrite <- !app_assoc).
 pose proof (rl_app _ _ _ _ (defait M) (rl_app _ _ _ _ (rl_revf w_) (rl_fin V))) as H. exact H. Qed.
(* l'echange des noms 1 et 2 *)
Definition ec (i:nat) : nat := match i with 1 => 2 | 2 => 1 | _ => i end.
Definition ec_ (b:bool) (i:nat) : nat := if b then i else ec i.
Definition noms (b:bool) : et3 := if b then (1,2,3) else (2,1,3).
Lemma rl_map (s:nat->nat) u v : rl u v -> rl (map s u) (map s v). Proof. induction 1. constructor. rewrite map_app in IHrl. rewrite map_app. cbn [map]. now constructor. Qed.
Lemma ec_id l : map (ec_ true) l = l. Proof. exact (map_id l). Qed.
(* du premier arret au manege, du manege au second arret *)
Definition a0 : list nat := lets (1,3,2) (3::rev (map rk lkF9)).
Definition phi : list nat := lets (1,2,3) lkF9.
Lemma a0_noms : fs (1,3,2) (3::rev (map rk lkF9)) = (1,2,3). Proof. vm_compute. reflexivity. Qed.
Definition de1 : list nat := red (rev f_++rev a0). Definition de2 : list nat := red (rev phi++f_).
Lemma bord1 : rl (a0++f_++de1) []. Proof. pose proof (red_ok (a0++f_++de1)) as H. replace (red (a0++f_++de1)) with (@nil nat) in H by (vm_compute; reflexivity). exact H. Qed.
Lemma bord2 : rl (de2++rev f_++phi) []. Proof. pose proof (red_ok (de2++rev f_++phi)) as H. replace (red (de2++rev f_++phi)) with (@nil nat) in H by (vm_compute; reflexivity). exact H. Qed.
Lemma que_123 (l:list nat) : forallb (fun a => Nat.eqb a 1||Nat.eqb a 2||Nat.eqb a 3) l = true -> forall a, In a l -> a = 1 \/ a = 2 \/ a = 3.
Proof. intros B a Ha. rewrite forallb_forall in B. specialize (B a Ha). clear Ha. apply orb_true_iff in B. destruct B as [B|B]. apply orb_true_iff in B. destruct B as [B|B]; apply Nat.eqb_eq in B; auto. apply Nat.eqb_eq in B; auto. Qed.
Lemma de1_l : forall a, In a de1 -> lettre a. Proof. apply que_123. vm_compute. reflexivity. Qed.
Lemma de2_l : forall a, In a de2 -> lettre a. Proof. apply que_123. vm_compute. reflexivity. Qed.
Lemma de1_n : de1<>[]. Proof. vm_compute. discriminate. Qed.
Lemma a0_def : lets (1,3,2) (3::rev (map rk lkF9)) = a0. Proof. reflexivity. Qed.
Lemma phi_def : lets (1,2,3) lkF9 = phi. Proof. reflexivity. Qed.
Global Opaque de1 de2 a0 phi.
(* la suite de lettres a dicter pour que le chemin entre les deux arrets se lise u *)
Definition dic (u:list nat) (b:bool) : list nat := de1++u++map (ec_ b) de2.
Definition pair_ (u:list nat) : bool := Nat.even (length (dic u true)).
Lemma dic_len u b : length (dic u b) = length (dic u true). Proof. unfold dic. now rewrite !app_length,!map_length. Qed.
Lemma ec_l b a : lettre a -> lettre (ec_ b a). Proof. unfold lettre. destruct b; cbn [ec_]; auto. intros [->|[->| ->]]; cbn; auto. Qed.
Lemma dic_l u b : (forall a, In a u -> lettre a) -> forall a, In a (dic u b) -> lettre a.
Proof. intros H a Ha. unfold dic in Ha. apply in_app_or in Ha. destruct Ha as [Ha|Ha]. exact (de1_l a Ha). apply in_app_or in Ha. destruct Ha as [Ha|Ha]. exact (H a Ha). rewrite in_map_iff in Ha. destruct Ha as [x [<- Hx]]. apply ec_l. exact (de2_l x Hx). Qed.
(* pour un nombre impair de lettres, une chaine de plus, qui echange les corps 1 et 2 sans rien ecrire *)
Definition E12 : list bloc := L3_++A_.
Definition ferme (b:bool) : list bloc := if b then [] else E12.
Definition VE := lets (1,2,3) (mk false E12).
Lemma ve_red : red VE = f_++map ec (rev f_). Proof. vm_compute. reflexivity. Qed.
Lemma ve_ok : rl VE (f_++map ec (rev f_)). Proof. pose proof (red_ok VE) as H. now rewrite ve_red in H. Qed.
Lemma ve_noms : fs (1,2,3) (mk false E12) = (1,2,3) /\ fin_m false E12 = true. Proof. split; vm_compute; reflexivity. Qed.
Lemma fin_neg bs : forall m, fin_m (negb m) bs = negb (fin_m m bs). Proof. induction bs as [|b r IH]; intro m; cbn [fin_m]; auto. rewrite <- IH. f_equal. destruct m,(retourne_miroir b); reflexivity. Qed.
Lemma ve_mir : lets (2,1,3) (mk true E12) = VE /\ fs (2,1,3) (mk true E12) = (2,1,3) /\ fin_m true E12 = false.
Proof. destruct ve_noms as [n1 n2]. split; [|split]. - change true with (negb false). rewrite motk_neg. change (2,1,3) with (ech (1,2,3)). exact (proj1 (lets_rk (mk false E12) (1,2,3))).
 - change true with (negb false). rewrite motk_neg. change (2,1,3) with (ech (1,2,3)) at 1. rewrite (proj2 (lets_rk (mk false E12) (1,2,3))),n1. reflexivity.
 - change true with (negb false). now rewrite fin_neg,n2. Qed.
(* le chemin sur le manege *)
Definition reste (u:list nat) : list bloc := flat_map bl (dic u (pair_ u))++ferme (pair_ u).
Definition chemin (M:nat) (u:list nat) : list bloc := detour M++reste u.
Notation VV := (V kP9 kF9 kY kZ nP nF nY nZ bl).
Lemma detour_fin M l : fin_m false (detour M++l) = fin_m false l.
Proof. unfold detour. assert (T: forall m l, fin_m false (repeat Tm m++l) = fin_m false l) by (clear; induction m as [|m IH]; intro l; cbn [repeat app fin_m retourne_miroir xorb]; auto). rewrite <- !app_assoc,T. cbn [app fin_m retourne_miroir xorb]. rewrite T. reflexivity. Qed.
Theorem chemin_ok M u : (forall a, In a u -> lettre a) -> let b := pair_ u in
 fin_m false (chemin M u) = false /\ fs (1,2,3) (mk false (chemin M u)) = noms b /\ rl (lets (1,2,3) (mk false (chemin M u))) (f_++dic u b++map (ec_ b) (rev f_)).
Proof. intros H b. pose proof (dic_l u b H) as HL. assert (E: Nat.even (length (dic u b)) = b) by (rewrite dic_len; reflexivity). assert (N: dic u b<>[]). { unfold dic. intro Z. apply app_eq_nil in Z. exact (de1_n (proj1 Z)). }
 destruct (tous kP9 kF9 kY kZ nP nF nY nZ bl (fun a Ha => proj1 (fin_ok a Ha)) (fun a Ha => proj2 (fin_ok a Ha)) (dic u b) HL false) as [e1 [e2 e3]]. change (lets (1,2,3) (mk false (flat_map bl (dic u b))) = concat (map VV (dic u b))) in e1. change (fs (1,2,3) (mk false (flat_map bl (dic u b))) = s0 (if Nat.even (length (dic u b)) then false else true)) in e2. cbn [negb] in e3. rewrite E in e2,e3.
 pose proof (rl_concat VV f_ lettre mots_ok (dic u b) N HL) as R. destruct (detour_ok M (reste u)) as [d1 d2]. unfold nt in d1,d2. unfold chemin. rewrite detour_fin,d2.
 set (m := if b then false else true) in *. assert (L0: lets (1,2,3) (mk false (reste u)) = concat (map VV (dic u b))++lets (s0 m) (mk m (ferme b))) by (unfold reste; fold b; rewrite motk_app,lets_app,e1,e2,e3; reflexivity).
 assert (L1: fs (1,2,3) (mk false (reste u)) = fs (s0 m) (mk m (ferme b))) by (unfold reste; fold b; rewrite motk_app,fs_app,e2,e3; reflexivity). assert (L2: fin_m false (reste u) = fin_m m (ferme b)) by (unfold reste; fold b; rewrite fin_app,e3; reflexivity).
 rewrite L1,L2. rewrite L0 in d1. clear L0 L1 L2 e1 e2 e3. subst m. destruct b; cbn [ferme s0 noms] in *.
 - split. reflexivity. split. reflexivity. cbn [motk lets] in d1. rewrite app_nil_r in d1. rewrite ec_id. exact (rl_trans _ _ _ d1 R).
 - split. exact (proj2 (proj2 ve_mir)). split. exact (proj1 (proj2 ve_mir)). rewrite (proj1 ve_mir) in d1. eapply rl_trans. exact d1. eapply rl_trans. exact (rl_app _ _ _ _ R ve_ok). rewrite <- !app_assoc. apply (rl_app f_ f_ _ _ (rl_fin f_)). apply (rl_app _ _ _ _ (rl_fin _)). rewrite app_assoc. exact (rl_app _ _ _ _ (rl_revf f_) (rl_fin _)). Qed.
(* la suite entiere entre les deux arrets *)
Definition kchemin (M:nat) (u:list nat) : list nat := rev (map rk lkF9)++mk false (chemin M u)++lkF9.
Theorem lecture M u : (forall a, In a u -> lettre a) -> rl (lets (1,3,2) (3::kchemin M u)) u.
Proof. intro H. destruct (chemin_ok M u H) as [_ [c1 c2]]. set (b := pair_ u) in *. unfold kchemin. change (3::rev (map rk lkF9)++mk false (chemin M u)++lkF9) with ((3::rev (map rk lkF9))++mk false (chemin M u)++lkF9).
 rewrite lets_app,a0_noms,lets_app,c1,a0_def. assert (E: lets (noms b) lkF9 = map (ec_ b) phi). { rewrite <- phi_def. rewrite <- (proj1 (Frein13.lets_map3 (ec_ b) lkF9 (1,2,3))). f_equal. destruct b; reflexivity. } rewrite E.
 eapply rl_trans. apply (rl_app _ _ _ _ (rl_fin a0) (rl_app _ _ _ _ c2 (rl_fin _))). unfold dic. replace (a0++(f_++(de1++u++map (ec_ b) de2)++map (ec_ b) (rev f_))++map (ec_ b) phi) with ((a0++f_++de1)++u++map (ec_ b) (de2++rev f_++phi)) by (rewrite !map_app,<- !app_assoc; reflexivity).
 pose proof (rl_map (ec_ b) _ _ bord2) as b2. pose proof (rl_app _ _ _ _ bord1 (rl_app _ _ _ _ (rl_fin u) b2)) as K. cbn [map app] in K. now rewrite app_nil_r in K. Qed.
(* entre les deux arrets, un trou plus long que tout ce qui suit : c'est ce qui exclut un autre arret *)
Definition kT : list nat := kbl Tm.
Lemma mk_tours m l : mk false (repeat Tm m++l) = puis m kT++mk false l.
Proof. induction m as [|m IH]. reflexivity. cbn [repeat app]. rewrite mk_cons by reflexivity. rewrite IH,puis_d,<- app_assoc. reflexivity. Qed.
Definition XX M := rev (map rk lkF9)++puis M kT++lkF9.
Definition ZZ0 u := rev (map rk lkF9)++kT++mk false (reste u)++lkF9.
Lemma trous M u : kchemin M u = XX M++3::XX (S M)++3::ZZ0 u.
Proof. unfold kchemin,chemin,XX,ZZ0,detour. set (r := reste u). rewrite <- !app_assoc. rewrite mk_tours. change ([Fr]++repeat Tm (S M)++[Fr;Tm]++r) with (Fr::(repeat Tm (S M)++[Fr;Tm]++r)). rewrite mk_cons by reflexivity. rewrite mk_tours. change ([Fr;Tm]++r) with (Fr::Tm::r). rewrite !mk_cons by reflexivity.
 fold kT. assert (E: kbl Fr = lkF9++3::rev (map rk lkF9)) by reflexivity. rewrite E. repeat (rewrite <- !app_assoc; cbn [app]). reflexivity. Qed.
Lemma puis_in m l (a:nat) : In a (puis m l) -> In a l. Proof. induction m as [|m IH]; intro H. destruct H. rewrite puis_d in H. apply in_app_or in H. destruct H; auto. Qed.
Lemma puis_len m l : length (puis m l) = m*length l. Proof. induction m as [|m IH]. reflexivity. rewrite puis_d,app_length,IH. reflexivity. Qed.
Lemma sans3 (l:list nat) : forallb (fun a => negb (Nat.eqb a 3)) l = true -> ~In 3 l. Proof. intros B H. rewrite forallb_forall in B. specialize (B 3 H). discriminate. Qed.
Lemma f3 : ~In 3 lkF9. Proof. apply sans3. vm_compute. reflexivity. Qed.
Lemma r3 : ~In 3 (rev (map rk lkF9)). Proof. apply sans3. vm_compute. reflexivity. Qed.
Lemma t3_ : ~In 3 kT. Proof. apply sans3. vm_compute. reflexivity. Qed.
Lemma XX3 M : ~In 3 (XX M). Proof. unfold XX. intro H. apply in_app_or in H. destruct H as [H|H]. exact (r3 H). apply in_app_or in H. destruct H as [H|H]. exact (t3_ (puis_in _ _ _ H)). exact (f3 H). Qed.
Lemma lF_ : length lkF9 = 132. Proof. vm_compute. reflexivity. Qed.
Lemma lR_ : length (rev (map rk lkF9)) = 132. Proof. vm_compute. reflexivity. Qed.
Lemma lT_ : length kT = 16. Proof. vm_compute. reflexivity. Qed.
Lemma XXl M : length (XX M) = 264+16*M. Proof. unfold XX. rewrite !app_length,puis_len,lF_,lR_,lT_. lia. Qed.
Lemma ZZl u : length (ZZ0 u) = 280+length (mk false (reste u)). Proof. unfold ZZ0. rewrite !app_length,lF_,lR_,lT_. lia. Qed.
Print Assumptions lecture.
