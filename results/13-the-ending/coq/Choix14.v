(* In English: the words. For every finite word u and every body k there is a list of loops around the merry-go-round such that the whole path, from rest
   to the escape, reads u once equal neighbours are erased, and the body that leaves is k (lecture_f). All computations are done by Coq's kernel. *)
(* Les mots : pour toute suite u et tout corps k, une liste de blocs telle que le chemin entier, de l'arret a l'ejection, se lise u, et que le corps ejecte soit k. *)
From Coq Require Import List Arith Bool ZArith Lia.
Require Import Norm6 Real9 Chemin9 Boucle10 Reduit10 Reduit11 Figures11 Tour11 Atlas9 Atlas10 Don9 Mots11. Import ListNotations. Open Scope nat_scope.
(* types des vols de la sortie E : sept tours de manege, puis trente et un vols *)
Definition lkE : list nat := fois 7 [1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2]++[1;2;1;2;2;1;2;1;1;2;1;2;1;1;1;1;1;1;1;1;2;1;2;1;1;1;1;1;1;1;1].
Definition eps_ : list nat := lets (1,2,3) lkE.
Lemma eps_noms : fs (1,2,3) lkE = (3,2,1). Proof. vm_compute. reflexivity. Qed.
Definition a0 : list nat := lets (1,3,2) (3::rev (map rk lkF)).
Lemma a0_noms : fs (1,3,2) (3::rev (map rk lkF)) = (1,2,3). Proof. vm_compute. reflexivity. Qed.
Definition de1 : list nat := red (rev f_++rev a0). Definition de2 : list nat := red (rev eps_++f_).
Lemma bord1 : rl (a0++f_++de1) []. Proof. pose proof (red_ok (a0++f_++de1)) as H. replace (red (a0++f_++de1)) with (@nil nat) in H by (vm_compute; reflexivity). exact H. Qed.
Lemma bord2 : rl (de2++rev f_++eps_) []. Proof. pose proof (red_ok (de2++rev f_++eps_)) as H. replace (red (de2++rev f_++eps_)) with (@nil nat) in H by (vm_compute; reflexivity). exact H. Qed.
Lemma que_123 (l:list nat) : forallb (fun a => Nat.eqb a 1||Nat.eqb a 2||Nat.eqb a 3) l = true -> forall a, In a l -> lettre a.
Proof. intros B a Ha. rewrite forallb_forall in B. specialize (B a Ha). clear Ha. apply orb_true_iff in B. destruct B as [B|B]. apply orb_true_iff in B. destruct B as [B|B]; apply Nat.eqb_eq in B; unfold lettre; auto. apply Nat.eqb_eq in B; unfold lettre; auto. Qed.
Lemma de1_l : forall a, In a de1 -> lettre a. Proof. apply que_123. vm_compute. reflexivity. Qed.
Lemma de2_l : forall a, In a de2 -> lettre a. Proof. apply que_123. vm_compute. reflexivity. Qed.
Lemma de1_n : de1<>[]. Proof. vm_compute. discriminate. Qed.
Lemma lets_map3' f l : forall s, lets (map3 f s) l = map f (lets s l) /\ fs (map3 f s) l = map3 f (fs s l).
Proof. induction l as [|k r IH]; intro s; cbn [lets fs map]. auto. assert (E: pas6 (map3 f s) k = map3 f (pas6 s k)) by (destruct s as [[p1 p2] p3]; destruct k as [|[|[|[|k]]]]; reflexivity). rewrite E. destruct (IH (pas6 s k)) as [a b]. rewrite a,b. split; auto. f_equal. destruct (pas6 s k) as [[p1 p2] p3]. reflexivity. Qed.
Lemma sg3_123 p : map3 (sg3 p) (1,2,3) = p. Proof. destruct p as [[a b] c]. reflexivity. Qed.
Lemma eps_p p : lets p lkE = map (sg3 p) eps_ /\ fs p lkE = map3 (sg3 p) (3,2,1).
Proof. destruct (lets_map3' (sg3 p) lkE (1,2,3)) as [a b]. rewrite sg3_123 in a,b. rewrite eps_noms in b. split; [exact a|exact b]. Qed.
(* l'echange de places p dont la parite est b et qui envoie 2 sur k *)
Definition choix (b:bool) (k:nat) : et3 := match b,k with true,1 => (3,1,2) | true,3 => (2,3,1) | true,_ => (1,2,3) | false,1 => (2,1,3) | false,3 => (1,3,2) | false,_ => (3,2,1) end.
Lemma choix_ok b k : lettre k -> six (choix b k) /\ paire (choix b k) = b /\ sg3 (choix b k) 2 = k.
Proof. unfold six. intros [->|[->| ->]]; destruct b; cbn; repeat split; auto 10. Qed.
(* les lettres a dicter *)
Definition dic (u:list nat) (p:et3) : list nat := de1++u++map (sg3 p) de2.
Definition par (u:list nat) : bool := Nat.even (length de1+(length u+length de2)).
Lemma dic_par u p : Nat.even (length (dic u p)) = par u. Proof. unfold dic,par. now rewrite !app_length,map_length. Qed.
Lemma sg_l p a : six p -> lettre a -> lettre (sg3 p a). Proof. unfold six,lettre. simpl. intros S A. repeat (destruct S as [S|S]; [rewrite <- S; destruct A as [->|[->| ->]]; cbn; auto|]). contradiction. Qed.
Lemma dic_l u p : six p -> (forall a, In a u -> lettre a) -> forall a, In a (dic u p) -> lettre a.
Proof. intros S H a Ha. unfold dic in Ha. apply in_app_or in Ha. destruct Ha as [Ha|Ha]. exact (de1_l a Ha). apply in_app_or in Ha. destruct Ha as [Ha|Ha]. exact (H a Ha). rewrite in_map_iff in Ha. destruct Ha as [x [<- Hx]]. apply sg_l; auto. exact (de2_l x Hx). Qed.
Definition ech_ (u:list nat) (k:nat) : et3 := choix (par u) k.
Definition blocs (u:list nat) (k:nat) : list bloc := flat_map bl (dic u (ech_ u k))++ex (ech_ u k).
Notation VV := (V kP9 kF9 kY kZ (fun i => nth i lkK 1) nP nF nY nZ 141 bl).
(* la lecture d'une suite de blocs suivie d'un echange de places *)
Lemma tous_n u : (forall a, In a u -> lettre a) -> forall m, lets (s0 m) (mk m (flat_map bl u)) = concat (map V_ u) /\ fs (s0 m) (mk m (flat_map bl u)) = s0 (if Nat.even (length u) then m else negb m) /\ fin_m m (flat_map bl u) = if Nat.even (length u) then m else negb m.
Proof. assert (EK: lkK = map (fun i => nth i lkK 1) (seq 0 141)) by (vm_compute; reflexivity).
 pose proof (tous kP9 kF9 kY kZ (fun i => nth i lkK 1) nP nF nY nZ 141 bl) as T. fold lkP lkF lkY lkZ in T. rewrite <- EK in T. exact (T (fun a Ha => proj1 (fin_ok a Ha)) (fun a Ha => proj2 (fin_ok a Ha)) u). Qed.
Lemma un_ex_n p m : six p -> negb m = paire p -> lets (s0 m) (mk m (ex p)) = VE_ p /\ fs (s0 m) (mk m (ex p)) = p /\ fin_m m (ex p) = false.
Proof. assert (EK: lkK = map (fun i => nth i lkK 1) (seq 0 141)) by (vm_compute; reflexivity).
 pose proof (un_ex kP9 kF9 kY kZ (fun i => nth i lkK 1) nP nF nY nZ 141 ex) as T. fold lkP lkF lkY lkZ in T. rewrite <- EK in T. exact (T (fun p Hp => proj1 (ex_noms p Hp)) (fun p Hp => proj2 (ex_noms p Hp)) p m). Qed.
Theorem blocs_ok u k : lettre k -> (forall a, In a u -> lettre a) -> let p := ech_ u k in
 fin_m false (blocs u k) = false /\ fs (1,2,3) (mk false (blocs u k)) = p /\ rl (lets (1,2,3) (mk false (blocs u k))) (f_++dic u p++map (sg3 p) (rev f_)).
Proof. intros Hk H p. destruct (choix_ok (par u) k Hk) as [S [Pa Sg]]. fold (ech_ u k) in S,Pa,Sg. fold p in S,Pa,Sg. pose proof (dic_l u p S H) as HL. pose proof (dic_par u p) as E.
 destruct (tous_n (dic u p) HL false) as [e1 [e2 e3]]. rewrite E in e2,e3. change (s0 false) with (1,2,3) in e1,e2. cbn [negb] in e2,e3. set (m := if par u then false else true) in *. destruct (un_ex_n p m S ltac:(unfold m; rewrite Pa; destruct (par u); reflexivity)) as [x1 [x2 x3]].
 unfold blocs. fold p. rewrite fin_app,e3,motk_app,lets_app,fs_app. rewrite e1,e2,e3,x1,x2,x3. split; [reflexivity|]. split; [reflexivity|].
 assert (N: dic u p<>[]). { unfold dic. intro Z. apply app_eq_nil in Z. exact (de1_n (proj1 Z)). } set (d := dic u p) in *.
 eapply rl_trans. exact (rl_app _ _ _ _ (rl_concat V_ f_ lettre mots_ok d N HL) (ex_ok p S)). rewrite <- !app_assoc. apply (rl_app f_ f_ _ _ (rl_fin f_)). apply (rl_app d d _ _ (rl_fin _)). rewrite app_assoc. exact (rl_app _ _ _ _ (rl_revf f_) (rl_fin _)). Qed.
(* la suite entiere, de l'arret a l'ejection *)
Definition kchemin (u:list nat) (k:nat) : list nat := rev (map rk lkF)++mk false (blocs u k)++lkE.
Theorem lecture_f u k : lettre k -> (forall a, In a u -> lettre a) -> rl (lets (1,3,2) (3::kchemin u k)) u /\ exists a c, fs (1,3,2) (3::kchemin u k) = (a,k,c).
Proof. intros Hk H. destruct (blocs_ok u k Hk H) as [_ [c1 c2]]. destruct (choix_ok (par u) k Hk) as [S [_ Sg]]. fold (ech_ u k) in S,Sg. set (p := ech_ u k) in *. cbv zeta in c1,c2. fold p in c1,c2. unfold kchemin. change (3::rev (map rk lkF)++mk false (blocs u k)++lkE) with ((3::rev (map rk lkF))++mk false (blocs u k)++lkE).
 destruct (eps_p p) as [e1 e2]. split.
 - rewrite lets_app,a0_noms,lets_app,c1,e1. fold a0. eapply rl_trans. apply (rl_app _ _ _ _ (rl_fin a0) (rl_app _ _ _ _ c2 (rl_fin _))). unfold dic. replace (a0++(f_++(de1++u++map (sg3 p) de2)++map (sg3 p) (rev f_))++map (sg3 p) eps_) with ((a0++f_++de1)++u++map (sg3 p) (de2++rev f_++eps_)) by (rewrite !map_app,<- !app_assoc; reflexivity).
   pose proof (rl_map (sg3 p) _ _ bord2) as b2. pose proof (rl_app _ _ _ _ bord1 (rl_app _ _ _ _ (rl_fin u) b2)) as K. cbn [map app] in K. now rewrite app_nil_r in K.
 - rewrite fs_app,a0_noms,fs_app,c1,e2. exists (sg3 p 3),(sg3 p 1). cbn [map3]. now rewrite Sg. Qed.
Print Assumptions lecture_f.
