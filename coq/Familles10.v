(* TOUTES LES FAMILLES. Trois masses egales dans le plan, loi de Newton, moment cinetique nul, aucune collision.
   Pour TOUTE suite finie u de 1, 2, 3, de longueur paire et non vide, il existe un mouvement periodique, a une rotation pres, dont la suite d'alignements sur une periode
   devient u quand on efface les doublons (deux lettres voisines egales, la suite etant lue en rond).
   Si u n'a pas de doublon, u est donc la suite reduite du mouvement : chaque famille de Montgomery est realisee. *)
From Coq Require Import Reals ZArith Lra Lia List Bool Arith. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Arc Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Vols6 Point6 Real9 Chemin9 Atlas9 Miroir10 Boucle10 Reseau10 Tour10 Reduit10 Infini10 Figures10 Atlas10.
Import ListNotations. Open Scope R_scope.
Definition lkP9 := map kP9 (seq 0 nP). Definition lkF9 := map kF9 (seq 0 nF). Definition lkY := map kY (seq 0 nY). Definition lkZ := map kZ (seq 0 nZ).
(* les trois lettres, ecrites avec les blocs. g = huit tours et demi de manege ; chaque bloc L_ a se lit g a g^-1 *)
Fixpoint fois {A} (n:nat) (l:list A) : list A := match n with O => [] | S n => l++fois n l end.
Definition L3_ := [FY;Fr]. Definition J5_ := [FZ;Fr]. Definition A_ := fois 17 [Tm]++[Fr].
Definition L1_ := L3_++J5_++L3_. Definition L2_ := (L3_++A_)++L1_++(A_++L3_).
Definition bl (a:nat) : list bloc := match a with 1%nat => L1_ | 2%nat => L2_ | _ => L3_ end.
Definition tour_w : list nat := [1;2;3;1;3;2;1;3;2;1;3;2;3;1;2;3]%nat.
Definition f_ : list nat := fois 8 tour_w++[1;2;3;1;3;2;1]%nat.
Definition V_ (a:nat) : list nat := lets (1,2,3)%nat (motk lkP9 lkF9 lkY lkZ false (bl a)).
Definition V5_ : list nat := lets (1,2,3)%nat (motk lkP9 lkF9 lkY lkZ false J5_).
Lemma lit3 : red (V_ 3) = f_++[3%nat]++List.rev f_. Proof. vm_compute. reflexivity. Qed.
Lemma lit5 : red V5_ = f_++[3;1;3]%nat++List.rev f_. Proof. vm_compute. reflexivity. Qed.
Lemma lit2 : red (V_ 2) = f_++[2%nat]++List.rev f_. Proof. vm_compute. reflexivity. Qed.
Lemma lit1 : V_ 1 = V_ 3++V5_++V_ 3. Proof. vm_compute. reflexivity. Qed.
Lemma mots_ok a : lettre a -> rl (V_ a) (f_++[a]++List.rev f_).
Proof. pose proof (red_ok (V_ 3)) as r3. rewrite lit3 in r3. pose proof (red_ok V5_) as r5. rewrite lit5 in r5. pose proof (red_ok (V_ 2)) as r2. rewrite lit2 in r2. intros [->|[->| ->]]; auto.
 rewrite lit1. eapply rl_trans. exact (rl_prod f_ _ _ _ _ r3 (rl_prod f_ _ _ _ _ r5 r3)). apply rl_ctx. cbn [app]. apply (rl_pas [] 3%nat [1;3;3]%nat). apply (rl_pas [1%nat] 3%nat []). constructor. Qed.
Lemma fin_ok a : lettre a -> fs (1,2,3)%nat (motk lkP9 lkF9 lkY lkZ false (bl a)) = (2,1,3)%nat /\ fin_m false (bl a) = true.
Proof. intros [->|[->| ->]]; (split; [vm_compute; reflexivity|reflexivity]). Qed.
Theorem toutes_les_familles : forall u:list nat, u<>[] -> Nat.even (length u) = true -> (forall a, In a u -> a = 1%nat \/ a = 2%nat \/ a = 3%nat) ->
 exists (q:mouvement) (P a:R) (v:list nat) (tau:Z->R), solution_globale 1 1 1 q /\ 0<P /\ tourne q P a /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (length v))%Z = tau l+P) /\ (forall l, type (sig v l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ sig v l = k) /\
 (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\ se_reduit v u.
Proof. destruct atlas9 as [NP [NF [NB [TP [TF [TB [HP [HF [HB _]]]]]]]]]. destruct atlasY as [NY [TY HY]]. destruct atlasZ as [NZ [TZ HZ]].
 exact (reseau kP9 kF9 kY kZ nP nF nY nZ cP9 cF9 cY cZ NP NF NY NZ NB TP TF TY TZ TB tm9 tm9_0 HP HF HB HY HZ eq_refl eq_refl eq_refl S0 S1 SY SZ bl f_ mots_ok (fun a Ha => proj1 (fin_ok a Ha)) (fun a Ha => proj2 (fin_ok a Ha))). Qed.
Print Assumptions toutes_les_familles.
(* CHAQUE FAMILLE, D'UNE INFINITE DE FACONS. Meme enonce, avec autant d'alignements par periode qu'on veut : la reduction n'ajoute jamais de lettre, et on peut intercaler des doublons. *)
Lemma efface_len u v : efface u v -> (length v<=length u)%nat. Proof. intros [x a y|x y]; rewrite !app_length; simpl; lia. Qed.
Lemma reduit_len u v : se_reduit u v -> (length v<=length u)%nat. Proof. induction 1; auto. apply efface_len in H. lia. Qed.
Fixpoint doublons (n:nat) : list nat := match n with O => [] | S n => 1%nat::1%nat::doublons n end.
Lemma doublons_ok u n : se_reduit (u++doublons n) u.
Proof. induction n as [|n IH]; cbn [doublons]. rewrite app_nil_r. constructor. eapply sr_pas; [apply (ef_double u 1%nat (doublons n))|exact IH]. Qed.
Theorem une_infinite_de_facons : forall u:list nat, u<>[] -> Nat.even (length u) = true -> (forall a, In a u -> a = 1%nat \/ a = 2%nat \/ a = 3%nat) -> forall N:nat,
 exists (q:mouvement) (P a:R) (v:list nat) (tau:Z->R), solution_globale 1 1 1 q /\ 0<P /\ tourne q P a /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (length v))%Z = tau l+P) /\ (forall l, type (sig v l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ sig v l = k) /\
 (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\ (N<=length v)%nat /\ se_reduit v u.
Proof. intros u H0 H1 H2 N. assert (LD: length (doublons N) = (2*N)%nat) by (induction N; simpl in *; lia).
 destruct (toutes_les_familles (u++doublons N)) as [q [P [a [v [tau [G1 [G2 [G3 [G4 [G5 [G6 [G7 [G8 G9]]]]]]]]]]]]].
 - intro E. apply app_eq_nil in E. tauto. - rewrite app_length,LD,Nat.even_add,H1. replace (Nat.even (2*N)) with true. reflexivity. symmetry. apply Nat.even_spec. now exists N.
 - intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; auto. left. clear -Hb. induction N as [|N IH]; cbn [doublons In] in Hb; [contradiction|]. destruct Hb as [Hb|[Hb|Hb]]; auto.
 - exists q,P,a,v,tau. repeat (split; [assumption|]). split. apply reduit_len in G9. rewrite app_length,LD in G9. lia. eapply sr_trans. exact G9. apply doublons_ok. Qed.
Print Assumptions une_infinite_de_facons.
(* LES SUITES INFINIES. Pour toute suite u de 1, 2, 3, infinie dans les deux sens, une solution definie pour tout temps et une suite croissante de reperes k telles que, entre les reperes k i et k (i+n),
   les alignements, une fois les doublons effaces, se lisent f_ u_i ... u_(i+n-1) f_^-1 : le detour f_ (135 lettres) est le meme pour toutes les suites et tous les i, n. *)
Theorem toutes_les_suites : forall u:Z->nat, (forall i, u i = 1%nat \/ u i = 2%nat \/ u i = 3%nat) ->
 exists (q:mouvement) (tau:Z->R) (e:Z->nat) (k:Z->Z), solution_globale 1 1 1 q /\ (forall l, tau l+tm9<=tau (l+1)%Z) /\ (forall l, type (e l) q (tau l)) /\ (forall t j, type j q t -> exists l, tau l = t /\ e l = j) /\
 (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\ (forall i, k i<k (i+1))%Z /\ forall i n, (0<n)%nat -> rl (tranche e (k i) (Z.to_nat (k (i+Z.of_nat n)%Z-k i))) (f_++tranche u i n++List.rev f_).
Proof. destruct atlas9 as [NP [NF [NB [TP [TF [TB [HP [HF [HB _]]]]]]]]]. destruct atlasY as [NY [TY HY]]. destruct atlasZ as [NZ [TZ HZ]].
 exact (reseau_infini kP9 kF9 kY kZ nP nF nY nZ cP9 cF9 cY cZ NP NF NY NZ NB TP TF TY TZ TB tm9 tm9_0 HP HF HB HY HZ eq_refl eq_refl eq_refl S0 S1 SY SZ bl f_ mots_ok (fun a Ha => proj1 (fin_ok a Ha)) (fun a Ha => proj2 (fin_ok a Ha))). Qed.
Print Assumptions toutes_les_suites.
