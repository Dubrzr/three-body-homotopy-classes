(* Les recettes : trois lettres et cinq echanges de places, ecrits avec les cinq blocs. Tous les calculs de mots sont faits par le noyau. *)
From Coq Require Import List Arith Bool ZArith.
Require Import Real9 Chemin9 Boucle10 Reduit10 Figures11 Tour11 Atlas9 Atlas10 Don9. Import ListNotations. Open Scope nat_scope.
(* les types des vols des cinq blocs, sans rien d'autre *)
Definition lkP := map kP9 (seq 0 nP). Definition lkF := map kF9 (seq 0 nF). Definition lkY := map kY (seq 0 nY). Definition lkZ := map kZ (seq 0 nZ).
Definition lkK : list nat := [1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;1;2;1;2;1].
Notation mk := (motk lkP lkF lkY lkZ lkK).
Fixpoint fois {A} (n:nat) (l:list A) : list A := match n with O => [] | S n => l++fois n l end.
Definition L3_ := [FY;Fr]. Definition J5_ := [FZ;Fr]. Definition A_ := fois 17 [Tm]++[Fr].
Definition L1_ := L3_++J5_++L3_. Definition L2_ := (L3_++A_)++L1_++(A_++L3_).
Definition bl (a:nat) : list bloc := match a with 1 => L1_ | 2 => L2_ | _ => L3_ end.
(* l'echange de 1 et 2, puis celui de 1 et 3 *)
Definition E12_ := L3_++A_.
Definition E13_ := flat_map bl [1;3;2;1;3;2;1;3;2;1;3]++[FK;Fr].
Definition ex (p:et3) : list bloc := match p with (2,1,3) => E12_ | (3,2,1) => E13_ | (1,3,2) => E12_++E13_++E12_ | (2,3,1) => E13_++E12_ | (3,1,2) => E12_++E13_ | _ => E12_++E12_ end.
Definition tour_w : list nat := [1;2;3;1;3;2;1;3;2;1;3;2;3;1;2;3].
Definition f_ : list nat := fois 8 tour_w++[1;2;3;1;3;2;1].
Definition V_ (a:nat) : list nat := lets (1,2,3) (mk false (bl a)).
Definition V5_ : list nat := lets (1,2,3) (mk false J5_).
Lemma lit3 : red (V_ 3) = f_++[3]++rev f_. Proof. vm_compute. reflexivity. Qed.
Lemma lit5 : red V5_ = f_++[3;1;3]++rev f_. Proof. vm_compute. reflexivity. Qed.
Lemma lit2 : red (V_ 2) = f_++[2]++rev f_. Proof. vm_compute. reflexivity. Qed.
Lemma lit1 : V_ 1 = V_ 3++V5_++V_ 3. Proof. vm_compute. reflexivity. Qed.
Lemma mots_ok a : a = 1 \/ a = 2 \/ a = 3 -> rl (V_ a) (f_++[a]++rev f_).
Proof. pose proof (red_ok (V_ 3)) as r3. rewrite lit3 in r3. pose proof (red_ok V5_) as r5. rewrite lit5 in r5. pose proof (red_ok (V_ 2)) as r2. rewrite lit2 in r2. intros [->|[->| ->]]; auto.
 rewrite lit1. eapply rl_trans. exact (rl_prod f_ _ _ _ _ r3 (rl_prod f_ _ _ _ _ r5 r3)). apply rl_ctx. cbn [app]. apply (rl_pas [] 3 [1;3;3]). apply (rl_pas [1] 3 []). constructor. Qed.
Lemma fin_ok a : a = 1 \/ a = 2 \/ a = 3 -> fs (1,2,3) (mk false (bl a)) = (2,1,3) /\ fin_m false (bl a) = true.
Proof. intros [->|[->| ->]]; (split; [vm_compute; reflexivity|reflexivity]). Qed.
(* ---- les echanges ---- *)
Definition VE_ (p:et3) : list nat := lets (1,2,3) (mk false (ex p)).
Definition Fp (p:et3) := map (sg3 p) f_. Definition Rp (p:et3) := map (sg3 p) (rev f_).
Lemma couture p : rl (Rp p++Fp p) []. Proof. unfold Rp,Fp. rewrite <- map_app. pose proof (Reduit11.rl_map (sg3 p) _ _ (rl_revf f_)) as H. exact H. Qed.
Lemma colle a b p u v : rl a (u++Rp p) -> rl b (Fp p++v) -> rl (a++b) (u++v).
Proof. intros Ha Hb. eapply rl_trans. exact (rl_app _ _ _ _ Ha Hb). rewrite <- app_assoc. apply (rl_app u u _ _ (rl_fin u)). rewrite app_assoc. exact (rl_app _ _ _ _ (couture p) (rl_fin v)). Qed.
Lemma ex12 : red (VE_ (2,1,3)) = f_++Rp (2,1,3). Proof. vm_compute. reflexivity. Qed.
Lemma ex13 : red (VE_ (3,2,1)) = f_++Rp (3,2,1). Proof. vm_compute. reflexivity. Qed.
Lemma ex231 : red (VE_ (2,3,1)) = f_++Rp (2,3,1). Proof. vm_compute. reflexivity. Qed.
Lemma ex312 : red (VE_ (3,1,2)) = f_++Rp (3,1,2). Proof. vm_compute. reflexivity. Qed.
(* deux cas ou la couture f p(f^-1) contient un doublon : on lit bloc par bloc *)
Definition u1 := lets (1,2,3) (mk false E12_). Definition u2 := lets (1,2,3) (mk true E12_).
Definition t2 := lets (1,2,3) (mk true E13_). Definition s3 := fs (1,2,3) (mk true E13_). Definition t3 := lets s3 (mk false E12_).
Lemma ident_dec : VE_ (1,2,3) = u1++u2. Proof. vm_compute. reflexivity. Qed.
Lemma u1r : red u1 = f_++Rp (2,1,3). Proof. vm_compute. reflexivity. Qed.
Lemma u2r : red u2 = Fp (2,1,3)++Rp (1,2,3). Proof. vm_compute. reflexivity. Qed.
Lemma ex23_dec : VE_ (1,3,2) = u1++t2++t3. Proof. vm_compute. reflexivity. Qed.
Lemma t2r : red t2 = Fp (2,1,3)++Rp (3,1,2). Proof. vm_compute. reflexivity. Qed.
Lemma t3r : red t3 = Fp (3,1,2)++Rp (1,3,2). Proof. vm_compute. reflexivity. Qed.
Lemma ex_ok p : six p -> rl (VE_ p) (f_++map (sg3 p) (rev f_)).
Proof. unfold six. simpl. intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
 - rewrite ident_dec. pose proof (red_ok u1) as a. rewrite u1r in a. pose proof (red_ok u2) as b. rewrite u2r in b. exact (colle _ _ _ _ _ a b).
 - pose proof (red_ok (VE_ (3,2,1))) as a. now rewrite ex13 in a.
 - rewrite ex23_dec. pose proof (red_ok u1) as a. rewrite u1r in a. pose proof (red_ok t2) as b. rewrite t2r in b. pose proof (red_ok t3) as c. rewrite t3r in c. exact (colle _ _ _ _ _ a (colle _ _ _ _ _ b c)).
 - pose proof (red_ok (VE_ (2,3,1))) as a. now rewrite ex231 in a.
 - pose proof (red_ok (VE_ (3,1,2))) as a. now rewrite ex312 in a.
 - pose proof (red_ok (VE_ (2,1,3))) as a. now rewrite ex12 in a. Qed.
Lemma ex_noms p : six p -> fs (1,2,3) (mk false (ex p)) = (if paire p then p else ech p) /\ fin_m false (ex p) = negb (paire p).
Proof. unfold six. simpl. intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; (split; [vm_compute; reflexivity|vm_compute; reflexivity]). Qed.
Lemma f_ne : f_<>[]. Proof. discriminate. Qed.
Print Assumptions ex_ok.
