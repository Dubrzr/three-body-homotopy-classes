(* In English: for every finite word u there is a periodic solution which is at rest at 0 and at P, never in between, and whose syzygies between
   0 and P reduce to u. Stated in the vocabulary of the other files; EveryBrake.v translates it. *)
(* TOUT MOT, D'UN ARRET A L'AUTRE. Trois masses egales dans le plan, loi de Newton, moment cinetique nul, aucune collision.
   Pour TOUTE suite finie u de 1, 2, 3 (la suite vide comprise), il existe un mouvement periodique qui part de l'arret (les trois vitesses nulles), s'arrete de nouveau au bout d'un temps P,
   jamais entre les deux, et dont la suite d'alignements entre ces deux arrets devient u quand on efface les doublons. Il y en a d'aussi longs qu'on veut. *)
From Coq Require Import Reals ZArith Lra Lia List Bool Arith. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Arc Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Vols6 Point6 Real9 Chemin9 Repos9 Atlas9 Miroir10 Boucle10 Reseau10 Reduit10 Figures10 Atlas10 Familles10.
Require Import Frein13 Mots13. Import ListNotations. Open Scope R_scope.
Theorem entre_deux_arrets : forall (u:list nat) (N:nat), (forall a, In a u -> a = 1%nat \/ a = 2%nat \/ a = 3%nat) ->
 exists (q:mouvement) (P:R) (v:list nat) (tau:Z->R) (e:Z->nat), solution_globale 1 1 1 q /\ 0<P /\ arret q 0 /\ arret q P /\ (forall t, 0<t<P -> ~arret q t) /\ (forall t, memes_places q (t+2*P) t) /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, type (e l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ e l = k) /\
 (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\
 tau (-1)%Z<0<tau 0%Z /\ tau (Z.of_nat (length v)-1)%Z<P<tau (Z.of_nat (length v)) /\ sens q 0<>0 /\ (N<=length v)%nat /\
 (forall i, (i<length v)%nat -> e (Z.of_nat i) = nth i v 0%nat) /\ rl v u.
Proof.
 intros u N Hu. destruct atlas9 as [NP [NF [NB [TP [TF [TB [HP [HF [HB HR]]]]]]]]]. destruct atlasY as [NY [TY HY]]. destruct atlasZ as [NZ [TZ HZ]].
 set (M := (N+300+length (motk lkP9 lkF9 lkY lkZ false (reste u)))%nat). destruct (chemin_ok M u Hu) as [k1 _].
 set (Wl := Figures10.mot kP9 kF9 kY kZ nP nF nY nZ cP9 cF9 cY cZ NP NF NY NZ NB TP TF TY TZ TB false (chemin M u)).
 set (LFl := Figures10.LF kF9 nF cF9 NF TF).
 assert (CW: chem tm9 (cP9 0%nat) Wl (cP9 0%nat)).
 { pose proof (Figures10.mot_ok kP9 kF9 kY kZ nP nF nY nZ cP9 cF9 cY cZ NP NF NY NZ NB TP TF TY TZ TB tm9 HP HF HB HY HZ eq_refl eq_refl eq_refl S0 S1 SY SZ (chemin M u) false) as q. rewrite k1 in q. exact q. }
 assert (CF: chem tm9 (cP9 0%nat) LFl (cF9 nF)) by exact (Figures10.chem_suite tm9 kF9 cF9 NF TF nF HF).
 assert (CA: chem tm9 (rC (cF9 nF)) (List.rev (map rvl LFl)) (cP9 0%nat)). { pose proof (chem_rvl tm9 LFl _ _ CF) as q. rewrite S0 in q. exact q. }
 set (H := List.rev (map rvl LFl)++Wl++LFl). assert (CH: chem tm9 (rC (cF9 nF)) H (cF9 nF)) by exact (chem_app tm9 _ _ _ _ _ CA (chem_app tm9 _ _ _ _ _ CW CF)).
 assert (KH: map lk H = kchemin M u).
 { unfold H. rewrite !map_app,(Figures10.lk_rvl LFl). unfold LFl at 1 2,Figures10.LF. rewrite !Figures10.lk_suite. unfold Wl. rewrite Figures10.lk_mot. reflexivity. }
 assert (H0: H<>[]). { intro Z0. rewrite Z0 in KH. cbn [map] in KH. rewrite trous in KH. symmetry in KH. apply app_eq_nil in KH. destruct KH as [_ KH]. discriminate. }
 destruct (existe tm9 (cF9 nF) NB TB H HB CH H0) as [z [s HS]].
 assert (T2: tous2 [2%nat]) by (intros k [<-|[]]; right; now left).
 pose proof (frein_ tm9 (cF9 nF) NB TB H tm9_0 HB HR CH H0 z s HS [2%nat] T2) as F. destruct F as [F1 [F2 [F3 [F4 [F5 [F6 [F7 [F8 [F9 [F10 [F11 F12]]]]]]]]]]].
 pose proof (ea_lu tm9 (cF9 nF) NB TB H HB CH H0 z s HS [2%nat]) as F13. rewrite KH in F13. change (im3 [2%nat]) with (1,3,2)%nat in F13.
 set (Q0 := mv 1 (Qa (cF9 nF) NB TB H z s [2%nat])) in *. set (P := PP (cF9 nF) NB TB H s) in *. set (tau := ta (cF9 nF) NB TB H s) in *. set (e := ea (cF9 nF) NB TB H [2%nat]) in *.
 set (v := lets (1,3,2)%nat (3%nat::kchemin M u)) in *. assert (LV: length v = h H). { unfold v. rewrite lets_len. cbn [length]. rewrite <- KH,map_length. reflexivity. }
 exists Q0,P,v,tau,e. rewrite LV.
 split. exact F1. split. exact F2. split. exact F3. split. exact F4.
 split. { intros t Ht A. pose proof (trous M u) as TR. rewrite <- KH in TR. apply (pas_d_autre tm9 (cF9 nF) NB TB H tm9_0 HB CH H0 z s HS _ _ _ TR (XX3 M) (XX3 (S M)) ltac:(rewrite !XXl; lia) ltac:(rewrite XXl,ZZl; unfold M; lia) (mi (cF9 nF) NB TB H s 0+t)).
   unfold P,PP in Ht. lra. apply (arret_nul (Qa (cF9 nF) NB TB H z s [2%nat])) in A. exact (nul_act_inv [2%nat] _ A). apply (Qa_bon tm9 (cF9 nF) NB TB H tm9_0 HB CH H0 z s HS [2%nat]). }
 split. exact F5. split. exact F6. split. exact F7. split. exact F8. split. exact F9. split. exact F10. split. exact F11. split. exact F12.
 split. { rewrite <- LV. unfold v. rewrite lets_len. cbn [length]. rewrite trous,app_length,XXl. unfold M. lia. }
 split. exact F13. exact (lecture M u Hu). Qed.
Print Assumptions entre_deux_arrets.
