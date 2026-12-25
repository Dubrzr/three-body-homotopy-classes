(* In English: for every infinite word u there is a bounded motion released from rest that follows u for ever, and arbitrarily close to its starting
   triangle there are, for each body k, starting triangles from which, also released from rest, the body k is expelled for ever. *)
(* Aussi pres qu'on veut du depart de chaque danse sans fin, il y a des departs d'ou le corps 1 est ejecte, d'autres ou c'est le 2, d'autres ou c'est le 3. *)
From Coq Require Import Reals ZArith Lra Lia List Bool Arith FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Num Suite Flot Code Arc Sym Ballet Code6 Depart6 Vol6 Fam6 Lien6 Appli6 Norm6 Forme6 Vols6 Point6 Real9 Chemin9 Repos9 Borne9 Sensible9 Don9 Atlas9 Miroir10 Boucle10 Reseau10 Reduit10 Atlas10 Reduit11 Tour11 Figures11 Mots11 Atlas11.
Require Import Evade14 Fini14 Chaine14 Fuite14 Choix14 Ejection14 Voisin14. Require Infini13 FreinsInf13. Import ListNotations. Open Scope R_scope.
Notation segm := FreinsInf13.segm.
Lemma rev_borne d TM L : (forall a, In a L -> lien_borne d TM a) -> forall a, In a (List.rev (map rvl L)) -> lien_borne d TM a.
Proof. intros H a Ha. apply in_rev in Ha. rewrite in_map_iff in Ha. destruct Ha as [b [<- Hb]]. now apply rvl_borne,H. Qed.
Lemma rev_borne_m d TM L : (forall a, In a L -> lien_borne d TM a) -> forall a, In a (List.rev (map mvl L)) -> lien_borne d TM a.
Proof. intros H a Ha. apply in_rev in Ha. rewrite in_map_iff in Ha. destruct Ha as [b [<- Hb]]. now apply mvl_borne,H. Qed.
Lemma app_borne d TM L M : (forall a, In a L -> lien_borne d TM a) -> (forall a, In a M -> lien_borne d TM a) -> forall a, In a (L++M) -> lien_borne d TM a.
Proof. intros H K a Ha. apply in_app_or in Ha. destruct Ha; auto. Qed.
Lemma suite_borne d TM k c N T n : (forall i, (i<=n)%nat -> loin_ d (c i)) -> (forall i t, (i<n)%nat -> Rabs t<=1 -> T i t<=TM) -> forall a, In a (suite k c N T n) -> lien_borne d TM a.
Proof. intros L U a Ha. unfold suite in Ha. rewrite in_map_iff in Ha. destruct Ha as [i [<- Hi]]. apply in_seq in Hi. split; [|split]; cbn [lg ld lT]. apply L; lia. apply L; lia. intros t Ht. apply U; auto. lia. Qed.
Lemma croissant (tau:nat->R) m : 0<tau 0%nat -> (forall i, (i<m)%nat -> tau i<tau (S i)) -> forall i, (i<=m)%nat -> 0<tau i.
Proof. intros H0 H. induction i as [|i IH]; intro L. exact H0. pose proof (H i ltac:(lia)). pose proof (IH ltac:(lia)). lra. Qed.
Section E.
Variables (nE:nat)(kE:nat->nat)(cE:nat->v4->v4)(NE:nat->v4->v4->R->i5->R)(TE:nat->R->R).
Hypotheses (HE:forall i, (i<nE)%nat -> maillon tm9 (kE i) (cE i) (cE (S i)) (NE i) (TE i))(BE:cE 0%nat = cP9 0%nat)(LE:map kE (seq 0 nE) = lkE)(HF:forall z, bx z -> crit (S6 (cE nE z))).
Variables (NP NF NY NZ NK:nat->v4->v4->R->i5->R)(NB:v4->v4->R->i5->R)(TP TF TY TZ TK:nat->R->R)(TB:R->R).
Hypotheses (HP:forall i, (i<nP)%nat -> maillon tm9 (kP9 i) (cP9 i) (cP9 (S i)) (NP i) (TP i))(HFr:forall i, (i<nF)%nat -> maillon tm9 (kF9 i) (cF9 i) (cF9 (S i)) (NF i) (TF i))
 (HB:maillon tm9 3 (cF9 nF) (rC (cF9 nF)) NB TB)(HR:retourne tm9 3 (cF9 nF) (rC (cF9 nF)) NB TB)
 (HY:forall i, (i<nY)%nat -> maillon tm9 (kY i) (cY i) (cY (S i)) (NY i) (TY i))(HZ:forall i, (i<nZ)%nat -> maillon tm9 (kZ i) (cZ i) (cZ (S i)) (NZ i) (TZ i))(HK:forall i, (i<nK)%nat -> maillon tm9 (kK i) (cK i) (cK (S i)) (NK i) (TK i)).
Variables (d TM a b:R). Hypotheses (d0:0<d)(LP:forall i, (i<=nP)%nat -> loin_ d (cP9 i))(LF:forall i, (i<=nF)%nat -> loin_ d (cF9 i))(LY:forall i, (i<=nY)%nat -> loin_ d (cY i))(LZ:forall i, (i<=nZ)%nat -> loin_ d (cZ i))
 (UP:forall i t, (i<nP)%nat -> Rabs t<=1 -> TP i t<=TM)(UF:forall i t, (i<nF)%nat -> Rabs t<=1 -> TF i t<=TM)(UY:forall i t, (i<nY)%nat -> Rabs t<=1 -> TY i t<=TM)(UZ:forall i t, (i<nZ)%nat -> Rabs t<=1 -> TZ i t<=TM)(UB:forall t, Rabs t<=1 -> TB t<=TM)(AF:forall t, TB t = a+b*t).
Notation MT := (Ejection14.MT NP NF NY NZ NK NB TP TF TY TZ TK TB). Notation Al := (Ejection14.Al NF TF). Notation LFl := (Ejection14.LFl NF TF). Notation LEl := (Ejection14.LEl nE kE cE NE TE).
Notation HH_ := (Ejection14.HH_ nE kE cE NE TE NP NF NY NZ NK NB TP TF TY TZ TK TB).
Notation borne := (lien_borne d TM).
Lemma LFl_b : forall x, In x LFl -> borne x. Proof. exact (suite_borne d TM kF9 cF9 NF TF nF LF UF). Qed.
Lemma lb_b (x:bloc) : x<>FK -> forall c, In c (lb kP9 kF9 kY kZ kK nP nF nY nZ nK cP9 cF9 cY cZ cK NP NF NY NZ NK NB TP TF TY TZ TK TB x) -> borne c.
Proof. pose proof (suite_borne d TM kP9 cP9 NP TP nP LP UP) as p. pose proof (suite_borne d TM kF9 cF9 NF TF nF LF UF) as f. pose proof (suite_borne d TM kY cY NY TY nY LY UY) as y. pose proof (suite_borne d TM kZ cZ NZ TZ nZ LZ UZ) as z.
 assert (B: borne (LB nF cF9 NB TB)). { split; [|split]; cbn [LB lg ld lT]. apply LF; lia. apply loin_rC,LF; lia. exact UB. }
 destruct x; intro N; cbn [lb].
 - exact (app_borne d TM _ _ p (rev_borne d TM _ p)).
 - apply app_borne. exact f. intros c [<-|Hc]. exact B. exact (rev_borne d TM _ f c Hc).
 - exact (app_borne d TM _ _ y (rev_borne_m d TM _ y)).
 - exact (app_borne d TM _ _ z (rev_borne_m d TM _ z)).
 - contradiction N; reflexivity. Qed.
Lemma MT_b bs : (forall x, In x bs -> x<>FK) -> forall m c, In c (MT m bs) -> borne c.
Proof. induction bs as [|x r IH]; intros H m c Hc. contradiction. unfold Ejection14.MT in Hc. cbn [mot] in Hc. apply in_app_or in Hc. destruct Hc as [Hc|Hc].
 - pose proof (lb_b x (H x ltac:(now left))) as L. destruct m; [|exact (L c Hc)]. rewrite in_map_iff in Hc. destruct Hc as [e [<- He]]. unfold avl. now apply rvl_borne,mvl_borne,L.
 - apply (IH ltac:(intros y Hy; apply H; now right) _ _ Hc). Qed.
Lemma bl_K c x : In x (bl c) -> x<>FK.
Proof. assert (K: forall l, forallb (fun x => match x with FK => false | _ => true end) l = true -> forall x, In x l -> x<>FK) by (intros l Hl y Hy ->; rewrite forallb_forall in Hl; specialize (Hl _ Hy); discriminate). destruct c as [|[|[|c]]]; apply K; reflexivity. Qed.
Theorem imprevu : exists M:R, forall u:nat->nat, (forall i, lettre (u i)) -> exists (q:mouvement) (tau:Z->R) (e:Z->nat) (kk:nat->nat), solution_globale 1 1 1 q /\ arret q 0 /\ energie 1 1 1 q 0 = -1 /\ sens q 0<>0 /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, type (e l) q (tau l)) /\ (forall t j, type j q t -> exists l, tau l = t /\ e l = j) /\ (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\ tau (-1)%Z<0<tau 0%Z /\
 (forall n, (kk n<kk (S n))%nat) /\ (forall n, rl (segm e (kk n)) (map u (seq 0 n)++List.rev f_)) /\ (forall t, borne_par M q t) /\
 forall (eps:R)(k:nat), 0<eps -> lettre k -> exists (q':mouvement)(T:R), solution_globale 1 1 1 q' /\ arret q' 0 /\ energie 1 1 1 q' 0 = -1 /\ departs_voisins eps q q' /\ 0<T /\ s_echappe q' k T.
Proof.
 exists (2*(1+(6*(/d)^2+6*TM^2))). intros u Hu.
 set (vn := fun n => de1++map u (seq 0 n)). assert (Vl: forall n x, In x (vn n) -> lettre x). { intros n x Hx. unfold vn in Hx. apply in_app_or in Hx. destruct Hx as [Hx|Hx]. exact (de1_l x Hx). rewrite in_map_iff in Hx. destruct Hx as [j [<- _]]. apply Hu. }
 pose proof (MTa NP NF NY NZ NK NB TP TF TY TZ TK TB) as Ma. pose proof (MTk NP NF NY NZ NK NB TP TF TY TZ TK TB) as Mk. pose proof (MTc NP NF NY NZ NK NB TP TF TY TZ TK TB HP HFr HB HY HZ HK) as Mc. pose proof (cAl NF TF HFr) as CA.
 set (Pn := fun n => Al++MT false (flat_map bl (vn n))). assert (CP: forall n, chem tm9 (rC (cF9 nF)) (Pn n) (base cP9 (fin_m false (flat_map bl (vn n))))) by (intro n; exact (chem_app tm9 _ _ _ _ _ CA (Mc _ false))).
 assert (PS: forall n, exists r, r<>[] /\ Pn (S n) = Pn n++r).
 { intro n. exists (MT (fin_m false (flat_map bl (vn n))) (bl (u n))). split. { intro E. apply (f_equal (map lk)) in E. rewrite Mk in E. cbn [map] in E. destruct (Hu n) as [q|[q|q]]; rewrite q in E; destruct (fin_m false (flat_map bl (vn n))); discriminate E. }
   assert (E1: flat_map bl (vn (S n)) = flat_map bl (vn n)++bl (u n)). { unfold vn. rewrite seq_S,map_app,app_assoc,flat_map_app. cbn [map flat_map]. rewrite app_nil_r. reflexivity. }
   unfold Pn. rewrite E1,Ma. now rewrite app_assoc. }
 set (dd := Chaine14.dm tm9 (cF9 nF)). set (Fl := FreinsInf13.lim lien dd Pn). assert (LO: forall n i, (i<length (Pn n))%nat -> Fl i = nth i (Pn n) dd) by (intros; now apply FreinsInf13.lim_ok). assert (LL: forall n, (n<=length (Pn n))%nat) by (intro; now apply FreinsInf13.P_len).
 assert (FB: forall i, bonl tm9 (Fl i)). { intro i. pose proof (LL (S i)). rewrite (LO (S i)) by lia. apply (chem_nth tm9 dd _ _ _ (CP (S i))). lia. }
 assert (F0: lg (Fl 0%nat) = rC (cF9 nF)). { pose proof (LL 1%nat). rewrite (LO 1%nat) by lia. apply (chem_nth tm9 dd _ _ _ (CP 1%nat) 0%nat). lia. reflexivity. }
 assert (FS: forall i, ld (Fl i) = lg (Fl (S i))). { intro i. pose proof (LL (S (S i))). rewrite !(LO (S (S i))) by lia. apply (chem_nth tm9 dd _ _ _ (CP (S (S i))) i); lia. }
 assert (Fb: forall i, borne (Fl i)). { intro i. pose proof (LL (S i)). rewrite (LO (S i)) by lia. assert (I: In (nth i (Pn (S i)) dd) (Pn (S i))) by (apply nth_In; lia). unfold Pn in I at 2. apply in_app_or in I. destruct I as [I|I]. exact (rev_borne d TM _ LFl_b _ I).
   apply (MT_b _ ltac:(intros x Hx; apply in_flat_map in Hx; destruct Hx as [c [_ Hx]]; exact (bl_K c x Hx)) _ _ I). }
 destruct (Infini13.existe tm9 (cF9 nF) NB TB Fl HB FB F0 FS) as [z [s HS]]. pose proof T2_ as T2.
 destruct (Infini13.infini_ tm9 (cF9 nF) NB TB Fl tm9_0 HB HR FB F0 FS z s HS couple_ks T2) as [G1 [G2 [G3 [G4 [G5 [G6 [G7 [G8 _]]]]]]]].
 pose proof (Infini13.ea_lu tm9 (cF9 nF) NB TB Fl HB FB F0 FS z s HS couple_ks) as RD. change (im3 couple_ks) with (1,3,2)%nat in RD.
 pose proof (borne_inf tm9 (cF9 nF) NB TB Fl tm9_0 HB HR FB F0 FS d TM d0 (LF nF (Nat.le_refl _)) UB Fb z s HS couple_ks) as BB.
 pose proof (Infini13.Qa_sol tm9 (cF9 nF) NB TB Fl tm9_0 HB FB F0 FS z s HS couple_ks) as SQa. pose proof (Infini13.HV tm9 (cF9 nF) NB TB Fl HB FB F0 FS z s HS) as HVi.
 set (Qi := Infini13.Qa (cF9 nF) NB TB Fl z s couple_ks) in *. set (q := mv 1 Qi) in *. set (tau := Infini13.ta (cF9 nF) NB TB Fl s) in *. set (e := Infini13.ea (cF9 nF) NB TB Fl couple_ks) in *.
 set (k := fun n => S (length (Pn n))).
 assert (SG: forall n, segm e (k n) = lets (1,3,2)%nat (3%nat::map lk (Pn n))).
 { intro n. pose proof (FreinsInf13.map_lu lien lk Fl (Pn n) dd (LO n)) as E2. assert (E3: k n = length (lets (1,3,2)%nat (3%nat::map lk (Pn n)))) by (rewrite lets_len; cbn [length]; rewrite map_length; reflexivity). rewrite E3. apply FreinsInf13.segm_lu. intros i Hi. rewrite <- E3 in Hi. rewrite (RD i (length (Pn n))) by (unfold k in Hi; lia). rewrite E2. reflexivity. }
 assert (RR0: forall n, rl (segm e (k n)) (map u (seq 0 n)++List.rev f_)).
 { intro n. rewrite SG. unfold Pn. rewrite map_app,Mk,(kAl NF TF).
   change (3%nat::List.rev (map rk lkF)++motk lkP lkF lkY lkZ Mots11.lkK false (flat_map bl (vn n))) with ((3%nat::List.rev (map rk lkF))++motk lkP lkF lkY lkZ Mots11.lkK false (flat_map bl (vn n))). rewrite lets_app,a0_noms. fold a0.
   destruct (tous_n (vn n) (Vl n) false) as [e1 _]. change (s0 false) with (1,2,3)%nat in e1. rewrite e1.
   assert (N: vn n<>[]) by (unfold vn; intro Z; apply app_eq_nil in Z; exact (de1_n (proj1 Z))). eapply rl_trans. exact (rl_app _ _ _ _ (rl_fin a0) (rl_concat V_ f_ lettre mots_ok (vn n) N (Vl n))). unfold vn.
   replace (a0++f_++(de1++map u (seq 0 n))++List.rev f_) with ((a0++f_++de1)++map u (seq 0 n)++List.rev f_) by (now rewrite <- !app_assoc). exact (rl_app _ _ _ _ bord1 (rl_fin _)). }
 assert (Mil: Infini13.mi (cF9 nF) NB TB Fl s 0%Z = TB (s 0%Z)/2). { unfold Infini13.mi. rewrite (tz_S (Infini13.Tz (cF9 nF) NB TB Fl s) 0%Z). rewrite (tz0 (Infini13.Tz (cF9 nF) NB TB Fl s)). unfold Infini13.Tz. cbn [Infini13.at_ Infini13.LBf lT]. field. }
 assert (Qd: Qi (-(TB (s 0%Z)/2)) = act couple_ks (S6 (cF9 nF (z 0%Z)))). { unfold Qi,Infini13.Qa. rewrite Mil. replace (TB (s 0%Z)/2+-(TB (s 0%Z)/2)) with 0 by ring. rewrite (proj1 (proj2 (Q_ok tm9 _ _ _ tm9_0 HVi))). reflexivity. }
 pose proof (HVi 0%Z) as V0. destruct V0 as [_ [Sa [_ [T0 _]]]]. unfold Infini13.Wz,Infini13.Tz in Sa,T0. cbn [Infini13.at_ Infini13.LBf lT lg] in Sa,T0. pose proof tm9_0 as tm0.
 assert (Ener: forall f, (forall A B, sol 1 f A B) -> forall w t0, sain w -> f t0 = act couple_ks (S6 w) -> arret (mv 1 f) 0 -> energie 1 1 1 (mv 1 f) 0 = -1).
 { intros f Sf w t0 Sw E0 A0. assert (Bf: forall t, bon (f t)) by (intro t; apply (Sf (t-1) (t+1)); lra). apply ene_energie. apply Bf. apply Infini13.arret_nul; auto. pose proof (Rle_abs t0). pose proof (Rle_abs (-t0)). rewrite Rabs_Ropp in *. pose proof (Rabs_pos t0). destruct (cons f (-(Rabs t0+1)) (Rabs t0+1) (Sf _ _) 0 t0 ltac:(lra) ltac:(lra)) as [_ ->]. rewrite E0. destruct Sw as [w1 [w2 w3]]. rewrite act_ene by now apply bon_S6. now apply ene_S6. }
 exists q,tau,e,k. split. exact G1. split. exact G2. split. exact (Ener Qi SQa _ _ Sa Qd G2). split. exact G8. split. exact G3. split. exact G4. split. exact G5. split. exact G6. split. exact G7.
 split. { intro n. unfold k. destruct (PS n) as [r [R E]]. rewrite E,app_length. destruct r; [congruence|]. cbn [length]. lia. }
 split. exact RR0. split. exact BB.
 (* un depart voisin d'ou le corps kj est ejecte *)
 intros eps kj He Hk. pose proof HS as [bz bs _].
 destruct (proche_depart P_ (posF9 nF) TB a b TM AF UB couple_ks Qi (z 0%Z) (s 0%Z) SQa Qd Sa (bs 0%Z) ltac:(lra) (eps/2) ltac:(lra)) as [x [x0 Hx]]. destruct (petit2 x x0) as [N HN].
 set (un_ := map u (seq 0 N)). assert (Ul: forall y, In y un_ -> lettre y) by (intros y Hy; unfold un_ in Hy; rewrite in_map_iff in Hy; destruct Hy as [j [<- _]]; apply Hu).
 pose proof (HH_c nE kE cE NE TE HE BE NP NF NY NZ NK NB TP TF TY TZ TK TB HP HFr HB HY HZ HK un_ kj Hk Ul) as CH. pose proof (HH_0 nE kE cE NE TE NP NF NY NZ NK NB TP TF TY TZ TK TB un_ kj) as Hn0. set (HL := HH_ un_ kj) in *.
 assert (EH: exists rest, HL = Pn N++rest). { set (R0 := flat_map bl (map (sg3 (ech_ un_ kj)) de2)++ex (ech_ un_ kj)). assert (EB: blocs un_ kj = flat_map bl (vn N)++R0).
   { unfold blocs,dic,vn. fold un_. rewrite (app_assoc de1 un_),flat_map_app,<- app_assoc. reflexivity. }
   exists (MT (fin_m false (flat_map bl (vn N))) R0++LEl). unfold HL,Ejection14.HH_. rewrite EB,Ma. unfold Pn. clearbody R0. rewrite <- !app_assoc. reflexivity. }
 destruct EH as [rest EH]. destruct (existe_f tm9 (cF9 nF) (cE nE) NB TB HL HB CH) as [z' [s' HS']].
 destruct (mouvement_f tm9 (cF9 nF) (cE nE) NB TB HL tm9_0 HB HR CH Hn0 HF couple_ks z' s' T2 HS') as [q' [Q' [tau' [Eq [SQ' [Qd' [K1 [K2 [K3 [K4 [K5 [_ [_ K8]]]]]]]]]]]]].
 pose proof (vol_0 tm9 (cF9 nF) NB TB HL HB z' s' HS') as V0'. destruct V0' as [_ [Sa' [_ [T0' _]]]]. pose proof HS' as [bz' bs' _].
 assert (Ag: forall l, (Z.abs l<=Z.of_nat N)%Z -> lN (Infini13.at_ (cF9 nF) NB TB Fl l) = lN (Chaine14.at_ tm9 (cF9 nF) NB TB HL l)).
 { intros l Hl. assert (J: forall i, (i<N)%nat -> Fl i = nth i HL dd) by (intros i Hi; pose proof (LL N); rewrite (LO N) by lia; rewrite EH; symmetry; apply app_nth1; lia).
   destruct (Infini13.cas3 l) as [->|[[i ->]|[i ->]]]. reflexivity. rewrite Infini13.at_p,Chaine14.at_p. fold dd. rewrite J by lia. reflexivity. rewrite Infini13.at_n,Chaine14.at_n. fold dd. rewrite J by lia. reflexivity. }
 assert (HCi: forall l, contr (lN (Infini13.at_ (cF9 nF) NB TB Fl l))) by (intro l; exact (proj1 (Infini13.at_bon tm9 (cF9 nF) NB TB Fl HB FB l))).
 destruct (proche_c _ _ HCi z z' s s' HS HS' N Ag N (Nat.le_refl N) 0%Z ltac:(lia)) as [D1 D2].
 exists q',(tau' (length HL)). split. exact K1. split. exact K2. split. { subst q'. exact (Ener Q' SQ' _ _ Sa' Qd' K2). } split.
 - subst q'. apply places_proches. apply (Hx Q' (z' 0%Z) (s' 0%Z) SQ' Qd' (bs' 0%Z)). lra. intro i. pose proof (D1 i). lra. lra.
 - split. exact (croissant tau' (length HL) K4 K5 _ (Nat.le_refl _)). assert (KH: map lk HL = kchemin un_ kj) by (apply HH_k; exact LE). rewrite KH in K8. change (im3 couple_ks) with (1,3,2)%nat in K8. destruct (lecture_f un_ kj Hk Ul) as [_ [aa [c L2]]]. rewrite L2 in K8. exact K8. Qed.
End E.
