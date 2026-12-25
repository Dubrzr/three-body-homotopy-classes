(* In English: two motions released from rest by nearly the same central flight start from nearly the same triangle (proche_depart); a motion that follows an
   infinite list of links with bounded durations and boxes away from infinity is bounded (borne_inf). *)
(* Deux mouvements issus du vol central avec des parametres voisins partent de triangles voisins ; un mouvement qui suit une suite infinie de maillons bornes reste borne. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Num Suite Flot Code Arc Bouts Sym Ballet Code6 Depart6 Vol6 Fam6 Lien6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Repos9 Voisin9 Sensible9 Borne9 Miroir10 Boucle10 Reseau10.
Require Infini13. Import ListNotations. Open Scope R_scope.
Lemma pm_proche k y y' e : (forall p c, Rabs (y p c-y' p c)<=e) -> forall p c, Rabs (pm k y p c-pm k y' p c)<=e.
Proof. intros H p c. assert (N: forall p c, Rabs (- y p c- - y' p c)<=e). { intros q d. replace (- y q d- - y' q d) with (-(y q d-y' q d)) by ring. rewrite Rabs_Ropp. apply H. } destruct k as [|[|[|[|k]]]]; auto; destruct p,c; unfold pm,ng; first [apply H|apply N]. Qed.
Lemma act_proche ks y y' e : (forall p c, Rabs (y p c-y' p c)<=e) -> forall p c, Rabs (act ks y p c-act ks y' p c)<=e.
Proof. intro H. induction ks as [|k r IH]; cbn [act]; auto. now apply pm_proche. Qed.
Section D.
Variables (P:BigZ.t)(A:pos)(TB:R->R)(a b TM:R). Hypotheses (AF:forall t, TB t = a+b*t)(UB:forall t, Rabs t<=1 -> TB t<=TM).
Notation cE := (carte P A).
Variables (ks:list nat)(F:R->etat)(z0:v4)(s0:R).
Hypotheses (SF:forall A B, sol 1 F A B)(F0:F (-(TB s0/2)) = act ks (S6 (cE z0)))(Sa:sain (cE z0))(s1:Rabs s0<=1)(t0:0<=TB s0).
Theorem proche_depart eps : 0<eps -> exists x, 0<x /\ forall F' z' s', (forall A B, sol 1 F' A B) -> F' (-(TB s'/2)) = act ks (S6 (cE z')) -> Rabs s'<=1 -> 0<=TB s' -> (forall i, Rabs (z0 i-z' i)<x) -> Rabs (s0-s')<x -> forall p c, Rabs (F 0 p c-F' 0 p c)<=eps.
Proof. intro He. set (mu := TB s0/2) in *. set (G := fun t => F (t-mu)).
 assert (SG: forall A B, sol 1 G A B). { intros A' B'. pose proof (sol_dec 1 F (A'-mu) (B'-mu) mu (SF _ _)) as q. replace (A'-mu+mu) with A' in q by ring. replace (B'-mu+mu) with B' in q by ring. exact q. }
 assert (G0: G 0 = act ks (S6 (cE z0))) by (unfold G; replace (0-mu) with (-mu) by ring; exact F0). assert (TM0: 0<=TM) by (pose proof (UB s0 s1); lra).
 destruct (dep_cont G TM TM0 SG (eps/2) ltac:(lra)) as [e1 [e10 He1]]. destruct (S6_proche P A z0 Sa e1 e10) as [e2 [e20 He2]]. destruct (sol_proche G mu SG (eps/2) ltac:(lra)) as [e3 [e30 He3]].
 set (x := Rmin e2 (e3/(Rabs b+1))). pose proof (Rabs_pos b) as b0. assert (x0: 0<x) by (unfold x; apply Rmin_pos; auto; apply Rdiv_lt_0_compat; lra). assert (xa: x<=e2) by apply Rmin_l. assert (xb: x<=e3/(Rabs b+1)) by apply Rmin_r.
 exists x. split. exact x0. intros F' z' s' SF' F0' s1' t0' Dz Ds p c. set (mu' := TB s'/2) in *. set (G' := fun t => F' (t-mu')).
 assert (SG': forall A B, sol 1 G' A B). { intros A' B'. pose proof (sol_dec 1 F' (A'-mu') (B'-mu') mu' (SF' _ _)) as q. replace (A'-mu'+mu') with A' in q by ring. replace (B'-mu'+mu') with B' in q by ring. exact q. }
 assert (G0': G' 0 = act ks (S6 (cE z'))) by (unfold G'; replace (0-mu') with (-mu') by ring; exact F0').
 assert (Dm: Rabs (mu-mu')<e3). { unfold mu,mu'. rewrite !AF. replace ((a+b*s0)/2-(a+b*s')/2) with (b*(s0-s')/2) by field. unfold Rdiv. rewrite !Rabs_mult,(Rabs_right (/2)) by lra. assert (Rabs (s0-s')<e3/(Rabs b+1)) by lra.
   assert (h: Rabs b*Rabs (s0-s')<=(Rabs b+1)*(e3/(Rabs b+1))) by (apply Rmult_le_compat; try apply Rabs_pos; lra). replace ((Rabs b+1)*(e3/(Rabs b+1))) with e3 in h by (field; lra). lra. }
 assert (mu0: 0<=mu'<=TM) by (pose proof (UB s' s1'); unfold mu'; lra).
 assert (E1: F 0 = G mu) by (unfold G; f_equal; ring). assert (E2: F' 0 = G' mu') by (unfold G'; f_equal; ring). rewrite E1,E2.
 replace (G mu p c-G' mu' p c) with ((G mu p c-G mu' p c)+(G mu' p c-G' mu' p c)) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (He3 mu' Dm p c).
 assert (Dq: forall p c, Rabs (G 0 p c-G' 0 p c)<=e1). { rewrite G0,G0'. apply act_proche. apply He2. intro i. pose proof (Dz i). lra. }
 pose proof (He1 G' SG' Dq mu' mu0 p c). lra. Qed.
End D.
Lemma places_proches (f f':R->etat) eps : (forall p c, Rabs (f 0 p c-f' 0 p c)<=eps/2) -> departs_voisins eps (mv 1 f) (mv 1 f').
Proof. intro V. assert (e0: 0<=eps/2) by (pose proof (V A3 CX); pose proof (Rabs_pos (f 0 A3 CX-f' 0 A3 CX)); lra).
 assert (L: forall al be:R, Rabs al<=2 -> Rabs be<=2 -> forall c, Rabs ((al*f 0 A3 c+be*f 0 A2 c)/(2+1)-(al*f' 0 A3 c+be*f' 0 A2 c)/(2+1))<=eps).
 { intros al be ha hb c. replace ((al*f 0 A3 c+be*f 0 A2 c)/(2+1)-(al*f' 0 A3 c+be*f' 0 A2 c)/(2+1)) with ((al*(f 0 A3 c-f' 0 A3 c)+be*(f 0 A2 c-f' 0 A2 c))/3) by field. unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/3)) by lra.
   pose proof (Rabs_triang (al*(f 0 A3 c-f' 0 A3 c)) (be*(f 0 A2 c-f' 0 A2 c))) as T. rewrite !Rabs_mult in T. pose proof (V A3 c). pose proof (V A2 c). assert (Rabs al*Rabs (f 0 A3 c-f' 0 A3 c)<=2*(eps/2)) by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs be*Rabs (f 0 A2 c-f' 0 A2 c)<=2*(eps/2)) by (apply Rmult_le_compat; auto using Rabs_pos). lra. }
 assert (r: forall r:R, r = 1 \/ r = -1 \/ r = 1+1 \/ r = -2 -> Rabs r<=2) by (intros r [->|[->|[->| ->]]]; unfold Rabs; destruct (Rcase_abs _); lra).
 unfold departs_voisins; cbn [mv x1 y1 x2 y2 x3 y3]. repeat split; apply L; apply r; auto. Qed.
(* ---- une suite infinie de maillons bornes ---- *)
Definition loin_ (d:R)(c:v4->v4) := forall z, bx z -> d<=c z K1 /\ d<=c z K2.
Definition lien_borne (d TM:R)(a:lien) := loin_ d (lg a) /\ loin_ d (ld a) /\ forall t, Rabs t<=1 -> lT a t<=TM.
Lemma loin_rC d c : loin_ d c -> loin_ d (rC c). Proof. intros H z Hz. destruct (H (sw z) (sw_bx z Hz)) as [a b]. split; [exact b|exact a]. Qed.
Lemma loin_mC d c : loin_ d c -> loin_ d (mC c). Proof. intros H z Hz. exact (H (sw z) (sw_bx z Hz)). Qed.
Lemma rvl_borne d TM a : lien_borne d TM a -> lien_borne d TM (rvl a). Proof. intros [H1 [H2 H3]]. split; [|split]; cbn [rvl lg ld lT]; auto using loin_rC. Qed.
Lemma mvl_borne d TM a : lien_borne d TM a -> lien_borne d TM (mvl a). Proof. intros [H1 [H2 H3]]. split; [|split]; cbn [mvl lg ld lT]; auto using loin_mC. Qed.
Section B.
Variables (tm:R)(cE:v4->v4)(NB:v4->v4->R->i5->R)(TB:R->R)(F:nat->lien).
Hypotheses (t0m:0<tm)(ML:maillon tm 3 cE (rC cE) NB TB)(RL:retourne tm 3 cE (rC cE) NB TB)(FB:forall i, bonl tm (F i))(F0:lg (F 0%nat) = rC cE)(FS:forall i, ld (F i) = lg (F (S i))).
Variables (d TM:R). Hypotheses (d0:0<d)(LE:loin_ d cE)(UB:forall t, Rabs t<=1 -> TB t<=TM)(LF:forall i, lien_borne d TM (F i)).
Variables (z:Z->v4)(s:Z->R). Hypothesis HS : solch Z (fun l => l+1)%Z (fun l => lN (Infini13.at_ cE NB TB F l)) z s.
Notation at_ := (Infini13.at_ cE NB TB F). Notation Kz := (Infini13.Kz cE NB TB F). Notation Wz := (Infini13.Wz cE NB TB F z). Notation Tz := (Infini13.Tz cE NB TB F s).
Notation Q := (Reseau10.Q Wz Tz). Notation tz := (Reseau10.tz Tz). Notation mi := (Infini13.mi cE NB TB F s).
Lemma at_borne l : lien_borne d TM (at_ l).
Proof. destruct (Infini13.cas3 l) as [->|[[i ->]|[i ->]]]. split; [exact LE|split; [now apply loin_rC|exact UB]]. rewrite Infini13.at_p. apply LF. rewrite Infini13.at_n. apply rvl_borne,LF. Qed.
Lemma HVz l : vol tm (Kz l) (Wz l) (Wz (l+1)%Z) (Tz l). Proof. exact (Infini13.HV tm cE NB TB F ML FB F0 FS z s HS l). Qed.
Lemma JJ_n l : (0<=l)%Z -> JJ (Q (tz l))<=6*(/d)^2.
Proof. intro H. pose proof (proj1 (proj2 (proj2 (proj2 (Q_ok tm Kz Wz Tz t0m HVz))))) as FF. destruct (FF (Z.to_nat l)) as [c [a [cs E]]]. rewrite <- (tz_pos Tz),Z2Nat.id in E by lia. rewrite E,JJ_rot,Pm_act,JJ_act by auto. unfold Reseau10.wf. rewrite Z2Nat.id by lia. destruct HS as [bz _ _]. destruct (at_borne l) as [q _]. destruct (q (z l) (bz l)). now apply JJ_S6. Qed.
Lemma ene_Q t : ene (Q t) = -1.
Proof. destruct (Q_ok tm Kz Wz Tz t0m HVz) as [Sq [E0 _]]. pose proof (Rle_abs t). pose proof (Rle_abs (-t)). rewrite Rabs_Ropp in *. pose proof (Rabs_pos t). destruct (cons Q (-(Rabs t+1)) (Rabs t+1) (Sq _ _) t 0) as [_ c2]; try lra. rewrite c2,E0. destruct (HVz 0%Z) as [_ [[w1 [w2 w3]] _]]. now apply ene_S6. Qed.
Theorem borne_inf ks : forall t, borne_par (2*(1+(6*(/d)^2+6*TM^2))) (mv 1 (Infini13.Qa cE NB TB F z s ks)) t.
Proof. pose proof (Infini13.Qs tm cE NB TB F t0m ML FB F0 FS z s HS) as SQ. pose proof (Infini13.tzi tm cE NB TB F ML FB F0 FS z s HS) as TI. pose proof (Infini13.tz_le tm cE NB TB F t0m ML FB F0 FS z s HS) as TL. pose proof (TI 0%Z) as i0. rewrite (tz0 Tz) in i0.
 assert (P: forall t, 0<=t -> JJ (Q (mi 0%Z+t))<=6*(/d)^2+6*TM^2).
 { intros t Ht. assert (m0: 0<=mi 0%Z) by (unfold Infini13.mi; rewrite (tz0 Tz); lra). destruct (decoupe tz tm t0m TI (mi 0%Z+t)) as [l [L1 L2]]. assert (l0: (0<=l)%Z). { destruct (Z_le_dec 0 l) as [q|q]; auto. exfalso. pose proof (TL (l+1)%Z 0%Z ltac:(lia)) as q'. rewrite (tz0 Tz) in q'. lra. }
   eapply Rle_trans. apply (bosse Q (tz l) (tz (l+1)%Z)). exact SQ. exact ene_Q. lra.
   assert (M: Rmax (JJ (Q (tz l))) (JJ (Q (tz (l+1)%Z)))<=6*(/d)^2) by (apply Rmax_lub; apply JJ_n; lia). pose proof (tz_S Tz l) as T. pose proof (TI l) as I. assert (U: Tz l<=TM). { destruct (at_borne l) as [_ [_ q]]. apply q. apply HS. } assert ((tz (l+1)%Z-tz l)^2<=TM^2) by nra. lra. }
 intro t. apply borne_mv. unfold Infini13.Qa. rewrite JJ_act. destruct (Rle_dec 0 t) as [q|q]. now apply P.
 pose proof (Infini13.arret_0 tm cE NB TB F t0m ML RL FB F0 FS z s HS) as N. pose proof (sym_arret Q _ SQ N t) as Sy. rewrite Sy,JJ_trv. replace (mi 0%Z-t) with (mi 0%Z+-t) by ring. apply P. lra. Qed.
End B.
