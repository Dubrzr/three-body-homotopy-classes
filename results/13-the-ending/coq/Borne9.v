(* Resultat IX, suite : les mouvements dictes restent bornes, avec une meme borne pour toutes les suites. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9 Listes9.
Import ListNotations. Open Scope R_scope.
(* vocabulaire : toutes les coordonnees des trois corps restent entre -M et M *)
Definition borne_par (M:R) (q:mouvement) (t:R) := (Rabs (x1 q t)<=M /\ Rabs (y1 q t)<=M) /\ (Rabs (x2 q t)<=M /\ Rabs (y2 q t)<=M) /\ (Rabs (x3 q t)<=M /\ Rabs (y3 q t)<=M).
(* somme des carres des trois distances, et sa derivee *)
Definition cc2 (y:etat) p := y p CX*y p CX+y p CY*y p CY.
Definition JJ (y:etat) := cc2 y A3+cc2 y A2+cc2 y A1.
Definition vv2 (y:etat) p := y p CX*y p CU+y p CY*y p CV.
Definition JD (y:etat) := 2*(vv2 y A3+vv2 y A2+vv2 y A1).
Lemma JJ0 y : 0<=JJ y. Proof. unfold JJ,cc2. pose proof (Rle_0_sqr (y A3 CX)). pose proof (Rle_0_sqr (y A3 CY)). pose proof (Rle_0_sqr (y A2 CX)). pose proof (Rle_0_sqr (y A2 CY)). pose proof (Rle_0_sqr (y A1 CX)). pose proof (Rle_0_sqr (y A1 CY)). unfold Rsqr in *. lra. Qed.
Lemma JJ_rot c s y : c^2+s^2 = 1 -> JJ (rot c s y) = JJ y. Proof. intro E. transitivity ((c^2+s^2)*JJ y). unfold JJ,cc2,rot. ring. rewrite E. ring. Qed.
Lemma JJ_pm k y : JJ (pm k y) = JJ y. Proof. destruct k as [|[|[|[|k]]]]; auto; unfold JJ,cc2,pm,ng; ring. Qed.
Lemma JJ_act ks y : JJ (act ks y) = JJ y. Proof. induction ks; simpl; auto. now rewrite JJ_pm. Qed.
Lemma JJ_trv y : JJ (trv y) = JJ y. Proof. reflexivity. Qed.
Lemma JJ_S6 w d : 0<d -> d<=w K1 -> d<=w K2 -> JJ (S6 w)<=6*(/d)^2.
Proof. intros d0 h1 h2. assert (r1: 0</w K1<=/d) by (split; [apply Rinv_0_lt_compat; lra|apply Rinv_le_contravar; lra]). assert (r2: 0</w K2<=/d) by (split; [apply Rinv_0_lt_compat; lra|apply Rinv_le_contravar; lra]).
 unfold JJ,cc2. cbn [S6]. set (u := /w K1) in *. set (v := /w K2) in *. set (m := /d) in *. assert (u*u<=m*m) by nra. assert (v*v<=m*m) by nra. assert (u*v<=m*m) by nra. nra. Qed.
Lemma P2d (u v:R->R) t du dv l : is_derive u t du -> is_derive v t dv -> l = du*v t+u t*dv -> is_derive (fun t => u t*v t) t l.
Proof. intros Hu Hv ->. evar_last. apply (is_derive_mult u v t du dv Hu Hv). intros; apply Rmult_comm. unfold plus,mult; simpl. ring. Qed.
Lemma PLd (u v:R->R) t du dv l : is_derive u t du -> is_derive v t dv -> l = du+dv -> is_derive (fun t => u t+v t) t l. Proof. intros Hu Hv ->. apply (is_derive_plus u v t du dv Hu Hv). Qed.
Lemma SCd (u:R->R) k t du l : is_derive u t du -> l = k*du -> is_derive (fun t => k*u t) t l. Proof. intros Hu ->. apply (is_derive_scal u). exact Hu. Qed.
Lemma dJJ f A B t : sol 1 f A B -> A<t<B -> is_derive (fun t => JJ (f t)) t (JD (f t)).
Proof. intros H Ht. destruct (H t Ht) as [_ D]. unfold JJ,cc2.
 assert (Q: forall p, is_derive (fun t => f t p CX*f t p CX+f t p CY*f t p CY) t (2*vv2 (f t) p)). { intro p. eapply PLd; [eapply P2d; [apply D|apply D|reflexivity]|eapply P2d; [apply D|apply D|reflexivity]|]. unfold vv2; cbn [champ]. ring. }
 eapply PLd; [eapply PLd; [apply (Q A3)|apply (Q A2)|reflexivity]|apply (Q A1)|]. unfold JD. ring. Qed.
Lemma dJD f A B t : sol 1 f A B -> A<t<B -> is_derive (fun t => JD (f t)) t (12*ene (f t)+6*(f t A3 CG+f t A2 CG+f t A1 CG)).
Proof. intros H Ht. destruct (H t Ht) as [[g [h1 [h2 [h3 h4]]]] D]. unfold JD,vv2.
 assert (Q: forall p, is_derive (fun t => f t p CX*f t p CU+f t p CY*f t p CV) t (f t p CU*f t p CU+f t p CV*f t p CV+(f t p CX*champ 1 (f t) p CU+f t p CY*champ 1 (f t) p CV))). { intro p. eapply PLd; [eapply P2d; [apply D|apply D|reflexivity]|eapply P2d; [apply D|apply D|reflexivity]|]. cbn [champ]. ring. }
 eapply SCd. eapply PLd; [eapply PLd; [apply (Q A3)|apply (Q A2)|reflexivity]|apply (Q A1)|reflexivity]. destruct (g A3) as [_ e3]. destruct (g A2) as [_ e2]. destruct (g A1) as [_ e1].
 assert (E: 2*((f t A3 CX*champ 1 (f t) A3 CU+f t A3 CY*champ 1 (f t) A3 CV)+(f t A2 CX*champ 1 (f t) A2 CU+f t A2 CY*champ 1 (f t) A2 CV)+(f t A1 CX*champ 1 (f t) A1 CU+f t A1 CY*champ 1 (f t) A1 CV)) = -6*(f t A3 CG*(f t A3 CG^2*(f t A3 CX^2+f t A3 CY^2))+f t A2 CG*(f t A2 CG^2*(f t A2 CX^2+f t A2 CY^2))+f t A1 CG*(f t A1 CG^2*(f t A1 CX^2+f t A1 CY^2)))).
 { unfold champ,sg,cr. rewrite h1,h2. field. }
 rewrite e1,e2,e3 in E. unfold ene. lra. Qed.
Lemma tac (g dg:R->R) a b : a<b -> (forall x, a<=x<=b -> is_derive g x (dg x)) -> exists c, a<=c<=b /\ g b-g a = dg c*(b-a).
Proof. intros ab H. destruct (MVT_gen g a b dg) as [c [Hc E]]; rewrite ?(Rmin_left a b),?(Rmax_right a b) in * by lra. - intros x Hx. apply H. lra. - intros x Hx. apply continuity_pt_filterlim. apply (ex_derive_continuous g). eexists. now apply H. - now exists c. Qed.
(* entre deux instants, la somme des carres depasse de peu ses valeurs aux bouts : sa derivee seconde est au moins -12 *)
Lemma bosse f a b t : (forall A B, sol 1 f A B) -> (forall t, ene (f t) = -1) -> a<=t<=b -> JJ (f t)<=Rmax (JJ (f a)) (JJ (f b))+6*(b-a)^2.
Proof. intros S En [t1 t2]. pose proof (Rmax_l (JJ (f a)) (JJ (f b))) as ma. pose proof (Rmax_r (JJ (f a)) (JJ (f b))) as mb. set (M := Rmax (JJ (f a)) (JJ (f b))) in *. assert (sq: 0<=6*(b-a)^2) by nra.
 destruct (Req_dec a t) as [<-|na]. lra. destruct (Req_dec t b) as [->|nb]. lra. assert (at_: a<t) by lra. assert (tb: t<b) by lra.
 assert (D1: forall x, is_derive (fun x => JJ (f x)+6*(x*x)) x (JD (f x)+12*x)). { intro x. eapply PLd. apply (dJJ f (x-1) (x+1)); [apply S|lra]. eapply SCd. eapply P2d; [apply is_derive_id|apply is_derive_id|reflexivity]. reflexivity. unfold one; simpl. ring. }
 assert (D2: forall x, is_derive (fun x => JD (f x)+12*x) x (6*(f x A3 CG+f x A2 CG+f x A1 CG))). { intro x. eapply PLd. apply (dJD f (x-1) (x+1)); [apply S|lra]. eapply SCd; [apply is_derive_id|reflexivity]. rewrite En. unfold one; simpl. ring. }
 destruct (tac _ _ a t at_ (fun x _ => D1 x)) as [c1 [I1 E1]]. destruct (tac _ _ t b tb (fun x _ => D1 x)) as [c2 [I2 E2]].
 assert (Mo: JD (f c1)+12*c1<=JD (f c2)+12*c2). { destruct (Req_dec c1 c2) as [->|n]. lra. destruct (tac _ _ c1 c2 ltac:(lra) (fun x _ => D2 x)) as [c3 [_ E3]]. assert (B: bon (f c3)) by (apply (S (c3-1) (c3+1)); lra). destruct B as [g _]. destruct (g A3) as [g3 _]. destruct (g A2) as [g2 _]. destruct (g A1) as [g1 _]. assert (0<=6*(f c3 A3 CG+f c3 A2 CG+f c3 A1 CG)*(c2-c1)) by (apply Rmult_le_pos; lra). lra. }
 cbv beta in E1,E2. set (p1 := JD (f c1)+12*c1) in *. set (p2 := JD (f c2)+12*c2) in *. set (Jt := JJ (f t)) in *. set (Ja := JJ (f a)) in *. set (Jb := JJ (f b)) in *.
 assert (K: (Jt+6*(t*t)-(Ja+6*(a*a)))*(b-t)<=(Jb+6*(b*b)-(Jt+6*(t*t)))*(t-a)). { rewrite E1,E2. replace (p1*(t-a)*(b-t)) with (p1*((t-a)*(b-t))) by ring. replace (p2*(b-t)*(t-a)) with (p2*((t-a)*(b-t))) by ring. apply Rmult_le_compat_r; auto. apply Rmult_le_pos; lra. }
 assert (K2: Jt*(b-a)<=(M+6*((t-a)*(b-t)))*(b-a)). { assert (Ja*(b-t)<=M*(b-t)) by (apply Rmult_le_compat_r; lra). assert (Jb*(t-a)<=M*(t-a)) by (apply Rmult_le_compat_r; lra). replace ((M+6*((t-a)*(b-t)))*(b-a)) with (M*(b-t)+M*(t-a)+6*((a*a)*(b-t)+(b*b)*(t-a)-(t*t)*(b-a))) by ring. lra. }
 apply Rmult_le_reg_r in K2; [|lra]. assert ((t-a)*(b-t)<=(b-a)^2) by nra. lra. Qed.
Lemma borne_mv Q t C : JJ (Q t)<=C -> borne_par (2*(1+C)) (mv 1 Q) t.
Proof. intro H. assert (g: forall x y:R, x*x<=C -> y*y<=C -> forall a b, Rabs a<=2 -> Rabs b<=2 -> Rabs ((a*x+b*y)/(2+1))<=2*(1+C)).
 { intros x y hx hy a b ha hb. assert (hh: forall z, z*z<=C -> Rabs z<=1+C) by (intros z hz; unfold Rabs; destruct (Rcase_abs z); nra). pose proof (hh x hx). pose proof (hh y hy). unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/(2+1))) by lra. pose proof (Rabs_triang (a*x) (b*y)) as T. rewrite !Rabs_mult in T. pose proof (Rabs_pos x). pose proof (Rabs_pos y). pose proof (Rabs_pos a). pose proof (Rabs_pos b). assert (Rabs a*Rabs x<=2*(1+C)) by (apply Rmult_le_compat; lra). assert (Rabs b*Rabs y<=2*(1+C)) by (apply Rmult_le_compat; lra). assert (0<=1+C) by lra. lra. }
 unfold JJ,cc2 in H. pose proof (Rle_0_sqr (Q t A3 CX)). pose proof (Rle_0_sqr (Q t A3 CY)). pose proof (Rle_0_sqr (Q t A2 CX)). pose proof (Rle_0_sqr (Q t A2 CY)). pose proof (Rle_0_sqr (Q t A1 CX)). pose proof (Rle_0_sqr (Q t A1 CY)). unfold Rsqr in *.
 assert (r: forall z:R, z = 1 \/ z = -1 \/ z = 1+1 \/ z = -2 -> Rabs z<=2) by (intros z [->|[->|[->| ->]]]; unfold Rabs; destruct (Rcase_abs _); lra).
 unfold borne_par; cbn [mv x1 y1 x2 y2 x3 y3]. repeat split; apply g; try lra; apply r; auto. Qed.
(* ---- toute la chaine reste bornee ---- *)
Section Bn.
Variables (kP kF:nat->nat) (cP cF:nat->v4->v4) (NP NF:nat->v4->v4->R->i5->R) (NB:v4->v4->R->i5->R) (TP TF:nat->R->R) (TB:R->R) (tm:R).
Hypothesis t0m : 0<tm.
Hypothesis MP : forall i, (i<nP)%nat -> maillon tm (kP i) (cP i) (cP (S i)) (NP i) (TP i).
Hypothesis MF : forall i, (i<nF)%nat -> maillon tm (kF i) (cF i) (cF (S i)) (NF i) (TF i).
Hypothesis ML : maillon tm 3 (cF nF) (rC (cF nF)) NB TB.
Hypotheses (B0:cF O = cP O)(SB:rC (cP O) = cP O)(SA:rC (cP nP) = cP nP).
Variables dd TM : R. Hypothesis d0 : 0<dd.
Hypothesis LP : forall i z, (i<=nP)%nat -> bx z -> dd<=cP i z K1 /\ dd<=cP i z K2. Hypothesis LF : forall i z, (i<=nF)%nat -> bx z -> dd<=cF i z K1 /\ dd<=cF i z K2.
Hypothesis UP : forall i t, (i<nP)%nat -> Rabs t<=1 -> TP i t<=TM. Hypothesis UF : forall i t, (i<nF)%nat -> Rabs t<=1 -> TF i t<=TM. Hypothesis UB : forall t, Rabs t<=1 -> TB t<=TM.
Variable ty : Z->lt6. Hypotheses (Hb:forall l, bon6 (ty l))(Hc:forall l, comp6 (ty l) (ty (l+1)%Z)).
Notation Nt := (Nt NP NF NB). Notation Tt := (Tt TP TF TB).
Variables (z:Z->v4) (s:Z->R).
Hypothesis HZ : solch Z (fun l => l+1)%Z (fun l => Nt (ty l)) z s.
Notation Wz := (Wz cP cF ty z). Notation tz := (tz TP TF TB ty s). Notation Q := (Qz cP cF TP TF TB ty z s). Notation Qo := (Qo cP cF TP TF TB ty z s). Notation mil := (mil TP TF TB ty s).
Notation kf := (kf kP kF ty). Notation Tf := (Tf TP TF TB ty s). Notation wf := (wf cP cF ty z).
Lemma sw_bx' w : bx w -> bx (sw w). Proof. intros H [| | |]; cbn [sw]; apply H. Qed.
Lemma Wlow l : dd<=Wz l K1 /\ dd<=Wz l K2.
Proof. destruct HZ as [a b d]. pose proof (a l) as Hz. pose proof (Hb l) as B. unfold Chemin9.Wz. destruct (ty l) as [i|i|i|i|]; cbn [bon6 Chemin9.gau] in *; try (apply LP; auto; lia); try (apply LF; auto; lia); unfold rC; cbn [RR].
 - destruct (LP (S i) (sw (z l)) ltac:(lia) (sw_bx' _ Hz)). auto. - destruct (LF (S i) (sw (z l)) ltac:(lia) (sw_bx' _ Hz)). auto. Qed.
Lemma Tup l : Tt (ty l) (s l)<=TM.
Proof. destruct HZ as [a b d]. pose proof (b l) as Hs. pose proof (Hb l) as B. destruct (ty l) as [i|i|i|i|]; cbn [bon6 Chemin9.Tt] in *; auto. Qed.
Definition Cb := 6*(/dd)^2+6*TM^2.
Lemma JJ_tz l : (0<=l)%Z -> JJ (Q (tz l))<=6*(/dd)^2.
Proof. intro H. destruct (QokG kP kF cP cF NP NF NB TP TF TB tm t0m MP MF ML B0 SB SA ty Hb Hc z s HZ) as [_ [_ [_ F]]]. destruct (F (Z.to_nat l)) as [c [a [cs E]]]. rewrite <- (tz_pos TP TF TB ty s) in E. rewrite Z2Nat.id in E by lia. rewrite E,JJ_rot,Pm_act,JJ_act by auto. unfold Chemin9.wf. destruct (Wlow (Z.of_nat (Z.to_nat l))). now apply JJ_S6. Qed.
Lemma eneQ t : ene (Q t) = -1.
Proof. destruct (QokG kP kF cP cF NP NF NB TP TF TB tm t0m MP MF ML B0 SB SA ty Hb Hc z s HZ) as [Sq [E0 _]]. pose proof (Rle_abs t). pose proof (Rle_abs (-t)). rewrite Rabs_Ropp in *. pose proof (Rabs_pos t). destruct (cons Q (-(Rabs t+1)) (Rabs t+1) (Sq _ _) t 0) as [_ c2]; try lra.
 rewrite c2,E0. destruct (sain_G kP kF cP cF NP NF NB TP TF TB tm MP MF ML B0 SB SA ty Hb Hc z s HZ 0%Z) as [w1 [w2 w3]]. now apply ene_S6. Qed.
Lemma JJ_pos t : 0<=t -> JJ (Qo t)<=Cb.
Proof. intro Ht. pose proof (mil0 kP kF cP cF NP NF NB TP TF TB tm t0m MP MF ML B0 SB SA ty Hb Hc z s HZ) as m0. pose proof (tziG kP kF cP cF NP NF NB TP TF TB tm MP MF ML B0 SB SA ty Hb Hc z s HZ) as TI.
 destruct (decoupe tz tm t0m TI (mil 0+t)) as [l [L1 L2]]. assert (l0: (0<=l)%Z). { destruct (Z_le_dec 0 l) as [q|q]; auto. exfalso. pose proof (tz_leG kP kF cP cF NP NF NB TP TF TB tm t0m MP MF ML B0 SB SA ty Hb Hc z s HZ (l+1)%Z 0%Z ltac:(lia)) as q'. rewrite (tz0G TP TF TB ty s) in q'. lra. }
 unfold Listes9.Qo. eapply Rle_trans. apply (bosse Q (tz l) (tz (l+1)%Z)). exact (QsG kP kF cP cF NP NF NB TP TF TB tm t0m MP MF ML B0 SB SA ty Hb Hc z s HZ). exact eneQ. lra.
 pose proof (JJ_tz l l0) as j1. pose proof (JJ_tz (l+1)%Z ltac:(lia)) as j2. assert (Rmax (JJ (Q (tz l))) (JJ (Q (tz (l+1)%Z)))<=6*(/dd)^2) by (apply Rmax_lub; auto). pose proof (tzSG TP TF TB ty s l) as T. pose proof (Tup l) as U. pose proof (TI l) as I. assert ((tz (l+1)%Z-tz l)^2<=TM^2) by nra. unfold Cb. lra. Qed.
Theorem borneG : nul (Qo 0) -> forall t, borne_par (2*(1+Cb)) (mv 1 Qo) t.
Proof. intros N t. apply borne_mv. destruct (Rle_dec 0 t) as [q|q]. now apply JJ_pos.
 pose proof (sym_arret Qo 0 (Qo_sol kP kF cP cF NP NF NB TP TF TB tm t0m MP MF ML B0 SB SA ty Hb Hc z s HZ) N t) as Sy. rewrite Rplus_0_l in Sy. rewrite Sy,JJ_trv. apply JJ_pos. lra. Qed.
End Bn.
