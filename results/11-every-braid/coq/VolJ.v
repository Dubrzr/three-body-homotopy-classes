(* Un vol avec son angle : renversement du temps, miroir ; maillons dependant du moment j ; un vol accepte par le calcul donne un tel maillon. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Sym Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 EtatJ CodeJ DepartJ LienJ AppliJ VolsJ Proche AngleJ TourJ.
Import ListNotations. Open Scope R_scope.
Definition volJ (tm j:R) (k:nat) (w w':v4) (T th:R) (n:Z) := lt2 k /\ sainj w j /\ sainj w' j /\ tm<=T /\ 0<T /\ exists f d, 0<d /\ sol 1 f (-d) (T+d) /\ f 0 = SJ w j /\ f T = rot (cos th) (sin th) (pm k (SJ w' j)) /\ (forall t, 0<t<T -> aire (f t)<>0) /\ RInt (fun t => Wt (f t)) 0 T = 3*th+IZR n*PI.
Lemma cs1 a : cos a^2+sin a^2 = 1. Proof. pose proof (sin2_cos2 a) as H. unfold Rsqr in H. transitivity (sin a*sin a+cos a*cos a). ring. exact H. Qed.
Lemma volJ_volj tm j k w w' T th n : volJ tm j k w w' T th n -> volj tm j k w w' T.
Proof. intros [Hk [S [S' [Tm [T0 [f [d [d0 [Sf [F0 [FT [NZ _]]]]]]]]]]]]. repeat (split; [assumption|]). exists f,d,(cos th),(sin th). repeat (split; [assumption|]). split. apply cs1. split; auto. Qed.
Lemma RInt_renv (h:R->R) T : ex_RInt h 0 T -> RInt (fun t => h (-(t-T))) 0 T = RInt h 0 T.
Proof. intro H. assert (E: RInt (fun t => scal (-1) (h (-1*t+T))) 0 T = RInt h (-1*0+T) (-1*T+T)). { apply (RInt_comp_lin (V := R_CompleteNormedModule)). replace (-1*0+T) with T by ring. replace (-1*T+T) with 0 by ring. now apply ex_RInt_swap. }
 replace (-1*0+T) with T in E by ring. replace (-1*T+T) with 0 in E by ring. rewrite <- (opp_RInt_swap (V := R_CompleteNormedModule) h 0 T H) in E. assert (H2: ex_RInt (fun t => h (-1*t+T)) 0 T). { apply (ex_RInt_ext (fun t => scal (-1) (scal (-1) (h (-1*t+T))))). intros t _. unfold scal; simpl; unfold mult; simpl. ring.
   apply (ex_RInt_scal (V := R_NormedModule)). apply (ex_RInt_comp_lin (V := R_NormedModule)). replace (-1*0+T) with T by ring. replace (-1*T+T) with 0 by ring. now apply ex_RInt_swap. }
 rewrite (RInt_scal (V := R_CompleteNormedModule)) in E by exact H2. unfold scal in E; simpl in E; unfold mult in E; simpl in E. unfold opp in E; simpl in E.
 rewrite (RInt_ext (fun t => h (-(t-T))) (fun t => h (-1*t+T))). 2:{ intros t _. f_equal. ring. } set (a := RInt (fun t => h (-1*t+T)) 0 T) in *. set (b := RInt h 0 T) in *. assert (Q: -1*a = -b) by exact E. change (a = b). lra. Qed.
Lemma int_Wt f A B T : sol 1 f A B -> A<0 -> 0<T<B -> ex_RInt (fun t => Wt (f t)) 0 T.
Proof. intros S A0 HT. apply (int_cont _ A B); [intros; now apply (Wt_cont f A B)|lra|lra]. Qed.
Theorem volJ_rev tm j k w w' T th n : volJ tm j k w w' T th n -> volJ tm (-j) (rk k) (RR w') (RR w) T (-th) (-n).
Proof. intros [Hk [Sw [Sw' [Tm [T0 [f [d [d0 [Sf [F0 [FT [NZ IW]]]]]]]]]]]]. pose proof (cs1 th) as cs. set (c := cos th) in *. set (s := sin th) in *. assert (cs': c^2+(-s)^2 = 1) by (rewrite <- cs; ring). assert (Hk': lt2 (rk k)) by now apply lt2_rk.
 split; auto. split. now apply sainj_RR. split. now apply sainj_RR. split; auto. split; auto. exists (fun t => pm (rk k) (rot c (-s) (ren (f (-(t-T)))))),d. split; auto. split.
 { apply sol_pm. apply (sol_rot 1 c (-s) (fun t => ren (f (-(t-T)))) (-d) (T+d) cs'). pose proof (sol_dec 1 (fun t => ren (f (-t))) _ _ T (sol_ren f _ _ Sf)) as Q. replace (- -d+T) with (T+d) in Q by ring. replace (-(T+d)+T) with (-d) in Q by ring. exact Q. }
 split. { replace (-(0-T)) with T by ring. rewrite FT,ren_rot,rot_inv,ren_pm,pm_pm by auto. apply ren_SJ. }
 split. { replace (-(T-T)) with 0 by ring. rewrite cos_neg,sin_neg. fold c s. rewrite F0,pm_rot,ren_SJ. reflexivity. }
 split. { intros t Ht A. destruct (Sf (-(t-T)) ltac:(lra)) as [B _]. assert (B2: bon (ren (f (-(t-T))))) by now apply bon_ren. rewrite aire_pm in A; [|auto|now apply bon_rot]. rewrite aire_rot,aire_ren in A by auto. apply (NZ (-(t-T)) ltac:(lra)). lra. }
 pose proof (int_Wt f _ _ T Sf ltac:(lra) ltac:(lra)) as I. rewrite (RInt_ext _ (fun t => scal (-1) (Wt (f (-(t-T)))))). 2:{ intros t _. rewrite Wt_pm,Wt_rot,Wt_ren by auto. unfold scal; simpl; unfold mult; simpl. ring. }
 rewrite (RInt_scal (V := R_CompleteNormedModule)). 2:{ apply (ex_RInt_ext (fun t => scal (-1) (scal (-1) (Wt (f (-1*t+T)))))). intros t _. unfold scal; simpl; unfold mult; simpl. replace (-(t-T)) with (-1*t+T) by ring. ring. apply (ex_RInt_scal (V := R_NormedModule)). apply (ex_RInt_comp_lin (V := R_NormedModule) (fun t => Wt (f t))). replace (-1*0+T) with T by ring. replace (-1*T+T) with 0 by ring. now apply ex_RInt_swap. }
 rewrite (RInt_renv (fun t => Wt (f t)) T I),IW. unfold scal; simpl; unfold mult; simpl. rewrite opp_IZR. ring. Qed.
Theorem volJ_mir tm j k w w' T th n : volJ tm j k w w' T th n -> volJ tm j k (EE w') (EE w) T th n.
Proof. intros [Hk [Sw [Sw' [Tm [T0 [f [d [d0 [Sf [F0 [FT [NZ IW]]]]]]]]]]]]. pose proof (cs1 th) as cs. set (c := cos th) in *. set (s := sin th) in *. assert (cs': c^2+(-s)^2 = 1) by (rewrite <- cs; ring).
 split; auto. split. now apply sainj_EE. split. now apply sainj_EE. split; auto. split; auto. exists (fun t => pm k (rot c s (mir (f (-(t-T)))))),d. split; auto. split.
 { apply sol_pm. apply (sol_rot 1 c s (fun t => mir (f (-(t-T)))) (-d) (T+d) cs). pose proof (sol_dec 1 (fun t => mir (f (-t))) _ _ T (sol_mir 1 f _ _ Sf)) as Q. replace (- -d+T) with (T+d) in Q by ring. replace (-(T+d)+T) with (-d) in Q by ring. exact Q. }
 split. { replace (-(0-T)) with T by ring. rewrite FT,mir_rot. pose proof (rot_inv c (-s) (mir (pm k (SJ w' j))) cs') as r. rewrite Ropp_involutive in r. rewrite r,mir_pm,pm_pm. apply mir_SJ. }
 split. { replace (-(T-T)) with 0 by ring. rewrite F0,pm_rot,mir_SJ. reflexivity. }
 split. { intros t Ht A. destruct (Sf (-(t-T)) ltac:(lra)) as [B _]. assert (B2: bon (mir (f (-(t-T))))) by now apply bon_mir. rewrite aire_pm in A; [|auto|now apply bon_rot]. rewrite aire_rot,aire_mir in A by auto. apply (NZ (-(t-T)) ltac:(lra)). lra. }
 pose proof (int_Wt f _ _ T Sf ltac:(lra) ltac:(lra)) as I. rewrite (RInt_ext _ (fun t => (fun t => Wt (f t)) (-(t-T)))). 2:{ intros t _. now rewrite Wt_pm,Wt_rot,Wt_mir by auto. } rewrite (RInt_renv (fun t => Wt (f t)) T I). exact IW. Qed.
(* ---- l'angle, lu sur l'etat d'arrivee ---- *)
Definition ang (sg:bool) (y:etat) := atan (y A2 CY/y A2 CX)+(if sg then 0 else PI).
Lemma ang_ok k sg y c s w' j : lt2 k -> c^2+s^2 = 1 -> sainj w' j -> y = rot c s (pm k (SJ w' j)) -> bons_signes k sg y -> c = cos (ang sg y) /\ s = sin (ang sg y) /\ satan y = 3*ang sg y-(if sg then 0 else 3*PI).
Proof. intros Hk cs [w1 [w2 _]] E Sg. pose proof (Rinv_0_lt_compat _ w1) as r1. pose proof (Rinv_0_lt_compat _ w2) as r2.
 assert (X0: forall p, pm k (SJ w' j) p CX<>0 /\ pm k (SJ w' j) p CY = 0). { intro p. destruct Hk as [->|[->| ->]]; destruct p; cbn [pm SJ ng]; split; lra. }
 assert (Xe: forall p, y p CX = c*pm k (SJ w' j) p CX /\ y p CY = s*pm k (SJ w' j) p CX). { intro p. rewrite E. unfold rot. rewrite (proj2 (X0 p)). split; ring. }
 assert (N: forall p, y p CX<>0) by (intro p; pose proof (Sg p) as q; destruct (Bool.eqb sg (sgk k p)); lra). assert (c0: c<>0) by (intro z; apply (N A2); rewrite (proj1 (Xe A2)),z; ring).
 assert (R0: forall p, y p CY/y p CX = s/c). { intro p. destruct (Xe p) as [-> ->]. destruct (X0 p) as [x0 _]. field. auto. }
 set (a := atan (s/c)). assert (ca: 0<cos a) by (pose proof (atan_bound (s/c)); apply cos_gt_0; unfold a; lra). assert (sa: sin a = s/c*cos a). { assert (T: tan a = s/c) by apply tan_atan. rewrite <- T. unfold tan. field. lra. }
 assert (Q: (cos a-c)*(cos a+c) = 0). { pose proof (cs1 a) as q. rewrite sa in q. assert (K: cos a^2*(c^2+s^2) = c^2). { transitivity (c^2*(cos a^2+(s/c*cos a)^2)). field. auto. rewrite q. ring. } rewrite cs in K. transitivity (cos a^2*1-c^2). ring. rewrite K. ring. }
 assert (SA: satan y = 3*a) by (unfold satan; rewrite !R0; fold a; ring). unfold ang. rewrite SA,R0. fold a. pose proof (Sg A2) as q. rewrite (proj1 (Xe A2)) in q.
 assert (D: if sg then 0<c else c<0). { destruct Hk as [->|[->| ->]]; destruct sg; cbn [sgk Bool.eqb pm SJ ng] in q; try nra. }
 destruct sg.
 - assert (cc: cos a = c) by (apply Rmult_integral in Q; destruct Q; lra). rewrite Rplus_0_r. split; [auto|split; [|lra]]. rewrite sa,cc. field. auto.
 - assert (cc: cos a = -c) by (apply Rmult_integral in Q; destruct Q; lra). rewrite neg_cos,neg_sin. split; [lra|split; [|lra]]. rewrite sa,cc. field. auto. Qed.
Lemma ang_b sg y : Rabs (ang sg y)<=2*PI. Proof. unfold ang. pose proof (atan_bound (y A2 CY/y A2 CX)). pose proof PI_RGT_0. destruct sg; apply Rabs_le; lra. Qed.
Theorem passej_forme tm j k w w' T y : lt2 k -> passej tm j k w w' T y -> sainj w j /\ sainj w' j /\ tm<=T /\ 0<T /\ (exists c s, c^2+s^2 = 1 /\ y = rot c s (pm k (SJ w' j))) /\ exists f d, 0<d /\ sol 1 f (-d) (T+d) /\ f 0 = SJ w j /\ f T = y /\ forall t, 0<t<T -> aire (f t)<>0.
Proof. intros Hk [w1 [w2 [g0 [Tm [T0 [[_ [f [d [L [d0 [Sf [F0 [FT [ML [OL [IL ZL]]]]]]]]]]] [By [Dy Ar]]]]]]]].
 assert (A0: aire y = 0) by (pose proof (Ar F5) as q; exact q). assert (E2: exists t1 t2, L = [(t1,3%nat);(t2,k)] /\ t1<t2). { destruct L as [|[t1 a] [|[t2 b] [|]]]; try discriminate. simpl in ML. injection ML as -> ->. exists t1,t2. split; auto. inversion OL as [|? ? _ H]; subst. inversion H as [|? ? q _]; subst. exact q. }
 destruct E2 as [t1 [t2 [-> t12]]]. pose proof (IL (t1,3%nat) ltac:(simpl; auto)) as [a1 b1]. pose proof (IL (t2,k) ltac:(simpl; auto)) as [a2 b2]. simpl in a1,b1,a2,b2.
 assert (e1: t1 = 0). { destruct (ZL 0 ltac:(lra)) as [q|[q|[]]]. rewrite F0. apply (typ_SJ w j w1 w2). exact q. simpl in q. lra. } assert (e2: t2 = T). { destruct (ZL T ltac:(lra)) as [q|[q|[]]]. rewrite FT. exact A0. simpl in q. lra. exact q. } subst t1 t2. rewrite FT in b2.
 destruct (cons f (-d) (T+d) Sf T 0 ltac:(lra) ltac:(lra)) as [c1 c2]. rewrite FT,F0,mom_SJ in c1 by auto. rewrite FT,F0,ene_SJ in c2 by auto.
 assert (Q: w0 (pm k y) = w'). { apply functional_extensionality. pose proof (Ar F1) as q1. pose proof (Ar F2) as q2. pose proof (Ar F3) as q3. pose proof (Ar F4) as q4. cbn [cib] in *. destruct Hk as [->|[->| ->]]; intros [| | |]; unfold w0,pm,ng,rv; rewrite <- ?q1,<- ?q2,<- ?q3,<- ?q4; unfold arr,cote,rv; ring. }
 destruct (normalJ (pm k y) j) as [Gm [c [s [cs E]]]]; auto. now apply bon_pm. pose proof (typ_pm k k y Hk By b2) as t3. now rewrite tau_kk in t3. now rewrite mom_pm. now rewrite ene_pm. rewrite daire_pm by auto. lra.
 rewrite Q in Gm,E. split. split; auto. split. { split; [|split; auto]. rewrite <- Q. unfold w0. apply (bon_pm k y By). rewrite <- Q. unfold w0. apply (bon_pm k y By). }
 split; auto. split; auto. split. exists c,s. split; auto. rewrite <- (pm_pm k y),E at 1. apply pm_rot. exists f,d. split; auto. split; auto. split; auto. split; auto.
 intros t Ht A. destruct (ZL t ltac:(lra) A) as [q|[q|[]]]; simpl in q; lra. Qed.
