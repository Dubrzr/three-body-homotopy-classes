(* L'angle balaye par les trois cotes du triangle : invariances, lien avec la direction des cotes, dependance continue. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Bouts Sym Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Real9 Miroir10 EtatJ Proche.
Import ListNotations. Open Scope R_scope.
(* vitesse angulaire du cote p, somme sur les trois cotes *)
Definition om (y:etat) (p:pa) := (y p CX*y p CV-y p CY*y p CU)*(y p CG*y p CG).
Definition Wt (y:etat) := om y A3+om y A2+om y A1.
Lemma om_rot c s y p : c^2+s^2 = 1 -> om (rot c s y) p = om y p. Proof. intro E. transitivity ((c^2+s^2)*om y p). unfold om,rot. ring. rewrite E. ring. Qed.
Lemma Wt_rot c s y : c^2+s^2 = 1 -> Wt (rot c s y) = Wt y. Proof. intro E. unfold Wt. now rewrite !om_rot. Qed.
Lemma Wt_pm k y : Wt (pm k y) = Wt y. Proof. destruct k as [|[|[|[|k]]]]; auto; unfold Wt,om,pm,ng; ring. Qed.
Lemma Wt_act ks y : Wt (act ks y) = Wt y. Proof. induction ks as [|k r IH]; cbn [act]; auto. now rewrite Wt_pm. Qed.
Lemma Wt_ren y : Wt (ren y) = -Wt y. Proof. unfold Wt,om,ren. ring. Qed.
Lemma Wt_mir y : Wt (mir y) = Wt y. Proof. unfold Wt,om,mir. ring. Qed.
Lemma cont_f f A B t p c : sol 1 f A B -> A<t<B -> continuous (fun t => f t p c) t. Proof. intros S H. apply (ex_derive_continuous (fun t => f t p c)). eexists. apply (S t H). Qed.
Lemma om_cont f A B t p : sol 1 f A B -> A<t<B -> continuous (fun t => om (f t) p) t.
Proof. intros S H. pose proof (fun c => cont_f f A B t p c S H) as C. unfold om. apply (continuous_mult (K := R_AbsRing)).
 apply (continuous_minus (fun t => f t p CX*f t p CV) (fun t => f t p CY*f t p CU)); apply (continuous_mult (K := R_AbsRing)); apply C. apply (continuous_mult (K := R_AbsRing)); apply C. Qed.
Lemma Wt_cont f A B t : sol 1 f A B -> A<t<B -> continuous (fun t => Wt (f t)) t.
Proof. intros S H. unfold Wt. apply (continuous_plus (fun t => om (f t) A3+om (f t) A2) (fun t => om (f t) A1)). apply (continuous_plus (fun t => om (f t) A3) (fun t => om (f t) A2)); now apply (om_cont f A B). now apply (om_cont f A B). Qed.
Lemma int_cont (h:R->R) A B a b : (forall t, A<t<B -> continuous h t) -> A<a<B -> A<b<B -> ex_RInt h a b.
Proof. intros C Ha Hb. apply (ex_RInt_continuous (V := R_CompleteNormedModule)). intros z Hz. apply C. unfold Rmin,Rmax in Hz. destruct (Rle_dec a b); lra. Qed.
Lemma prim_d (h:R->R) A B : (forall t, A<t<B -> continuous h t) -> A<0<B -> forall t, A<t<B -> is_derive (fun t => RInt h 0 t) t (h t).
Proof. intros C H0 t Ht. apply (is_derive_RInt h (fun t => RInt h 0 t) 0 t); [|now apply C]. assert (P: 0<Rmin (t-A) (B-t)) by (apply Rmin_pos; lra). exists (mkposreal _ P). intros y Hy. apply Rabs_lt_between' in Hy. simpl in Hy. pose proof (Rmin_l (t-A) (B-t)). pose proof (Rmin_r (t-A) (B-t)).
 apply (RInt_correct (V := R_CompleteNormedModule)). apply (int_cont h A B); auto. lra. Qed.
Lemma atan_tour X Yy ph : X<>0 -> X*sin ph = Yy*cos ph -> exists n:Z, ph = atan (Yy/X)+IZR n*PI.
Proof. intros H E. set (a := atan (Yy/X)). assert (ca: 0<cos a) by (pose proof (atan_bound (Yy/X)); apply cos_gt_0; unfold a; lra). assert (sa: sin a = Yy/X*cos a). { assert (T: tan a = Yy/X) by apply tan_atan. rewrite <- T. unfold tan. field. lra. }
 assert (Z0: sin (ph-a) = 0). { rewrite sin_minus,sa. apply Rmult_eq_reg_l with X; auto. replace (X*(sin ph*cos a-cos ph*(Yy/X*cos a))) with ((X*sin ph-Yy*cos ph)*cos a) by (field; auto). rewrite E. ring. }
 destruct (sin_eq_0_0 _ Z0) as [n Hn]. exists n. lra. Qed.
Lemma cote_tour f A B T p : sol 1 f A B -> A<0 -> 0<T<B -> f 0 p CY = 0 -> f T p CX<>0 -> exists n:Z, RInt (fun t => om (f t) p) 0 T = atan (f T p CY/f T p CX)+IZR n*PI.
Proof. intros S A0 HT Y0 XT. set (ph := fun t => RInt (fun s => om (f s) p) 0 t). apply atan_tour; auto. fold (ph T).
 assert (D: forall t, A<t<B -> is_derive ph t (om (f t) p)) by (apply prim_d; [intros; now apply (om_cont f A B)|lra]).
 assert (P2: forall (u v:R->R) t du dv l, is_derive u t du -> is_derive v t dv -> l = du*v t+u t*dv -> is_derive (fun t => u t*v t) t l). { intros u v t du dv l Hu Hv ->. evar_last. apply (is_derive_mult u v t du dv Hu Hv). intros; apply Rmult_comm. unfold plus,mult; simpl. ring. }
 assert (MI: forall (u v:R->R) t du dv l, is_derive u t du -> is_derive v t dv -> l = du-dv -> is_derive (fun t => u t-v t) t l). { intros u v t du dv l Hu Hv ->. apply (is_derive_minus u v t du dv Hu Hv). }
 assert (Ds: forall t, A<t<B -> is_derive (fun t => sin (ph t)) t (cos (ph t)*om (f t) p)). { intros t Ht. evar_last. apply (is_derive_comp sin ph). apply is_derive_sin. now apply D. unfold scal; simpl; unfold mult; simpl. ring. }
 assert (Dc: forall t, A<t<B -> is_derive (fun t => cos (ph t)) t (-sin (ph t)*om (f t) p)). { intros t Ht. evar_last. apply (is_derive_comp cos ph). apply is_derive_cos. now apply D. unfold scal; simpl; unfold mult; simpl. ring. }
assert (K: forall t, A<t<B -> is_derive (fun t => f t p CG*(f t p CX*sin (ph t)-f t p CY*cos (ph t))) t 0).
 { intros t Ht. destruct (S t Ht) as [[HG _] DD]. destruct (HG p) as [_ g1]. eapply P2; [apply (DD p CG)|eapply MI; [eapply P2; [apply (DD p CX)|apply (Ds t Ht)|reflexivity]|eapply P2; [apply (DD p CY)|apply (Dc t Ht)|reflexivity]|reflexivity]|].
   cbn [champ]. unfold om. set (X := f t p CX) in *. set (Yy := f t p CY) in *. set (U := f t p CU) in *. set (Vv := f t p CV) in *. set (G := f t p CG) in *. set (s := sin (ph t)). set (c := cos (ph t)).
   transitivity (G*(U*s-Vv*c)*(1-G^2*(X^2+Yy^2))); [rewrite g1; ring|ring]. }
 pose proof (cst0 (fun t => f t p CG*(f t p CX*sin (ph t)-f t p CY*cos (ph t))) A B K T 0 ltac:(lra) ltac:(lra)) as E. cbv beta in E. assert (p0: ph 0 = 0) by (unfold ph; rewrite RInt_point; reflexivity).
 rewrite p0,sin_0,cos_0,Y0 in E. replace (f 0 p CG*(f 0 p CX*0-0*1)) with 0 in E by ring. destruct (proj1 (proj1 (S T ltac:(lra))) p) as [g0 _]. apply Rmult_integral in E. destruct E as [E|E]; lra. Qed.
(* dependance continue de l'etat final et de l'angle balaye *)
Lemma Wt_lip y y' M N : 1<=M -> 0<=N -> (forall p c, Rabs (y p c)<=M) -> (forall p c, Rabs (y' p c)<=M) -> (forall p c, Rabs (y p c-y' p c)<=N) -> Rabs (Wt y-Wt y')<=48*M^3*N.
Proof. intros M1 N0 H H' D. assert (M0: 0<=M) by lra. assert (MM: 0<=M*N) by now apply Rmult_le_pos.
 assert (K: forall p, Rabs (om y p-om y' p)<=16*M^3*N).
 { intro p. unfold om. set (a := y p CX*y p CV-y p CY*y p CU). set (a' := y' p CX*y' p CV-y' p CY*y' p CU). set (b := y p CG*y p CG). set (b' := y' p CG*y' p CG).
   assert (a1: Rabs a<=2*M^2). { unfold a. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp,!Rabs_mult. assert (Rabs (y p CX)*Rabs (y p CV)<=M*M) by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs (y p CY)*Rabs (y p CU)<=M*M) by (apply Rmult_le_compat; auto using Rabs_pos). simpl. lra. }
   assert (b1: Rabs b'<=2*M^2). { unfold b'. rewrite Rabs_mult. assert (Rabs (y' p CG)*Rabs (y' p CG)<=M*M) by (apply Rmult_le_compat; auto using Rabs_pos). assert (0<=M*M) by nra. simpl. lra. }
   assert (a2: Rabs (a-a')<=4*M*N). { unfold a,a'. pose proof (prod2 (y p CX) (y p CV) (y' p CX) (y' p CV) M N ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto) M0 N0). pose proof (prod2 (y p CY) (y p CU) (y' p CY) (y' p CU) M N ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto) M0 N0).
     replace (y p CX*y p CV-y p CY*y p CU-(y' p CX*y' p CV-y' p CY*y' p CU)) with ((y p CX*y p CV-y' p CX*y' p CV)+-(y p CY*y p CU-y' p CY*y' p CU)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. }
   assert (b2: Rabs (b-b')<=4*M*N). { unfold b,b'. pose proof (prod2 (y p CG) (y p CG) (y' p CG) (y' p CG) M N ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto) M0 N0). lra. }
   pose proof (prod2 a b a' b' (2*M^2) (4*M*N) a1 b1 a2 b2 ltac:(simpl; nra) ltac:(lra)) as q. replace (16*M^3*N) with (2*(2*M^2)*(4*M*N)) by ring. exact q. }
 unfold Wt. replace (om y A3+om y A2+om y A1-(om y' A3+om y' A2+om y' A1)) with ((om y A3-om y' A3)+(om y A2-om y' A2)+(om y A1-om y' A1)) by ring. pose proof (K A3). pose proof (K A2). pose proof (K A1).
 eapply Rle_trans; [apply Rabs_triang|]. pose proof (Rabs_triang (om y A3-om y' A3) (om y A2-om y' A2)). lra. Qed.
(* un seul ecart pour les quinze composantes *)
Lemma unif15 (R:pa->co->R->Prop) : (forall p c, exists d, 0<d /\ R p c d) -> (forall p c d e, 0<e -> e<=d -> R p c d -> R p c e) -> exists d, 0<d /\ forall p c, R p c d.
Proof. intros H Mo. assert (K: forall p, exists d, 0<d /\ forall c, R p c d).
 { intro p. destruct (H p CX) as [d1 [a1 b1]]. destruct (H p CY) as [d2 [a2 b2]]. destruct (H p CU) as [d3 [a3 b3]]. destruct (H p CV) as [d4 [a4 b4]]. destruct (H p CG) as [d5 [a5 b5]].
   set (d := Rmin d1 (Rmin d2 (Rmin d3 (Rmin d4 d5)))). assert (D: 0<d /\ d<=d1 /\ d<=d2 /\ d<=d3 /\ d<=d4 /\ d<=d5). { unfold d. split. repeat apply Rmin_pos; auto. pose proof (Rmin_l d1 (Rmin d2 (Rmin d3 (Rmin d4 d5)))). pose proof (Rmin_r d1 (Rmin d2 (Rmin d3 (Rmin d4 d5)))). pose proof (Rmin_l d2 (Rmin d3 (Rmin d4 d5))). pose proof (Rmin_r d2 (Rmin d3 (Rmin d4 d5))). pose proof (Rmin_l d3 (Rmin d4 d5)). pose proof (Rmin_r d3 (Rmin d4 d5)). pose proof (Rmin_l d4 d5). pose proof (Rmin_r d4 d5). lra. }
   destruct D as [d0 [e1 [e2 [e3 [e4 e5]]]]]. exists d. split; auto. intros [| | | |]; [apply (Mo p CX d1)|apply (Mo p CY d2)|apply (Mo p CU d3)|apply (Mo p CV d4)|apply (Mo p CG d5)]; auto. }
 destruct (K A3) as [d1 [a1 b1]]. destruct (K A2) as [d2 [a2 b2]]. destruct (K A1) as [d3 [a3 b3]]. set (d := Rmin d1 (Rmin d2 d3)). assert (D: 0<d /\ d<=d1 /\ d<=d2 /\ d<=d3). { unfold d. split. repeat apply Rmin_pos; auto. pose proof (Rmin_l d1 (Rmin d2 d3)). pose proof (Rmin_r d1 (Rmin d2 d3)). pose proof (Rmin_l d2 d3). pose proof (Rmin_r d2 d3). lra. }
 destruct D as [d0 [e1 [e2 e3]]]. exists d. split; auto. intros [| |] c; [apply (Mo A3 c d1)|apply (Mo A2 c d2)|apply (Mo A1 c d3)]; auto. Qed.
Lemma tri (a b c:R) : Rabs (a-c)<=Rabs (a-b)+Rabs (b-c). Proof. replace (a-c) with ((a-b)+(b-c)) by ring. apply Rabs_triang. Qed.
Theorem proche2 f A B T : sol 1 f A B -> A<0 -> 0<T<B -> forall eps, 0<eps -> exists de, 0<de /\ forall g A' B' T', sol 1 g A' B' -> A'<0 -> 0<T'<B' -> (forall p c, Rabs (g 0 p c-f 0 p c)<de) -> Rabs (T'-T)<de ->
 (forall p c, Rabs (g T' p c-f T p c)<eps) /\ Rabs (RInt (fun t => Wt (g t)) 0 T'-RInt (fun t => Wt (f t)) 0 T)<eps.
Proof. intros Hf A0 HT eps He. set (T2 := (T+B)/2). assert (t2: T<T2<B) by (unfold T2; lra). destruct (cont_sol f A B 0 T2 Hf A0 ltac:(lra) ltac:(lra)) as [m [m0 Bf]]. set (M := m+1). assert (M1: 1<=M) by (unfold M; lra). assert (M3: 1<=M^3) by (rewrite <- (pow1 3); apply pow_incr; lra).
 set (C := 48*M^3*(T2+1)). assert (C0: 0<C) by (unfold C; apply Rmult_lt_0_compat; lra). set (N := Rmin 1 (Rmin (eps/2) (eps/(4*C)))). assert (HN: 0<N /\ N<=1 /\ N<=eps/2 /\ N<=eps/(4*C)). { unfold N. assert (0<eps/(4*C)) by (apply Rdiv_lt_0_compat; lra). split. repeat apply Rmin_pos; lra. pose proof (Rmin_l 1 (Rmin (eps/2) (eps/(4*C)))). pose proof (Rmin_r 1 (Rmin (eps/2) (eps/(4*C)))). pose proof (Rmin_l (eps/2) (eps/(4*C))). pose proof (Rmin_r (eps/2) (eps/(4*C))). lra. }
 destruct HN as [n0 [n1 [n2 n3]]]. destruct (proche f A B T2 Hf A0 ltac:(lra) ltac:(lra) N n0) as [d1 [d10 P1]].
 destruct (unif15 (fun p c d => forall t, Rabs (t-T)<d -> Rabs (f t p c-f T p c)<eps/2)) as [d2 [d20 P2]]. { intros p c. apply (cont_eps (fun t => f t p c) T (cont_f f A B T p c Hf ltac:(lra))). lra. } { intros p c d e _ L H t Ht. apply H. lra. }
 set (F := fun t => RInt (fun t => Wt (f t)) 0 t). assert (CF: continuous F T). { apply (ex_derive_continuous F). exists (Wt (f T)). apply (prim_d (fun t => Wt (f t)) A B); [|lra|lra]. intros t Ht. now apply (Wt_cont f A B). } destruct (cont_eps F T CF (eps/2) ltac:(lra)) as [d3 [d30 P3]].
 set (d := Rmin d1 (Rmin d2 (Rmin d3 (T2-T)))). assert (D: 0<d /\ d<=d1 /\ d<=d2 /\ d<=d3 /\ d<=T2-T). { unfold d. split. repeat apply Rmin_pos; lra. pose proof (Rmin_l d1 (Rmin d2 (Rmin d3 (T2-T)))). pose proof (Rmin_r d1 (Rmin d2 (Rmin d3 (T2-T)))). pose proof (Rmin_l d2 (Rmin d3 (T2-T))). pose proof (Rmin_r d2 (Rmin d3 (T2-T))). pose proof (Rmin_l d3 (T2-T)). pose proof (Rmin_r d3 (T2-T)). lra. }
 destruct D as [d0 [e1 [e2 [e3 e4]]]]. exists d. split; auto. intros g A' B' T' Hg A1 HT' D0 DT. assert (T'2: T'<=T2) by (apply Rabs_def2 in DT; lra).
 assert (CL: forall t p c, 0<=t<=T' -> Rabs (g t p c-f t p c)<N). { apply (P1 g A' B' T' Hg A1); try lra. intros p c. pose proof (D0 p c). lra. }
 split.
 - intros p c. pose proof (CL T' p c ltac:(lra)). pose proof (P2 p c T' ltac:(lra)). replace (g T' p c-f T p c) with ((g T' p c-f T' p c)+(f T' p c-f T p c)) by ring. eapply Rle_lt_trans; [apply Rabs_triang|]. lra.
 - pose proof (P3 T' ltac:(lra)) as q. assert (I1: ex_RInt (fun t => Wt (g t)) 0 T') by (apply (int_cont _ A' B'); [intros; now apply (Wt_cont g A' B')|lra|lra]). assert (I2: ex_RInt (fun t => Wt (f t)) 0 T') by (apply (int_cont _ A B); [intros; now apply (Wt_cont f A B)|lra|lra]).
   assert (K: Rabs (RInt (fun t => Wt (g t)) 0 T'-F T')<=(T'-0)*(48*M^3*N)). { unfold F. replace (RInt (fun t => Wt (g t)) 0 T'-RInt (fun t => Wt (f t)) 0 T') with (RInt (fun t => minus (Wt (g t)) (Wt (f t))) 0 T') by (rewrite (RInt_minus (V := R_CompleteNormedModule)) by auto; reflexivity).
     apply abs_RInt_le_const. lra. apply (ex_RInt_minus (V := R_NormedModule)); auto. intros t Ht. change (Rabs (Wt (g t)-Wt (f t))<=48*M^3*N). apply Wt_lip; auto; try lra.
     - intros p c. pose proof (CL t p c Ht) as z1. pose proof (Bf t p c ltac:(lra)) as z2. unfold M. replace (g t p c) with ((g t p c-f t p c)+f t p c) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra.
     - intros p c. pose proof (Bf t p c ltac:(lra)). unfold M. lra. - intros p c. left. now apply CL. }
   assert (K2: (T'-0)*(48*M^3*N)<=eps/4). { apply Rle_trans with (C*N). unfold C. replace (48*M^3*(T2+1)*N) with ((T2+1)*(48*M^3*N)) by ring. apply Rmult_le_compat_r. apply Rmult_le_pos; lra. lra. apply Rle_trans with (C*(eps/(4*C))). apply Rmult_le_compat_l; lra. apply Req_le. field. lra. }
   eapply Rle_lt_trans; [apply (tri _ (F T') _)|]. apply Rle_lt_trans with (eps/4+Rabs (F T'-F T)); [|lra]. apply Rplus_le_compat; [|apply Rle_refl]. eapply Rle_trans; [exact K|exact K2]. Qed.
