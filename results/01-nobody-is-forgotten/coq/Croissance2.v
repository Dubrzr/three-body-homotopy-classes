(* La taille du systeme croit au plus lineairement : demi-perimetre s(t) <= B + C (t-a). *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot.
Require Import Mecanique Forme2 Etats2 Limite2 Continu2 Mouvement2.
Open Scope R_scope.
(* ---- analyse elementaire a une variable ---- *)
Lemma cont_d f x l : is_derive (f:R->R) x l -> continuous f x.
Proof. intro H. apply (ex_derive_continuous (V:=R_NormedModule)). now exists l. Qed.
Lemma mvt (f g:R->R) a b : a<b -> (forall x, a<=x<=b -> is_derive f x (g x)) -> exists c, a<=c<=b /\ f b-f a = g c*(b-a).
Proof. intros L H. destruct (MVT_gen f a b g) as [c [Hc E]]; rewrite ?Rmin_left,?Rmax_right in * by lra.
 - intros x Hx. apply H; lra. - intros x Hx. apply continuity_pt_filterlim. apply (cont_d f x (g x)), H; lra. - exists c; split; auto. Qed.
Lemma ivt (f:R->R) a b y : a<=b -> (forall x, a<=x<=b -> continuous f x) -> f a<=y<=f b \/ f b<=y<=f a -> exists x, a<=x<=b /\ f x = y.
Proof. intros L C H. destruct (Req_dec a b) as [->|NE]. { exists b; split; lra. }
 set (g := fun x => f (Rmax a (Rmin b x))).
 assert (Cg: forall x, continuous g x). { intro x. unfold g. apply (continuous_comp (fun x => Rmax a (Rmin b x)) f). 
   - apply continuity_pt_filterlim. 
     apply (continuity_pt_ext (fun x => (a+((b+x-Rabs(b-x))/2)+Rabs(a-((b+x-Rabs(b-x))/2)))/2)).
     { intro z. unfold Rmax,Rmin. destruct (Rle_dec b z); [rewrite (Rabs_left1 (b-z)) by lra|rewrite (Rabs_pos_eq (b-z)) by lra];
       match goal with |- context[Rle_dec a ?w] => destruct (Rle_dec a w) end; [rewrite Rabs_left1 by lra|rewrite Rabs_pos_eq by lra|rewrite Rabs_left1 by lra|rewrite Rabs_pos_eq by lra]; field. }
     reg.
   - apply C. unfold Rmax,Rmin. destruct (Rle_dec b x); destruct (Rle_dec a _); lra. }
 destruct (IVT_gen g a b y) as [x [Hx E]].
 - intros x. apply continuity_pt_filterlim, Cg.
 - unfold g. rewrite (Rmin_right b a),(Rmin_left b b),(Rmax_left a a),(Rmax_right a b) by lra. unfold Rmin,Rmax. destruct (Rle_dec (f a) (f b)); lra.
 - rewrite Rmin_left,Rmax_right in Hx by lra. exists (Rmax a (Rmin b x)). split. unfold Rmax,Rmin. destruct (Rle_dec b x); destruct (Rle_dec a _); lra. exact E. Qed.
(* dernier instant ou f<=K avant t *)
Lemma dernier (f:R->R) K a t : a<t -> (forall x, a<=x<=t -> continuous f x) -> f a<=K -> K<f t -> exists al, a<=al<t /\ f al=K /\ forall x, al<=x<=t -> K<=f x.
Proof. intros L C Ha Ht. set (E := fun x => a<=x<=t /\ f x<=K).
 destruct (completeness E) as [m [U M]]. { exists t. intros x [? _]; lra. } { exists a. split; auto; lra. }
 assert (am: a<=m) by (apply U; split; auto; lra). assert (mt: m<=t) by (apply M; intros x [? _]; lra).
 assert (Ab: forall x, m<x<=t -> K<f x). { intros x Hx. destruct (Rle_or_lt (f x) K); auto. exfalso. assert (x<=m) by (apply U; split; auto; lra). lra. }
 assert (Cm := C m (conj am mt)).
 assert (H1: f m<=K). { destruct (Rle_or_lt (f m) K) as [|P]; auto. exfalso.
   assert (Lc: locally m (fun x => K<f x)). { apply (Cm (fun y => K<y)). exists (mkposreal (f m-K) (proj2 (Rlt_0_minus _ _) P)). intros y Hy. unfold ball in Hy; simpl in Hy; unfold AbsRing_ball,abs,minus,plus,opp in Hy; simpl in Hy. apply Rabs_def2 in Hy. lra. }
   destruct Lc as [d Hd]. pose proof (cond_pos d). assert (m-d/2 < m) by lra.
   assert (is_upper_bound E (m-d/2)). { intros x [Hx Fx]. destruct (Rle_or_lt x (m-d/2)); auto. exfalso. assert (x<=m) by (apply U; split; auto). assert (K<f x). apply Hd. unfold ball; simpl; unfold AbsRing_ball,abs,minus,plus,opp; simpl. apply Rabs_def1; lra. lra. }
   pose proof (M _ H1). lra. }
 assert (ml: m<t) by (destruct (Req_dec m t) as [->|]; lra).
 assert (H2: K<=f m). { destruct (Rle_or_lt K (f m)) as [|P]; auto. exfalso.
   assert (Lc: locally m (fun x => f x<K)). { apply (Cm (fun y => y<K)). exists (mkposreal (K-f m) (proj2 (Rlt_0_minus _ _) P)). intros y Hy. unfold ball in Hy; simpl in Hy; unfold AbsRing_ball,abs,minus,plus,opp in Hy; simpl in Hy. apply Rabs_def2 in Hy. lra. }
   destruct Lc as [d Hd]. pose proof (cond_pos d). set (x := m+Rmin (d/2) (t-m)). assert (0<Rmin (d/2) (t-m)<=d/2 /\ Rmin (d/2) (t-m)<=t-m) by (unfold Rmin; destruct (Rle_dec _ _); lra).
   assert (f x<K). apply Hd. unfold ball; simpl; unfold AbsRing_ball,abs,minus,plus,opp; simpl. unfold x. apply Rabs_def1; lra.
   assert (K<f x) by (apply Ab; unfold x; lra). lra. }
 exists m. split; [lra|]. split; [lra|]. intros x Hx. destruct (Req_dec x m) as [->|]; auto. apply Rlt_le, Ab; lra. Qed.
Lemma premier (f:R->R) K t b : t<b -> (forall x, t<=x<=b -> continuous f x) -> f b<=K -> K<f t -> exists be, t<be<=b /\ f be=K /\ forall x, t<=x<=be -> K<=f x.
Proof. intros L C Hb Ht. destruct (dernier (fun x => f (-x)) K (-b) (-t)) as [m [H1 [H2 H3]]]; try lra.
 - intros x Hx. apply (continuous_comp Ropp f). apply (cont_d _ x (-1)). auto_derive; auto; ring. apply C; lra.
 - now rewrite Ropp_involutive. - now rewrite Ropp_involutive.
 - exists (-m). split; [lra|]. split; auto. intros x Hx. rewrite <- (Ropp_involutive x). apply H3; lra. Qed.
Section UneVar.
Variables (f g h:R->R) (A R0:R). Hypotheses (PA:0<A) (PR:0<R0).
Lemma excursion a t b K2 : a<t<b -> (forall x, a<=x<=b -> is_derive f x (g x) /\ is_derive g x (h x) /\ -A/f x^2<=h x<=0 /\ R0<=f x) -> f a<=K2 -> f b<=K2 -> f t<=K2+sqrt (2*A/R0)*(t-a).
Proof. intros L H Ha Hb. set (V := sqrt (2*A/R0)). assert (PV: 0<=V) by apply sqrt_pos. assert (EV: V*V=2*A/R0) by (apply sqrt_sqrt; apply Rlt_le,Rdiv_lt_0_compat; lra).
 destruct (Rle_or_lt (f t) (K2+V*(t-a))) as [|N]; auto. exfalso.
 destruct (mvt f g a t) as [xi [X1 X2]]; [lra|intros; apply H; lra|]. destruct (mvt f g t b) as [et [Y1 Y2]]; [lra|intros; apply H; lra|].
 assert (G1: V<g xi) by (apply Rmult_lt_reg_r with (t-a); lra). assert (G2: g et<0). { apply Rmult_lt_reg_r with (b-t). lra. rewrite <- Y2. assert (0<=V*(t-a)) by (apply Rmult_le_pos; lra). lra. }
 destruct (ivt g xi et 0) as [z [Z1 Z2]]; [lra| |right; lra|]. { intros x Hx. apply (cont_d g x (h x)). apply H; lra. }
 assert (xz: xi<z) by (destruct (Req_dec xi z) as [->|]; lra).
 assert (Dec: forall x y, xi<=x<=y -> y<=z -> g y<=g x). { intros x y Hx Hy. destruct (Req_dec x y) as [->|]; [lra|]. destruct (mvt g h x y) as [c [C1 C2]]; [lra|intros; apply H; lra|]. destruct (H c) as [_ [_ [[_ K] _]]]; [lra|]. assert (h c*(y-x)<=0) by nra. lra. }
 destruct (mvt (fun x => g x^2/2-A/f x) (fun x => g x*(h x+A/f x^2)) xi z xz) as [c [C1 C2]].
 { intros x Hx. destruct (H x) as [D1 [D2 [_ D4]]]; [lra|]. auto_derive. { repeat split; try (eexists; eassumption); lra. } rewrite (UD _ _ _ D1),(UD _ _ _ D2). field. lra. }
 destruct (H c) as [_ [_ [[K _] D4]]]; [lra|]. assert (g z<=g c) by (apply Dec; lra). assert (0<=g c*(h c+A/f c^2)). { apply Rmult_le_pos. lra. unfold Rdiv in *. lra. }
 assert (0<=g c*(h c+A/f c^2)*(z-xi)) by (apply Rmult_le_pos; lra). rewrite Z2 in C2.
 destruct (H z) as [_ [_ [_ Fz]]]; [lra|]. destruct (H xi) as [_ [_ [_ Fx]]]; [lra|]. assert (0<A/f z) by (apply Rdiv_lt_0_compat; lra).
 assert (A/f xi<=A/R0) by (unfold Rdiv; apply Rmult_le_compat_l; [lra|apply Rinv_le_contravar; lra]).
 assert (HV: V*V<g xi*g xi) by (apply Rmult_le_0_lt_compat; lra). rewrite EV in HV. replace (2*A/R0) with (2*(A/R0)) in HV by (unfold Rdiv; ring). rewrite <- C2 in H2. replace (g xi^2) with (g xi*g xi) in H2 by ring. replace (0^2) with 0 in H2 by ring. unfold Rdiv in *; lra. Qed.
Lemma fuite a t : a<=t -> (forall x, a<=x -> is_derive f x (g x) /\ is_derive g x (h x) /\ h x<=0) -> f t<=f a+Rabs (g a)*(t-a).
Proof. intros L H. destruct (Req_dec a t) as [->|]; [lra|]. destruct (mvt f g a t) as [c [C1 C2]]; [lra|intros; apply H; lra|].
 assert (g c<=g a). { destruct (Req_dec a c) as [->|]; [lra|]. destruct (mvt g h a c) as [d [D1 D2]]; [lra|intros; apply H; lra|]. destruct (H d) as [_ [_ K]]; [lra|]. nra. }
 pose proof (Rle_abs (g a)). nra. Qed.
End UneVar.

(* ---- une paire serree (1,2) et le troisieme corps au loin ---- *)
Section Paire.
Variables m1 m2 m3 t0 ka:R. Variable q:mouvement. Hypotheses (M1:0<m1)(M2:0<m2)(M3:0<m3) (KA:0<ka).
Hypothesis N : forall t, t0<t -> newton m1 m2 m3 q t.
Hypotheses (Px : forall t, t0<t -> impx m1 m2 m3 q t = 0) (Py : forall t, t0<t -> impy m1 m2 m3 q t = 0) (Lz : forall t, t0<t -> moment m1 m2 m3 q t = 0).
Hypothesis En : forall t, t0<t -> energie m1 m2 m3 q t = -ka.
Definition d0 := (m1*m2+m1*m3+m2*m3)/ka.
Let mu1 := m1/(m1+m2). Let mu2 := m2/(m1+m2). Let M := m1+m2+m3.
Definition Xx t := x3 q t-(m1*x1 q t+m2*x2 q t)/(m1+m2). Definition Xy t := y3 q t-(m1*y1 q t+m2*y2 q t)/(m1+m2).
Definition Yx t := vx3 q t-(m1*vx1 q t+m2*vx2 q t)/(m1+m2). Definition Yy t := vy3 q t-(m1*vy1 q t+m2*vy2 q t)/(m1+m2).
Definition RR t := dist (Xx t) (Xy t) 0 0.
Definition RV t := (Xx t*Yx t+Xy t*Yy t)/RR t.
Definition Zx t := -M*(mu1*(x3 q t-x1 q t)/D13 q t^3+mu2*(x3 q t-x2 q t)/D23 q t^3).
Definition Zy t := -M*(mu1*(y3 q t-y1 q t)/D13 q t^3+mu2*(y3 q t-y2 q t)/D23 q t^3).
Definition RA t := (Xx t*Zx t+Xy t*Zy t)/RR t+(Xx t*Yy t-Xy t*Yx t)^2/RR t^3.
Lemma dXx t : t0<t -> is_derive Xx t (Yx t). Proof. intro Ht. pose proof (N t Ht) as H. unfold Xx,Yx. auto_derive. { repeat split; exun H. } der H. field. lra. Qed.
Lemma dXy t : t0<t -> is_derive Xy t (Yy t). Proof. intro Ht. pose proof (N t Ht) as H. unfold Xy,Yy. auto_derive. { repeat split; exun H. } der H. field. lra. Qed.
Lemma dYx t : t0<t -> is_derive Yx t (Zx t). Proof. intro Ht. pose proof (N t Ht) as H. pose proof (nc12 _ _ _ _ _ H). pose proof (nc13 _ _ _ _ _ H). pose proof (nc23 _ _ _ _ _ H). unfold Yx,Zx. auto_derive. { repeat split; exun H. } der H. rewrite !acc_i. unfold M,mu1,mu2. field. repeat split; lra. Qed.
Lemma dYy t : t0<t -> is_derive Yy t (Zy t). Proof. intro Ht. pose proof (N t Ht) as H. pose proof (nc12 _ _ _ _ _ H). pose proof (nc13 _ _ _ _ _ H). pose proof (nc23 _ _ _ _ _ H). unfold Yy,Zy. auto_derive. { repeat split; exun H. } der H. rewrite !acc_i. unfold M,mu1,mu2. field. repeat split; lra. Qed.
Lemma R2 t : 0<RR t -> RR t^2 = Xx t^2+Xy t^2. Proof. intro H. unfold RR,dist in *. rewrite pow2_sqrt. ring. apply Rlt_le, arg, H. Qed.
Lemma dRR t : t0<t -> 0<RR t -> is_derive RR t (RV t).
Proof. intros Ht H. unfold RV. pose proof (d_dist Xx Xy (fun _ => 0) (fun _ => 0) Yx Yy (fun _ => 0) (fun _ => 0) t H (dXx t Ht) (dXy t Ht)) as D.
 replace ((Xx t*Yx t+Xy t*Yy t)/RR t) with (((Xx t-0)*(Yx t-0)+(Xy t-0)*(Yy t-0))/dist (Xx t) (Xy t) 0 0) by (unfold RR; f_equal; ring).
 apply D; apply (is_derive_const (V:=R_NormedModule)). Qed.
Lemma dRV t : t0<t -> 0<RR t -> is_derive RV t (RA t).
Proof. intros Ht H. pose proof (dRR t Ht H) as D0. pose proof (dXx t Ht) as D1. pose proof (dXy t Ht) as D2. pose proof (dYx t Ht) as D3. pose proof (dYy t Ht) as D4. pose proof (R2 t H) as E2.
 unfold RV at 1. auto_derive. { repeat split; try (eexists; eassumption); lra. }
 rewrite (UD _ _ _ D0),(UD _ _ _ D1),(UD _ _ _ D2),(UD _ _ _ D3),(UD _ _ _ D4). unfold RA,RV.
 apply Rmult_eq_reg_r with (RR t^3); [|apply pow_nonzero; lra].
 transitivity ((Yx t^2+Yy t^2+Xx t*Zx t+Xy t*Zy t)*RR t^2-(Xx t*Yx t+Xy t*Yy t)^2). field; lra.
 transitivity ((Xx t*Zx t+Xy t*Zy t)*RR t^2+(Xx t*Yy t-Xy t*Yx t)^2); [rewrite E2; ring|field; lra]. Qed.
(* inegalites triangulaires *)
Lemma cs a b c d : a*c+b*d <= sqrt (a^2+b^2)*sqrt (c^2+d^2).
Proof. pose proof (pow2_ge_0 a). pose proof (pow2_ge_0 b). pose proof (pow2_ge_0 c). pose proof (pow2_ge_0 d). rewrite <- sqrt_mult by lra. apply Rle_trans with (Rabs (a*c+b*d)). apply Rle_abs. rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr. pose proof (pow2_ge_0 (a*d-b*c)). nra. Qed.
Lemma tri a b c d : sqrt ((a+c)^2+(b+d)^2) <= sqrt (a^2+b^2)+sqrt (c^2+d^2).
Proof. pose proof (sqrt_pos (a^2+b^2)). pose proof (sqrt_pos (c^2+d^2)). rewrite <- (sqrt_square (sqrt (a^2+b^2)+sqrt (c^2+d^2))) by lra. apply sqrt_le_1_alt. pose proof (cs a b c d).
 assert (sqrt (a^2+b^2)*sqrt (a^2+b^2)=a^2+b^2) by (apply sqrt_sqrt; pose proof (pow2_ge_0 a); pose proof (pow2_ge_0 b); lra). assert (sqrt (c^2+d^2)*sqrt (c^2+d^2)=c^2+d^2) by (apply sqrt_sqrt; pose proof (pow2_ge_0 c); pose proof (pow2_ge_0 d); lra). nra. Qed.
Lemma ech l a b : 0<=l<=1 -> sqrt ((l*a)^2+(l*b)^2) <= sqrt (a^2+b^2).
Proof. intro H. apply sqrt_le_1_alt. pose proof (pow2_ge_0 a). pose proof (pow2_ge_0 b). assert (l^2<=1) by nra. nra. Qed.
Lemma mub : 0<mu1<1 /\ 0<mu2<1 /\ mu1+mu2=1.
Proof. unfold mu1,mu2. assert (0</(m1+m2)) by (apply Rinv_0_lt_compat; lra). assert (m1*/(m1+m2)+m2*/(m1+m2)=1) by (field; lra). unfold Rdiv. assert (0<m1*/(m1+m2)) by (apply Rmult_lt_0_compat; auto). assert (0<m2*/(m1+m2)) by (apply Rmult_lt_0_compat; auto). lra. Qed.
Lemma proche t : (D13 q t<=RR t+D12 q t /\ RR t<=D13 q t+D12 q t) /\ (D23 q t<=RR t+D12 q t /\ RR t<=D23 q t+D12 q t).
Proof. pose proof mub as [B1 [B2 B3]].
 set (dx := x1 q t-x2 q t). set (dy := y1 q t-y2 q t).
 assert (e1: x1 q t-x3 q t = -Xx t+mu2*dx) by (unfold Xx,mu2,dx; field; lra). assert (e2: y1 q t-y3 q t = -Xy t+mu2*dy) by (unfold Xy,mu2,dy; field; lra).
 assert (e3: x2 q t-x3 q t = -Xx t+(-mu1)*dx) by (unfold Xx,mu1,dx; field; lra). assert (e4: y2 q t-y3 q t = -Xy t+(-mu1)*dy) by (unfold Xy,mu1,dy; field; lra).
 assert (r0: RR t = sqrt ((-Xx t)^2+(-Xy t)^2)) by (unfold RR,dist; f_equal; ring).
 assert (r12: D12 q t = sqrt (dx^2+dy^2)) by reflexivity.
 assert (r13: D13 q t = sqrt ((-Xx t+mu2*dx)^2+(-Xy t+mu2*dy)^2)) by (unfold D13,dist; rewrite e1,e2; reflexivity).
 assert (r23: D23 q t = sqrt ((-Xx t+(-mu1)*dx)^2+(-Xy t+(-mu1)*dy)^2)) by (unfold D23,dist; rewrite e3,e4; reflexivity).
 pose proof (ech mu2 dx dy ltac:(lra)) as E1. pose proof (ech mu1 dx dy ltac:(lra)) as E2.
 rewrite r0,r12,r13,r23. repeat split.
 - eapply Rle_trans; [apply tri|]. lra.
 - replace ((-Xx t)^2+(-Xy t)^2) with (((-Xx t+mu2*dx)+(-(mu2*dx)))^2+((-Xy t+mu2*dy)+(-(mu2*dy)))^2) by ring. eapply Rle_trans; [apply tri|]. replace ((-(mu2*dx))^2+(-(mu2*dy))^2) with ((mu2*dx)^2+(mu2*dy)^2) by ring. lra.
 - eapply Rle_trans; [apply tri|]. replace ((-mu1*dx)^2+(-mu1*dy)^2) with ((mu1*dx)^2+(mu1*dy)^2) by ring. lra.
 - replace ((-Xx t)^2+(-Xy t)^2) with (((-Xx t+(-mu1)*dx)+mu1*dx)^2+((-Xy t+(-mu1)*dy)+mu1*dy)^2) by ring. eapply Rle_trans; [apply tri|]. lra. Qed.
Definition nmu := m1*m2/(m1+m2). Definition nnu := m3*(m1+m2)/M.
Definition CC := (nmu/nnu)^2*((2/nmu)*((m1*m2+m3*(m1+m2))*d0)).
Definition KK := 3*d0+27*CC/(4*M)+1.
Lemma pos0 : 0<d0 /\ 0<nmu /\ 0<nnu /\ 0<M /\ 0<CC.
Proof. assert (A: 0<d0) by (unfold d0; apply Rdiv_lt_0_compat; auto; repeat apply Rplus_lt_0_compat; apply Rmult_lt_0_compat; auto).
 assert (B: 0<nmu) by (unfold nmu; apply Rdiv_lt_0_compat; [apply Rmult_lt_0_compat; auto|lra]). assert (C: 0<M) by (unfold M; lra).
 assert (D: 0<nnu) by (unfold nnu; apply Rdiv_lt_0_compat; auto; apply Rmult_lt_0_compat; lra). repeat split; auto.
 unfold CC. apply Rmult_lt_0_compat. apply pow_lt, Rdiv_lt_0_compat; auto. apply Rmult_lt_0_compat. apply Rdiv_lt_0_compat; lra. apply Rmult_lt_0_compat; auto. assert (0<m1*m2) by (apply Rmult_lt_0_compat; auto). assert (0<m3*(m1+m2)) by (apply Rmult_lt_0_compat; lra). lra. Qed.
Lemma croix t : t0<t -> D12 q t<=d0 -> 2*d0<=RR t -> (Xx t*Yy t-Xy t*Yx t)^2 <= CC.
Proof. intros Ht H1 H2. destruct pos0 as [P0 [P1 [P2 [P3 P4]]]]. pose proof (N t Ht) as H. pose proof (nc12 _ _ _ _ _ H) as c12. pose proof (nc13 _ _ _ _ _ H) as c13. pose proof (nc23 _ _ _ _ _ H) as c23.
 destruct (proche t) as [[_ A1] [_ A2]].
 set (dx := x1 q t-x2 q t). set (dy := y1 q t-y2 q t). set (ex := vx1 q t-vx2 q t). set (ey := vy1 q t-vy2 q t).
 pose proof (Px t Ht) as X0. pose proof (Py t Ht) as Y0. unfold impx in X0. unfold impy in Y0.
 assert (W1: vx3 q t = -(m1*vx1 q t+m2*vx2 q t)/m3) by (field_simplify_eq; lra). assert (W2: vy3 q t = -(m1*vy1 q t+m2*vy2 q t)/m3) by (field_simplify_eq; lra).
 assert (L: nmu*(dx*ey-dy*ex)+nnu*(Xx t*Yy t-Xy t*Yx t) = 0).
 { rewrite <- (Lz t Ht). unfold moment,nmu,nnu,Xx,Xy,Yx,Yy,dx,dy,ex,ey,M. rewrite W1,W2. field. repeat split; lra. }
 assert (E1: Xx t*Yy t-Xy t*Yx t = -(nmu/nnu)*(dx*ey-dy*ex)) by (apply Rmult_eq_reg_l with nnu; [|lra]; field_simplify; [lra|lra]).
 rewrite E1. replace ((-(nmu/nnu)*(dx*ey-dy*ex))^2) with ((nmu/nnu)^2*(dx*ey-dy*ex)^2) by ring. unfold CC. apply Rmult_le_compat_l. apply pow2_ge_0.
 assert (s12: D12 q t^2 = dx^2+dy^2) by (unfold D12,dist; apply pow2_sqrt; apply Rlt_le,arg,c12).
 apply Rle_trans with ((dx^2+dy^2)*(ex^2+ey^2)). { pose proof (pow2_ge_0 (dx*ex+dy*ey)). nra. } rewrite <- s12.
 assert (T0: nmu/2*(ex^2+ey^2) <= potentiel m1 m2 m3 q t).
 { apply Rle_trans with (cinetique m1 m2 m3 q t). 2:{ pose proof (En t Ht) as K. unfold energie in K. lra. }
   assert (Id: cinetique m1 m2 m3 q t = nmu/2*(ex^2+ey^2)+nnu/2*(Yx t^2+Yy t^2)). { unfold cinetique,nmu,nnu,Yx,Yy,ex,ey,M. rewrite W1,W2. field. repeat split; lra. }
   rewrite Id. pose proof (pow2_ge_0 (Yx t)). pose proof (pow2_ge_0 (Yy t)). assert (0<=nnu/2*(Yx t^2+Yy t^2)) by (apply Rmult_le_pos; lra). lra. }
 assert (U0: D12 q t^2*potentiel m1 m2 m3 q t <= (m1*m2+m3*(m1+m2))*d0).
 { unfold potentiel. assert (0<m1*m3) by (apply Rmult_lt_0_compat; auto). assert (0<m2*m3) by (apply Rmult_lt_0_compat; auto). assert (0<m1*m2) by (apply Rmult_lt_0_compat; auto).
   assert (B1: m1*m3/D13 q t<=m1*m3/d0) by (unfold Rdiv; apply Rmult_le_compat_l; [lra|apply Rinv_le_contravar; lra]). assert (B2: m2*m3/D23 q t<=m2*m3/d0) by (unfold Rdiv; apply Rmult_le_compat_l; [lra|apply Rinv_le_contravar; lra]).
   apply Rle_trans with (D12 q t^2*(m1*m2/D12 q t+m1*m3/d0+m2*m3/d0)). apply Rmult_le_compat_l. apply pow2_ge_0. lra.
   replace (D12 q t^2*(m1*m2/D12 q t+m1*m3/d0+m2*m3/d0)) with (m1*m2*D12 q t+D12 q t^2*((m1*m3+m2*m3)/d0)) by (field; lra).
   assert (D12 q t^2<=d0^2) by (apply pow_incr; lra). assert (0<=(m1*m3+m2*m3)/d0) by (apply Rlt_le,Rdiv_lt_0_compat; lra).
   apply Rle_trans with (m1*m2*d0+d0^2*((m1*m3+m2*m3)/d0)). apply Rplus_le_compat. apply Rmult_le_compat_l; lra. apply Rmult_le_compat_r; auto. apply Req_le; field; lra. }
 apply Rle_trans with (2/nmu*(D12 q t^2*potentiel m1 m2 m3 q t)). 2:{ apply Rmult_le_compat_l; auto. apply Rlt_le,Rdiv_lt_0_compat; lra. }
 replace (D12 q t^2*(ex^2+ey^2)) with (2/nmu*(D12 q t^2*(nmu/2*(ex^2+ey^2)))) by (field; lra). apply Rmult_le_compat_l. apply Rlt_le,Rdiv_lt_0_compat; lra. apply Rmult_le_compat_l; auto. apply pow2_ge_0. Qed.
(* un corps attirant : X.(q3-qi)/D^3 est compris entre 4/(27 R) et 4/R *)
Lemma attrait R D r a : 0<R -> 0<=r -> 2*r<=R -> D<=R+r -> R<=D+r -> a<=R*D -> R^2-R*r<=a -> 4/(27*R)<=a/D^3<=4/R.
Proof. intros PR Pr H1 H2 H3 H4 H5. assert (PD: R/2<=D) by lra. assert (D0: 0<D) by lra. assert (PD3: 0<D^3) by (now apply pow_lt). split.
 - apply Rmult_le_reg_r with (D^3); auto. replace (a/D^3*D^3) with a by (field; lra). apply Rle_trans with (4/(27*R)*(3*R/2)^3).
   + apply Rmult_le_compat_l. apply Rlt_le,Rdiv_lt_0_compat; lra. apply pow_incr; lra. + replace (4/(27*R)*(3*R/2)^3) with (R^2/2) by (field; lra). nra.
 - apply Rmult_le_reg_r with (D^3); auto. replace (a/D^3*D^3) with a by (field; lra). apply Rle_trans with (R*D); auto. apply Rmult_le_reg_l with (R/4). lra.
   replace (R/4*(4/R*D^3)) with (D^3) by (field; lra). assert (R^2/4<=D^2) by nra. simpl in *. nra. Qed.
Theorem bornes t : t0<t -> D12 q t<=d0 -> KK<=RR t -> -(4*M)/RR t^2<=RA t<=0 /\ 0<RR t.
Proof. intros Ht H1 H2. destruct pos0 as [P0 [P1 [P2 [P3 P4]]]]. pose proof (N t Ht) as H. pose proof (nc12 _ _ _ _ _ H) as c12. pose proof mub as [B1 [B2 B3]].
 assert (Q: 0<27*CC/(4*M)) by (apply Rdiv_lt_0_compat; lra). unfold KK in H2. assert (PR: 0<RR t) by lra. split; auto.
 pose proof (croix t Ht H1 ltac:(lra)) as Cx. destruct (proche t) as [[A1 A2] [A3 A4]]. pose proof (R2 t PR) as E2.
 set (dx := x1 q t-x2 q t). set (dy := y1 q t-y2 q t).
 set (a1 := Xx t*(x3 q t-x1 q t)+Xy t*(y3 q t-y1 q t)). set (a2 := Xx t*(x3 q t-x2 q t)+Xy t*(y3 q t-y2 q t)).
 assert (rr: RR t = sqrt (Xx t^2+Xy t^2)) by (unfold RR,dist; f_equal; ring). assert (r12: D12 q t = sqrt (dx^2+dy^2)) by reflexivity.
 assert (r12': sqrt (((-1)*dx)^2+((-1)*dy)^2) = D12 q t) by (rewrite r12; f_equal; ring).
 assert (C1: a1<=RR t*D13 q t). { unfold a1. eapply Rle_trans; [apply cs|]. rewrite <- rr. apply Req_le. f_equal. unfold D13,dist. f_equal. ring. }
 assert (C2: a2<=RR t*D23 q t). { unfold a2. eapply Rle_trans; [apply cs|]. rewrite <- rr. apply Req_le. f_equal. unfold D23,dist. f_equal. ring. }
 assert (PP: 0<=RR t*D12 q t) by (apply Rmult_le_pos; lra).
 assert (C3: RR t^2-RR t*D12 q t<=a1). { assert (e: a1 = RR t^2-mu2*(Xx t*dx+Xy t*dy)) by (rewrite E2; unfold a1,Xx,Xy,mu2,dx,dy; field; lra). pose proof (cs (Xx t) (Xy t) dx dy) as K. rewrite <- rr,<- r12 in K. rewrite e. nra. }
 assert (C4: RR t^2-RR t*D12 q t<=a2). { assert (e: a2 = RR t^2-mu1*(Xx t*((-1)*dx)+Xy t*((-1)*dy))) by (rewrite E2; unfold a2,Xx,Xy,mu1,dx,dy; field; lra). pose proof (cs (Xx t) (Xy t) ((-1)*dx) ((-1)*dy)) as K. rewrite <- rr,r12' in K. rewrite e. nra. }
 pose proof (attrait (RR t) (D13 q t) (D12 q t) a1 PR ltac:(lra) ltac:(lra) A1 A2 C1 C3) as [F1 F2]. pose proof (attrait (RR t) (D23 q t) (D12 q t) a2 PR ltac:(lra) ltac:(lra) A3 A4 C2 C4) as [F3 F4].
 set (g1 := a1/D13 q t^3) in *. set (g2 := a2/D23 q t^3) in *.
 assert (e: RA t = -M*(mu1*g1+mu2*g2)/RR t+(Xx t*Yy t-Xy t*Yx t)^2/RR t^3) by (unfold RA,Zx,Zy,g1,g2,a1,a2,Rdiv; ring).
 rewrite e. set (cr := (Xx t*Yy t-Xy t*Yx t)^2) in *. assert (0<=cr) by apply pow2_ge_0.
 assert (G1: 4/(27*RR t)<=mu1*g1+mu2*g2). { replace (4/(27*RR t)) with (mu1*(4/(27*RR t))+mu2*(4/(27*RR t))) by (rewrite <- Rmult_plus_distr_r,B3; ring). apply Rplus_le_compat; apply Rmult_le_compat_l; lra. }
 assert (G2: mu1*g1+mu2*g2<=4/RR t). { replace (4/RR t) with (mu1*(4/RR t)+mu2*(4/RR t)) by (rewrite <- Rmult_plus_distr_r,B3; ring). apply Rplus_le_compat; apply Rmult_le_compat_l; lra. }
 set (g := mu1*g1+mu2*g2) in *. assert (I: 0</RR t) by (now apply Rinv_0_lt_compat). assert (PR3: 0<RR t^3) by (now apply pow_lt). split.
 - assert (0<=cr/RR t^3) by (apply Rmult_le_pos; auto; apply Rlt_le,Rinv_0_lt_compat; auto).
   assert (M*g/RR t<=M*(4/RR t)/RR t) by (unfold Rdiv at 1 2; apply Rmult_le_compat_r; [lra|apply Rmult_le_compat_l; lra]).
   replace (-(4*M)/RR t^2) with (-(M*(4/RR t)/RR t)) by (field; lra). replace (-M*g/RR t) with (-(M*g/RR t)) by (unfold Rdiv; ring). lra.
 - assert (M*(4/(27*RR t))/RR t<=M*g/RR t) by (unfold Rdiv at 1 3; apply Rmult_le_compat_r; [lra|apply Rmult_le_compat_l; lra]).
   assert (cr/RR t^3<=M*(4/(27*RR t))/RR t). { apply Rmult_le_reg_r with (RR t^3); auto. replace (cr/RR t^3*RR t^3) with cr by (field; lra). replace (M*(4/(27*RR t))/RR t*RR t^3) with (4*M/27*RR t) by (field; lra).
     apply Rle_trans with CC; auto. replace CC with (4*M/27*(27*CC/(4*M))) by (field; lra). apply Rmult_le_compat_l; lra. }
   replace (-M*g/RR t) with (-(M*g/RR t)) by (unfold Rdiv; ring). lra. Qed.
End Paire.
