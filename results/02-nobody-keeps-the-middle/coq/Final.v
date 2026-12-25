(* Permutations des corps, croissance au plus lineaire, theoreme et reponse aux deux questions. *)
From Coq Require Import Reals ZArith Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot.
Require Import Mecanique Forme Etat Limite Trajet Decroit Croissance.
Open Scope R_scope.
Lemma ds x y x' y' : dist x y x' y' = dist x' y' x y. Proof. unfold dist. apply (f_equal sqrt). ring. Qed.
Lemma ac m m' x y z d d' : acc m m' x y z d d' = acc m' m x z y d' d. Proof. unfold acc,Rdiv. generalize (/d^3) (/d'^3). intros. ring. Qed.
Definition sw12 q := Mv (x2 q) (y2 q) (x1 q) (y1 q) (x3 q) (y3 q) (vx2 q) (vy2 q) (vx1 q) (vy1 q) (vx3 q) (vy3 q).
Definition sw23 q := Mv (x1 q) (y1 q) (x3 q) (y3 q) (x2 q) (y2 q) (vx1 q) (vy1 q) (vx3 q) (vy3 q) (vx2 q) (vy2 q).
Lemma nsw12 m1 m2 m3 q t : newton m1 m2 m3 q t -> newton m2 m1 m3 (sw12 q) t.
Proof. intros [h1 h2 h3 a b c d e f g h i j k l]. constructor; unfold D12,D13,D23 in *; simpl; auto; rewrite ?(ds (x2 q t) (y2 q t) (x1 q t) (y1 q t)); auto; try (rewrite ac; assumption). Qed.
Lemma nsw23 m1 m2 m3 q t : newton m1 m2 m3 q t -> newton m1 m3 m2 (sw23 q) t.
Proof. intros [h1 h2 h3 a b c d e f g h i j k l]. constructor; unfold D12,D13,D23 in *; simpl; auto; rewrite ?(ds (x3 q t) (y3 q t) (x2 q t) (y2 q t)); auto; try (rewrite ac; assumption). Qed.
(* une solution : loi de Newton pour t>t0, centre de masse au repos, moment cinetique nul, energie negative *)
Record solution (m1 m2 m3 t0:R) (q:mouvement) : Prop := Sol {
 so_n : forall t, t0<t -> newton m1 m2 m3 q t;
 so_px : exists t, t0<t /\ impx m1 m2 m3 q t = 0 /\ impy m1 m2 m3 q t = 0 /\ moment m1 m2 m3 q t = 0 /\ energie m1 m2 m3 q t < 0 }.
Lemma ssw12 m1 m2 m3 t0 q : solution m1 m2 m3 t0 q -> solution m2 m1 m3 t0 (sw12 q).
Proof. intros [N [t [H1 [H2 [H3 [H4 H5]]]]]]. constructor. intros; apply nsw12; auto. exists t. unfold impx,impy,moment,energie,cinetique,potentiel,D12,D13,D23 in *; simpl in *. rewrite (ds (x2 q t) (y2 q t) (x1 q t) (y1 q t)).
 repeat split; auto; try lra; try (eapply Rle_lt_trans; [|exact H5]; apply Req_le; unfold Rdiv; ring). Qed.
Lemma ssw23 m1 m2 m3 t0 q : solution m1 m2 m3 t0 q -> solution m1 m3 m2 t0 (sw23 q).
Proof. intros [N [t [H1 [H2 [H3 [H4 H5]]]]]]. constructor. intros; apply nsw23; auto. exists t. unfold impx,impy,moment,energie,cinetique,potentiel,D12,D13,D23 in *; simpl in *. rewrite (ds (x3 q t) (y3 q t) (x2 q t) (y2 q t)).
 repeat split; auto; try lra; try (eapply Rle_lt_trans; [|exact H5]; apply Req_le; unfold Rdiv; ring). Qed.
Lemma ssp12 q t : sp_ (sw12 q) t = sp_ q t. Proof. unfold sp_,D12,D13,D23; simpl. rewrite (ds (x2 q t) (y2 q t) (x1 q t) (y1 q t)). field. Qed.
Lemma ssp23 q t : sp_ (sw23 q) t = sp_ q t. Proof. unfold sp_,D12,D13,D23; simpl. rewrite (ds (x3 q t) (y3 q t) (x2 q t) (y2 q t)). field. Qed.
Section S.
Variables m1 m2 m3 t0:R. Variable q:mouvement. Hypotheses (M1:0<m1)(M2:0<m2)(M3:0<m3).
Hypothesis So : solution m1 m2 m3 t0 q.
Lemma constantes : exists ka, 0<ka /\ forall t, t0<t -> impx m1 m2 m3 q t = 0 /\ impy m1 m2 m3 q t = 0 /\ moment m1 m2 m3 q t = 0 /\ energie m1 m2 m3 q t = -ka.
Proof. destruct So as [N [t [H1 [H2 [H3 [H4 H5]]]]]]. exists (-energie m1 m2 m3 q t). split. lra. intros u Hu. repeat split.
 - rewrite <- H2. now apply (c_px m1 m2 m3 t0). - rewrite <- H3. now apply (c_py m1 m2 m3 t0). - rewrite <- H4. now apply (c_L m1 m2 m3 t0). - rewrite Ropp_involutive. now apply (c_E m1 m2 m3 t0). Qed.
End S.
(* la paire (1,2) : les faits utiles, sans le detail *)
Definition fait (s r:R->R) (t0 d K:R) := exists (f g h:R->R) (A:R), 0<A /\ (forall t, t0<t -> r t<=d -> s t-3/2*d<=f t<=s t+d) /\ (forall t, t0<t -> r t<=d -> K<=f t -> is_derive f t (g t) /\ is_derive g t (h t) /\ -A/f t^2<=h t<=0 /\ 0<f t).
Lemma fait_mon s r t0 d K K' : K<=K' -> fait s r t0 d K -> fait s r t0 d K'.
Proof. intros L (f&g&h&A&H1&H2&H3). exists f,g,h,A. repeat split; auto; try (apply H2; auto); try (apply H3; auto; lra). Qed.
Lemma fait12 m1 m2 m3 t0 q ka : 0<m1->0<m2->0<m3->0<ka-> solution m1 m2 m3 t0 q -> (forall t, t0<t -> impx m1 m2 m3 q t = 0 /\ impy m1 m2 m3 q t = 0 /\ moment m1 m2 m3 q t = 0 /\ energie m1 m2 m3 q t = -ka) ->
  fait (sp_ q) (D12 q) t0 (d0 m1 m2 m3 ka) (KK m1 m2 m3 ka).
Proof. intros M1 M2 M3 KA So C. exists (RR m1 m2 q),(RV m1 m2 q),(RA m1 m2 m3 q),(4*(m1+m2+m3)). split; [lra|]. pose proof (so_n _ _ _ _ _ So) as N. split.
 - intros t Ht H. destruct (proche m1 m2 q M1 M2 t) as [[A1 A2] [A3 A4]]. pose proof (nc12 _ _ _ _ _ (N t Ht)). unfold sp_. lra.
 - intros t Ht H1 H2. destruct (bornes m1 m2 m3 t0 ka q M1 M2 M3 KA N (fun t H => proj1 (C t H)) (fun t H => proj1 (proj2 (C t H))) (fun t H => proj1 (proj2 (proj2 (C t H)))) (fun t H => proj2 (proj2 (proj2 (C t H)))) t Ht H1 H2) as [B1 B2].
   split; [|split; [|split]]; auto. apply (dRR m1 m2 m3 t0 q M1 M2 N); auto. apply (dRV m1 m2 m3 t0 q M1 M2 N); auto. Qed.
Lemma fait_ext s s' r r' t0 d d' K : (forall t, s t = s' t) -> (forall t, r t = r' t) -> d = d' -> fait s r t0 d K -> fait s' r' t0 d' K.
Proof. intros E1 E2 <- (f&g&h&A&H1&H2&H3). exists f,g,h,A. split; auto. split. intros t Ht Hr. rewrite <- E1. apply H2; auto. now rewrite E2. intros t Ht Hr. apply H3; auto. now rewrite E2. Qed.
Section Crois.
Variables m1 m2 m3 t0:R. Variable q:mouvement. Hypotheses (M1:0<m1)(M2:0<m2)(M3:0<m3).
Hypothesis So : solution m1 m2 m3 t0 q.
Lemma cs_ t : t0<t -> continuous (D12 q) t /\ continuous (D13 q) t /\ continuous (D23 q) t.
Proof. intro H. pose proof (so_n _ _ _ _ _ So) as N. repeat split; eapply cont_d; [apply (dd12 m1 m2 m3 t0 q N)|apply (dd13 m1 m2 m3 t0 q N)|apply (dd23 m1 m2 m3 t0 q N)]; auto. Qed.
Lemma csp t : t0<t -> continuous (sp_ q) t.
Proof. intro H. pose proof (so_n _ _ _ _ _ So) as N. unfold sp_. eapply cont_d. auto_derive. { repeat split; eexists; [apply (dd12 m1 m2 m3 t0 q N)|apply (dd13 m1 m2 m3 t0 q N)|apply (dd23 m1 m2 m3 t0 q N)]; auto. } reflexivity. Qed.
Lemma tri3 t : D12 q t<=D13 q t+D23 q t /\ D13 q t<=D12 q t+D23 q t /\ D23 q t<=D12 q t+D13 q t.
Proof. unfold D12,D13,D23,dist. repeat split.
 - replace ((x1 q t-x2 q t)^2+(y1 q t-y2 q t)^2) with (((x1 q t-x3 q t)+(x3 q t-x2 q t))^2+((y1 q t-y3 q t)+(y3 q t-y2 q t))^2) by ring. eapply Rle_trans; [apply tri|]. apply Req_le; f_equal; f_equal; ring.
 - replace ((x1 q t-x3 q t)^2+(y1 q t-y3 q t)^2) with (((x1 q t-x2 q t)+(x2 q t-x3 q t))^2+((y1 q t-y2 q t)+(y2 q t-y3 q t))^2) by ring. apply tri.
 - replace ((x2 q t-x3 q t)^2+(y2 q t-y3 q t)^2) with (((x2 q t-x1 q t)+(x1 q t-x3 q t))^2+((y2 q t-y1 q t)+(y1 q t-y3 q t))^2) by ring. eapply Rle_trans; [apply tri|]. apply Req_le; f_equal; f_equal; ring. Qed.
Theorem croissance T : exists a B C, t0<a /\ T<=a /\ 0<B /\ 0<C /\ forall t, a<=t -> sp_ q t<=B+C*(t-a).
Proof. destruct (constantes m1 m2 m3 t0 q So) as [ka [KA C]]. pose proof (so_n _ _ _ _ _ So) as N. set (d := d0 m1 m2 m3 ka).
 assert (Pd: 0<d) by (apply (pos0 m1 m2 m3 ka M1 M2 M3 KA)).
 pose proof (fait12 m1 m2 m3 t0 q ka M1 M2 M3 KA So C) as F1.
 assert (F2: fait (sp_ q) (D13 q) t0 d (KK m1 m3 m2 ka)).
 { apply (fait_ext (sp_ (sw23 q)) (sp_ q) (D12 (sw23 q)) (D13 q) t0 (d0 m1 m3 m2 ka) d); auto. apply ssp23. unfold d,d0. f_equal; ring.
   apply fait12; auto. now apply ssw23. intros t Ht. destruct (C t Ht) as [c1 [c2 [c3 c4]]]. unfold impx,impy,moment,energie,cinetique,potentiel,D12,D13,D23 in *; simpl in *. rewrite (ds (x3 q t) (y3 q t) (x2 q t) (y2 q t)). repeat split; try lra; try (rewrite <- c4; unfold Rdiv; ring). }
 assert (F3: fait (sp_ q) (D23 q) t0 d (KK m2 m3 m1 ka)).
 { apply (fait_ext (sp_ (sw23 (sw12 q))) (sp_ q) (D12 (sw23 (sw12 q))) (D23 q) t0 (d0 m2 m3 m1 ka) d); auto. intro; rewrite ssp23; apply ssp12. unfold d,d0. f_equal; ring.
   apply fait12; auto. now apply ssw23,ssw12. intros t Ht. destruct (C t Ht) as [c1 [c2 [c3 c4]]]. unfold impx,impy,moment,energie,cinetique,potentiel,D12,D13,D23 in *; simpl in *. rewrite (ds (x3 q t) (y3 q t) (x1 q t) (y1 q t)),(ds (x2 q t) (y2 q t) (x1 q t) (y1 q t)). repeat split; try lra; try (rewrite <- c4; unfold Rdiv; ring). }
 set (K0 := Rmax 1 (Rmax (KK m1 m2 m3 ka) (Rmax (KK m1 m3 m2 ka) (KK m2 m3 m1 ka)))).
 assert (L0: 1<=K0) by apply Rmax_l. assert (L1: KK m1 m2 m3 ka<=K0) by (eapply Rle_trans; [apply Rmax_l|apply Rmax_r]).
 assert (L2: KK m1 m3 m2 ka<=K0) by (eapply Rle_trans; [apply Rmax_l|eapply Rle_trans; [apply Rmax_r|apply Rmax_r]]). assert (L3: KK m2 m3 m1 ka<=K0) by (eapply Rle_trans; [apply Rmax_r|eapply Rle_trans; [apply Rmax_r|apply Rmax_r]]).
 apply (fait_mon _ _ _ _ _ _ L1) in F1. apply (fait_mon _ _ _ _ _ _ L2) in F2. apply (fait_mon _ _ _ _ _ _ L3) in F3. clear L1 L2 L3. clearbody K0. change (d0 m1 m2 m3 ka) with d in F1.
 set (K := K0+3*d).
 (* une paire au moins est serree *)
 assert (P1: forall t, t0<t -> D12 q t<=d \/ D13 q t<=d \/ D23 q t<=d).
 { intros t Ht. destruct (Rle_or_lt (D12 q t) d) as [|h1]; auto. destruct (Rle_or_lt (D13 q t) d) as [|h2]; auto. destruct (Rle_or_lt (D23 q t) d) as [|h3]; auto. exfalso.
   destruct (C t Ht) as [_ [_ [_ c4]]]. unfold energie in c4. assert (0<=cinetique m1 m2 m3 q t). { unfold cinetique. assert (forall m x y, 0<m -> 0<=m*(x^2+y^2)) by (intros m x y Hm; apply Rmult_le_pos; [lra|]; pose proof (pow2_ge_0 x); pose proof (pow2_ge_0 y); lra). pose proof (H m1 (vx1 q t) (vy1 q t) M1). pose proof (H m2 (vx2 q t) (vy2 q t) M2). pose proof (H m3 (vx3 q t) (vy3 q t) M3). lra. }
   assert (potentiel m1 m2 m3 q t<ka). 2:lra.
   assert (E: ka = m1*m2/d+m1*m3/d+m2*m3/d) by (unfold d,d0; field; repeat split; try lra; assert (0<m1*m2) by (now apply Rmult_lt_0_compat); assert (0<m1*m3) by (now apply Rmult_lt_0_compat); assert (0<m2*m3) by (now apply Rmult_lt_0_compat); lra).
   rewrite E. unfold potentiel,Rdiv. repeat apply Rplus_lt_compat; apply Rmult_lt_compat_l; try (now apply Rmult_lt_0_compat); apply Rinv_lt_contravar; auto; apply Rmult_lt_0_compat; lra. }
 (* sur un intervalle ou s>=K, la meme paire reste serree *)
 assert (P2: forall r, r = D12 q \/ r = D13 q \/ r = D23 q -> forall a b, t0<a -> a<=b -> (forall x, a<=x<=b -> K<=sp_ q x) -> r a<=d -> forall x, a<=x<=b -> r x<=d).
 { intros r Hr a b Ha Hab HK Ra x Hx. destruct (Rle_or_lt (r x) d) as [|h]; auto. exfalso.
   assert (Z: forall y, a<=y<=b -> r y<=d \/ 2*d<=r y). { intros y Hy. pose proof (HK y Hy) as k. pose proof (tri3 y) as [t1 [t2 t3]]. pose proof (P1 y ltac:(lra)) as p. unfold sp_,K in k. destruct Hr as [->|[->| ->]]; lra. }
   assert (Cr: forall y, a<=y<=x -> continuous r y). { intros y Hy. destruct (cs_ y ltac:(lra)) as [k1 [k2 k3]]. destruct Hr as [->|[->| ->]]; auto. }
   destruct (Z x Hx) as [|h2]; [lra|]. destruct (ivt r a x (3/2*d)) as [y [Hy Ey]]; auto; try lra. destruct (Z y ltac:(lra)); lra. }
 assert (P3: forall a, t0<a -> exists r, (r = D12 q \/ r = D13 q \/ r = D23 q) /\ r a<=d /\ fait (sp_ q) r t0 d K0 /\ True).
 { intros a Ha. destruct (P1 a Ha) as [h|[h|h]]; [exists (D12 q)|exists (D13 q)|exists (D23 q)]; repeat split; auto. }
 set (T0 := Rmax T (t0+1)). assert (T1: T<=T0) by apply Rmax_l. assert (T2: t0+1<=T0) by apply Rmax_r.
 destruct (classic (exists a, T0<=a /\ forall t, a<=t -> K<=sp_ q t)) as [[a [Ha HK]]|NE].
 - (* le troisieme corps ne revient pas *)
   destruct (P3 a ltac:(lra)) as [r [Hr [Ra [(f&g&h&A&PA&H2&H3) _]]]].
   assert (S0: forall t, a<=t -> r t<=d) by (intros t Ht; apply (P2 r Hr a t); auto; try lra; intros; apply HK; lra).
   assert (S1: forall t, a<=t -> K0<=f t) by (intros t Ht; pose proof (proj1 (H2 t ltac:(lra) (S0 t Ht))); pose proof (HK t Ht); unfold K in *; lra).
   exists a,(Rabs (f a)+3/2*d+1),(Rabs (g a)+1). pose proof (Rabs_pos (f a)). pose proof (Rabs_pos (g a)). repeat split; try lra.
   intros t Ht. pose proof (fuite f g h a t Ht) as Fu. assert (f t<=f a+Rabs (g a)*(t-a)). { apply Fu. intros x Hx. destruct (H3 x ltac:(lra) (S0 x Hx) (S1 x Hx)) as [q1 [q2 [q3 _]]]. split; [exact q1|split; [exact q2|lra]]. }
   pose proof (proj1 (H2 t ltac:(lra) (S0 t Ht))). pose proof (Rle_abs (f a)). replace ((Rabs (g a)+1)*(t-a)) with (Rabs (g a)*(t-a)+(t-a)) by ring. lra.
 - (* il revient toujours *)
   assert (R: forall a, T0<=a -> exists t, a<=t /\ sp_ q t<K). { intros a Ha. apply NNPP. intro no. apply NE. exists a. split; auto. intros t Ht. destruct (Rle_or_lt K (sp_ q t)); auto. exfalso. apply no. now exists t. }
   destruct (R T0 ltac:(lra)) as [a [Ha Sa]].
   assert (V: exists V, 0<=V /\ forall t, a<=t -> K<sp_ q t -> sp_ q t<=K+3*d+V*(t-a)).
   { (* une vitesse maximale commune aux trois paires *)
     assert (W: forall r, r = D12 q \/ r = D13 q \/ r = D23 q -> fait (sp_ q) r t0 d K0 -> exists V, 0<=V /\ forall t al be, a<=al -> al<t<be -> r al<=d -> sp_ q al=K -> sp_ q be=K -> (forall x, al<=x<=be -> K<=sp_ q x) -> sp_ q t<=K+3*d+V*(t-a)).
     { intros r Hr (f&g&h&A&PA&H2&H3). exists (sqrt (2*A/K0)). split. apply sqrt_pos. intros t al be Hal Ht Ral E1 E2 HK.
       assert (S0: forall x, al<=x<=be -> r x<=d) by (apply (P2 r Hr al be); auto; lra).
       assert (S1: forall x, al<=x<=be -> K0<=f x) by (intros x Hx; pose proof (proj1 (H2 x ltac:(lra) (S0 x Hx))); pose proof (HK x Hx); unfold K in *; lra).
       assert (Ex: f t<=K+d+sqrt (2*A/K0)*(t-al)). { apply (excursion f g h A K0 PA ltac:(lra) al t be (K+d) Ht).
         - intros x Hx. destruct (H3 x ltac:(lra) (S0 x Hx) (S1 x Hx)) as [q1 [q2 [q3 _]]]. auto.
         - rewrite <- E1. apply (H2 al); [lra|apply S0; lra]. - rewrite <- E2. apply (H2 be); [lra|apply S0; lra]. }
       pose proof (proj1 (H2 t ltac:(lra) (S0 t ltac:(lra)))). pose proof (sqrt_pos (2*A/K0)). assert (sqrt (2*A/K0)*(t-al)<=sqrt (2*A/K0)*(t-a)) by (apply Rmult_le_compat_l; lra). lra. }
     assert (F: forall r, r = D12 q \/ r = D13 q \/ r = D23 q -> exists V, 0<=V /\ forall t al be, a<=al -> al<t<be -> r al<=d -> sp_ q al=K -> sp_ q be=K -> (forall x, al<=x<=be -> K<=sp_ q x) -> sp_ q t<=K+3*d+V*(t-a)).
     { intros r Hr. apply W; auto. destruct Hr as [->|[->| ->]]; auto. }
     destruct (F (D12 q)) as [V1 [v1 k1]]; auto. destruct (F (D13 q)) as [V2 [v2 k2]]; auto. destruct (F (D23 q)) as [V3 [v3 k3]]; auto.
     exists (V1+V2+V3). split. lra. intros t Ht Hs.
     assert (Hat: a<t) by (destruct (Req_dec a t) as [<-|]; lra).
     destruct (dernier (sp_ q) K a t Hat) as [al [B1 [B2 B3]]]; [intros; apply csp; lra|lra|auto|].
     destruct (R t ltac:(lra)) as [b [Hb Sb]]. assert (Htb: t<b) by (destruct (Req_dec t b) as [<-|]; lra).
     destruct (premier (sp_ q) K t b Htb) as [be [D1 [D2 D3]]]; [intros; apply csp; lra|lra|auto|].
     assert (HK: forall x, al<=x<=be -> K<=sp_ q x) by (intros x Hx; destruct (Rle_or_lt x t); [apply B3; lra|apply D3; lra]).
     assert (0<=V1*(t-a)) by (apply Rmult_le_pos; lra). assert (0<=V2*(t-a)) by (apply Rmult_le_pos; lra). assert (0<=V3*(t-a)) by (apply Rmult_le_pos; lra).
     replace ((V1+V2+V3)*(t-a)) with (V1*(t-a)+V2*(t-a)+V3*(t-a)) by ring.
     destruct (P1 al ltac:(lra)) as [h|[h|h]].
     + assert (sp_ q t<=K+3*d+V1*(t-a)) by (apply (k1 t al be); auto; lra). lra.
     + assert (sp_ q t<=K+3*d+V2*(t-a)) by (apply (k2 t al be); auto; lra). lra.
     + assert (sp_ q t<=K+3*d+V3*(t-a)) by (apply (k3 t al be); auto; lra). lra. }
   destruct V as [V [PV HV]]. exists a,(K+3*d),(V+1). unfold K in *. repeat split; try lra. intros t Ht. assert (0<=V*(t-a)) by (apply Rmult_le_pos; lra). replace ((V+1)*(t-a)) with (V*(t-a)+(t-a)) by ring. destruct (Rle_or_lt (sp_ q t) (K0+3*d)) as [h|h]. lra. pose proof (HV t Ht h). lra.
Qed.
End Crois.
(* ---- alignements ---- *)
Definition entre x y x' y' x'' y'' := exists l, 0<l<1 /\ x = (1-l)*x'+l*x'' /\ y = (1-l)*y'+l*y''.
(* type k : le corps k est strictement entre les deux autres *)
Definition type (k:nat) (q:mouvement) (t:R) : Prop := match k with
 | 1 => entre (x1 q t) (y1 q t) (x2 q t) (y2 q t) (x3 q t) (y3 q t)
 | 2 => entre (x2 q t) (y2 q t) (x1 q t) (y1 q t) (x3 q t) (y3 q t)
 | 3 => entre (x3 q t) (y3 q t) (x1 q t) (y1 q t) (x2 q t) (y2 q t) | _ => False end%nat.
Lemma egal_entre x y x' y' x'' y'' : 0<dist x y x' y' -> 0<dist x y x'' y'' -> dist x' y' x'' y'' = dist x y x' y'+dist x y x'' y'' -> entre x y x' y' x'' y''.
Proof. intros H1 H2 E. pose proof (Rlt_le _ _ (arg _ _ H1)) as p1. pose proof (Rlt_le _ _ (arg _ _ H2)) as p2.
 assert (e1: dist x y x' y'^2 = (x-x')^2+(y-y')^2) by (unfold dist; now apply pow2_sqrt). assert (e2: dist x y x'' y''^2 = (x-x'')^2+(y-y'')^2) by (unfold dist; now apply pow2_sqrt).
 assert (e3: dist x' y' x'' y''^2 = (x'-x'')^2+(y'-y'')^2) by (unfold dist; apply pow2_sqrt; pose proof (pow2_ge_0 (x'-x'')); pose proof (pow2_ge_0 (y'-y'')); lra).
 rewrite E in e3. set (a := dist x y x' y') in *. set (b := dist x y x'' y'') in *. clearbody a b.
 assert (d: a*b = -((x-x')*(x-x'')+(y-y')*(y-y''))) by nra.
 assert (z: (b*(x-x')+a*(x-x''))^2+(b*(y-y')+a*(y-y''))^2 = 0). { transitivity (b^2*((x-x')^2+(y-y')^2)+a^2*((x-x'')^2+(y-y'')^2)+2*(a*b)*((x-x')*(x-x'')+(y-y')*(y-y''))). ring. rewrite <- e1,<- e2. replace ((x-x')*(x-x'')+(y-y')*(y-y'')) with (-(a*b)) by lra. ring. }
 pose proof (pow2_ge_0 (b*(x-x')+a*(x-x''))) as g1. pose proof (pow2_ge_0 (b*(y-y')+a*(y-y''))) as g2.
 assert (z1: b*(x-x')+a*(x-x'') = 0) by (apply Rsqr_0_uniq; unfold Rsqr; lra). assert (z2: b*(y-y')+a*(y-y'') = 0) by (apply Rsqr_0_uniq; unfold Rsqr; lra).
 exists (a/(a+b)). split. { split. apply Rdiv_lt_0_compat; lra. apply Rmult_lt_reg_r with (a+b). lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l; lra. }
 split; apply Rmult_eq_reg_r with (a+b); try lra; field_simplify; try lra. Qed.
Section Prin.
Variables m1 m2 m3 t0:R. Variable q:mouvement. Hypotheses (M1:0<m1)(M2:0<m2)(M3:0<m3) (L2:m1<=m2) (L3:m1<=m3).
Hypothesis So : solution m1 m2 m3 t0 q.
Lemma coeur T : exists t, T<t /\ t0<t /\ (type 1 q t \/ type 2 q t).
Proof. apply NNPP. intro no. pose proof (so_n _ _ _ _ _ So) as N.
 destruct (constantes m1 m2 m3 t0 q So) as [ka [KA C]].
 assert (A1': forall t, T<t -> t0<t -> D23 q t<D12 q t+D13 q t /\ D13 q t<D12 q t+D23 q t).
 { intros t H1 H2. destruct (N t H2) as [c12 c13 c23 _ _ _ _ _ _ _ _ _ _ _ _]. destruct (tri3 q t) as [t1 [t2 t3]]. split.
   - destruct (Req_dec (D23 q t) (D12 q t+D13 q t)) as [e|]; [|lra]. exfalso. apply no. exists t. repeat split; auto. left. apply egal_entre; auto.
   - destruct (Req_dec (D13 q t) (D12 q t+D23 q t)) as [e|]; [|lra]. exfalso. apply no. exists t. repeat split; auto. right. unfold D12,D13,D23 in *. rewrite (ds (x1 q t) (y1 q t) (x2 q t) (y2 q t)) in *. apply egal_entre; auto. }
 destruct (croissance m1 m2 m3 t0 q M1 M2 M3 So (T+1)) as [a [B [G [a0 [aT [PB [PG HS]]]]]]].
 assert (I1: 0</m1) by (now apply Rinv_0_lt_compat). assert (I2: 0</m2) by (now apply Rinv_0_lt_compat). assert (I3: 0</m3) by (now apply Rinv_0_lt_compat).
 assert (J2: /m2<=/m1) by (now apply Rinv_le_contravar). assert (J3: /m3<=/m1) by (now apply Rinv_le_contravar).
 set (F := vF m1 m2 m3 q). set (c := /m1*/m2/(16*(/m1+/m2)^2)).
 assert (Pc: 0<c). { unfold c. apply Rdiv_lt_0_compat. now apply Rmult_lt_0_compat. apply Rmult_lt_0_compat. lra. apply pow_lt. lra. }
 set (w2 := /m3*ka). assert (P2: 0<w2) by (now apply Rmult_lt_0_compat). set (w := sqrt w2). assert (Pw: 0<w) by (now apply sqrt_lt_R0). assert (Ew: w*w = w2) by (apply sqrt_sqrt; lra).
 assert (D: forall t, a<=t -> exists l, is_derive F t l /\ l<=-c*(w2+F t^2)/sp_ q t).
 { intros t Ht. assert (Ht0: t0<t) by lra. destruct (C t Ht0) as [px [py [lz en]]]. destruct (A1' t ltac:(lra) Ht0) as [s1 s2].
   pose proof (N t Ht0) as Nt. pose proof (nc12 _ _ _ _ _ Nt) as c12. pose proof (nc13 _ _ _ _ _ Nt) as c13. pose proof (nc23 _ _ _ _ _ Nt) as c23.
   assert (Pxx: forall t, t0<t -> impx m1 m2 m3 q t = 0) by (intros u Hu; apply (C u Hu)). assert (Pyy: forall t, t0<t -> impy m1 m2 m3 q t = 0) by (intros u Hu; apply (C u Hu)).
   pose proof (e_rx m1 m2 m3 t0 q Pxx t Ht0) as ex1. pose proof (e_ry m1 m2 m3 t0 q Pyy t Ht0) as ey1. pose proof (e23 m1 m2 q t) as e23'.
   set (e := es m1 m2 q t) in *. assert (r12: R12 e = D12 q t) by reflexivity. assert (r13: R13 e = D13 q t) by reflexivity.
   assert (S0: sp (R12 e) (R13 e) (R23 e) = sp_ q t) by (rewrite r12,r13,e23'; reflexivity).
   assert (K1: 0<T1 (R12 e) (R13 e) (R23 e)) by (unfold T1; rewrite S0,e23'; unfold sp_; lra). assert (K2: 0<T2 (R12 e) (R13 e) (R23 e)) by (unfold T2; rewrite S0,r13; unfold sp_; lra).
   eexists. split. apply (dvF m1 m2 m3 t0 q M1 M2 M3 N Pxx Pyy t Ht0 K1 K2).
   assert (LZ: Lz e = 0). { rewrite <- lz. unfold impx in px. unfold impy in py. unfold Lz,moment,gx,gy,e; simpl. replace (m3*(x3 q t*vy3 q t-y3 q t*vx3 q t)) with (x3 q t*(m3*vy3 q t)-y3 q t*(m3*vx3 q t)) by ring. replace (m3*vy3 q t) with (-(m1*vy1 q t+m2*vy2 q t)) by lra. replace (m3*vx3 q t) with (-(m1*vx1 q t+m2*vx2 q t)) by lra. ring. }
   assert (EU: UP (/m1) (/m2) (/m3) (R12 e) (R13 e) (R23 e) = potentiel m1 m2 m3 q t) by (unfold UP,potentiel; rewrite r12,r13,e23'; field; repeat split; lra).
   assert (ET: TP (/m1) (/m2) (/m3) (v11 e) (v22 e) (v33 e) = cinetique m1 m2 m3 q t) by (unfold TP,v33; rewrite ex1,ey1; unfold v11,v22,cinetique,e; simpl; field; repeat split; lra).
   assert (K0: 0<=cinetique m1 m2 m3 q t). { unfold cinetique. assert (forall m x y, 0<m -> 0<=m*(x^2+y^2)) by (intros m x y Hm; apply Rmult_le_pos; [lra|]; pose proof (pow2_ge_0 x); pose proof (pow2_ge_0 y); lra). pose proof (H m1 (vx1 q t) (vy1 q t) M1). pose proof (H m2 (vx2 q t) (vy2 q t) M2). pose proof (H m3 (vx3 q t) (vy3 q t) M3). lra. }
   unfold energie in en.
   eapply Rle_trans. apply (inegalite e); auto; try (rewrite e23'; auto); try (rewrite <- e23'; auto). rewrite EU,ET; lra.
   rewrite EU,S0. change (/m1*/m2/(16*(/m1+/m2)^2)) with c. change (FP _ _ _ _ _ _ _ _ _ _ _ _ _ _) with (F t).
   assert (Ps: 0<sp_ q t) by (unfold sp_; lra). unfold Rdiv. apply Rmult_le_compat_r. apply Rlt_le,Rinv_0_lt_compat,Ps.
   assert (w2<=/m3*potentiel m1 m2 m3 q t) by (unfold w2; apply Rmult_le_compat_l; lra). assert (0<=c*(/m3*potentiel m1 m2 m3 q t-w2)) by (apply Rmult_le_pos; lra). lra. }
 set (k := c*w/G). assert (Pk: 0<k) by (unfold k; apply Rdiv_lt_0_compat; auto; now apply Rmult_lt_0_compat).
 set (Y := ln B+(PI/k+1)). assert (HPI: 0<PI/k) by (apply Rdiv_lt_0_compat; auto; apply PI_RGT_0).
 set (b := a+(exp Y-B)/G). assert (EB: B<exp Y) by (rewrite <- (exp_ln B PB) at 1; apply exp_increasing; unfold Y; lra).
 assert (ab: a<b) by (unfold b; assert (0<(exp Y-B)/G) by (apply Rdiv_lt_0_compat; lra); lra).
 assert (Dg: forall t, a<=t -> exists l, is_derive (fun t => atan (F t/w)+k*ln (B+G*(t-a))) t l /\ l<=0).
 { intros t Ht. destruct (D t Ht) as [l [Dl Hl]]. assert (Pb: 0<B+G*(t-a)) by (assert (0<=G*(t-a)) by (apply Rmult_le_pos; lra); lra).
   exists (w*l/(w2+F t^2)+k*G/(B+G*(t-a))). assert (Pq: 0<w2+F t^2) by (pose proof (pow2_ge_0 (F t)); lra). split.
   - auto_derive. { repeat split; try (eexists; exact Dl); auto. } rewrite (UD F t l Dl). rewrite <- Ew in *. field. repeat split; try lra.
   - assert (Ps: 0<sp_ q t) by (destruct (N t ltac:(lra)) as [c1 c2 c3 _ _ _ _ _ _ _ _ _ _ _ _]; unfold sp_; lra).
     assert (w*l/(w2+F t^2)<=-(c*w)/sp_ q t). { apply Rmult_le_reg_r with (w2+F t^2); auto. replace (w*l/(w2+F t^2)*(w2+F t^2)) with (w*l) by (field; lra). replace (-(c*w)/sp_ q t*(w2+F t^2)) with (w*(-c*(w2+F t^2)/sp_ q t)) by (field; lra). apply Rmult_le_compat_l; lra. }
     replace (k*G/(B+G*(t-a))) with (c*w/(B+G*(t-a))) by (unfold k; field; lra).
     assert (c*w/(B+G*(t-a))<=c*w/sp_ q t). { unfold Rdiv. apply Rmult_le_compat_l. apply Rlt_le; now apply Rmult_lt_0_compat. apply Rinv_le_contravar; auto. }
     replace (-(c*w)/sp_ q t) with (-(c*w/sp_ q t)) in * by (unfold Rdiv; ring). lra. }
 set (H := fun t => atan (F t/w)+k*ln (B+G*(t-a))) in *.
 destruct (MVT_gen H a b (Derive H)) as [x [Hx Ex]]; rewrite ?Rmin_left,?Rmax_right in * by lra.
 - intros x Hx. destruct (Dg x ltac:(lra)) as [l [Dl _]]. apply Derive_correct. now exists l.
 - intros x Hx. destruct (Dg x ltac:(lra)) as [l [Dl _]]. apply continuity_pt_filterlim. apply (cont_d H x l Dl).
 - destruct (Dg x ltac:(lra)) as [l [Dl Hl]]. assert (DH: Derive H x = l) by (apply is_derive_unique; exact Dl). rewrite DH in Ex. assert (H b<=H a) by nra.
   unfold H in H0. replace (B+G*(a-a)) with B in H0 by ring. replace (B+G*(b-a)) with (exp Y) in H0 by (unfold b; field; lra). rewrite ln_exp in H0.
   destruct (atan_bound (F a/w)) as [_ u1]. destruct (atan_bound (F b/w)) as [u2 _]. unfold Y in H0.
   replace (k*(ln B+(PI/k+1))) with (k*ln B+PI+k) in H0 by (field; lra). lra. Qed.
End Prin.
(* THEOREME. Si m3 >= min(m1,m2), toute solution a des alignements de type 1 ou 2 apres tout instant. *)
Theorem horloge m1 m2 m3 t0 q : 0<m1 -> 0<m2 -> 0<m3 -> Rmin m1 m2<=m3 -> solution m1 m2 m3 t0 q -> forall T, exists t, T<t /\ t0<t /\ (type 1 q t \/ type 2 q t).
Proof. intros M1 M2 M3 L So T. destruct (Rle_dec m1 m2) as [h|h].
 - rewrite Rmin_left in L by auto. now apply (coeur m1 m2 m3).
 - rewrite Rmin_right in L by lra. destruct (coeur m2 m1 m3 t0 (sw12 q) M2 M1 M3 ltac:(lra) L (ssw12 _ _ _ _ _ So) T) as [t [H1 [H2 H3]]]. exists t. repeat split; auto. destruct H3; [right|left]; assumption. Qed.
(* Suite des alignements d'un mouvement defini pour tout temps : tau enumere tous les alignements dans l'ordre, sigma donne leur type. *)
Definition realise (q:mouvement) (sigma:Z->nat) := exists tau:Z->R, (forall n, tau n<tau (n+1)%Z) /\ (forall n, type (sigma n) q (tau n)) /\ (forall t k, type k q t -> exists n, tau n = t /\ sigma n = k).
Definition solution_globale m1 m2 m3 q := forall t0, solution m1 m2 m3 t0 q.
Definition periodique (q:mouvement) := exists T, 0<T /\ forall t, x1 q (t+T) = x1 q t /\ y1 q (t+T) = y1 q t /\ x2 q (t+T) = x2 q t /\ y2 q (t+T) = y2 q t /\ x3 q (t+T) = x3 q t /\ y3 q (t+T) = y3 q t.
Theorem suite_constante m1 m2 m3 : 0<m1 -> 0<m2 -> 0<m3 -> Rmin m1 m2<=m3 -> ~ exists q, solution_globale m1 m2 m3 q /\ realise q (fun _ => 3%nat).
Proof. intros M1 M2 M3 L [q [So [tau [_ [_ H]]]]]. destruct (horloge m1 m2 m3 0 q M1 M2 M3 L (So 0) 0) as [t [_ [_ [h|h]]]]; destruct (H t _ h) as [n [_ e]]; discriminate. Qed.
Theorem suite_constante2 m1 m2 m3 : 0<m1 -> 0<m2 -> 0<m3 -> Rmin m1 m3<=m2 -> ~ exists q, solution_globale m1 m2 m3 q /\ realise q (fun _ => 2%nat).
Proof. intros M1 M2 M3 L [q [So [tau [_ [_ H]]]]]. destruct (horloge m1 m3 m2 0 (sw23 q) M1 M3 M2 L (ssw23 _ _ _ _ _ (So 0)) 0) as [t [_ [_ [h|h]]]].
 - assert (h': type 1 q t). { destruct h as [l [h1 [h2 h3]]]. exists (1-l). simpl in *. split; [lra|]. split; lra. } destruct (H t _ h') as [n [_ e]]; discriminate.
 - assert (h': type 3 q t) by exact h. destruct (H t _ h') as [n [_ e]]; discriminate. Qed.
(* Question 1 : toutes les suites sont-elles realisees par des solutions sans collision ? NON, pour toutes les masses. *)
Theorem question1 m1 m2 m3 : 0<m1 -> 0<m2 -> 0<m3 -> ~ (forall sigma:Z->nat, (forall n, 1<=sigma n<=3)%nat -> exists q, solution_globale m1 m2 m3 q /\ realise q sigma).
Proof. intros M1 M2 M3 A. destruct (Rle_dec (Rmin m1 m2) m3) as [h|h].
 - apply (suite_constante m1 m2 m3 M1 M2 M3 h). apply A. intro; lia.
 - apply (suite_constante2 m1 m2 m3 M1 M2 M3). apply Rnot_le_lt in h. pose proof (Rmin_l m1 m2). pose proof (Rmin_r m1 m2). rewrite Rmin_right by lra. lra. apply A. intro; lia. Qed.
(* Question 2 : toutes les suites periodiques sont-elles realisees par des solutions periodiques ? NON, pour toutes les masses. *)
Theorem question2 m1 m2 m3 : 0<m1 -> 0<m2 -> 0<m3 -> ~ (forall sigma:Z->nat, (forall n, 1<=sigma n<=3)%nat -> (exists p, (0<p)%Z /\ forall n, sigma (n+p)%Z = sigma n) -> exists q, solution_globale m1 m2 m3 q /\ periodique q /\ realise q sigma).
Proof. intros M1 M2 M3 A. destruct (Rle_dec (Rmin m1 m2) m3) as [h|h].
 - apply (suite_constante m1 m2 m3 M1 M2 M3 h). destruct (A (fun _ => 3%nat)) as [q [Q1 [_ Q2]]]. intro; lia. exists 1%Z; split; [lia|auto]. now exists q.
 - apply (suite_constante2 m1 m2 m3 M1 M2 M3). apply Rnot_le_lt in h. pose proof (Rmin_l m1 m2). pose proof (Rmin_r m1 m2). rewrite Rmin_right by lra. lra. destruct (A (fun _ => 2%nat)) as [q [Q1 [_ Q2]]]. intro; lia. exists 1%Z; split; [lia|auto]. now exists q. Qed.
Print Assumptions question1. Print Assumptions question2.
