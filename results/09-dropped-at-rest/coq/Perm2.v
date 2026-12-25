(* Permutations des corps, constantes du mouvement, faits sur une paire serree, alignements. *)
From Coq Require Import Reals ZArith Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot.
Require Import Mecanique Forme2 Etats2 Limite2 Continu2 Mouvement2 Croissance2.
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
