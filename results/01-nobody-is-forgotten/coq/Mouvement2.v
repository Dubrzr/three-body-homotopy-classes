(* Solutions des equations de Newton, lois de conservation ; derivee de F le long du mouvement. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot.
Require Import Mecanique Forme2 Etats2 Limite2 Continu2.
Open Scope R_scope.
Record mouvement := Mv { x1:R->R; y1:R->R; x2:R->R; y2:R->R; x3:R->R; y3:R->R; vx1:R->R; vy1:R->R; vx2:R->R; vy2:R->R; vx3:R->R; vy3:R->R }.
Definition dist (x y x' y':R) := sqrt ((x-x')^2+(y-y')^2).
(* acceleration du corps en (x,y) : attraction de m' en (x',y') et de m'' en (x'',y'') *)
Definition acc m' m'' (x x' x'' d' d'':R) := -m'*(x-x')/d'^3-m''*(x-x'')/d''^3.
Definition D12 q t := dist (x1 q t) (y1 q t) (x2 q t) (y2 q t).
Definition D13 q t := dist (x1 q t) (y1 q t) (x3 q t) (y3 q t).
Definition D23 q t := dist (x2 q t) (y2 q t) (x3 q t) (y3 q t).
(* loi de Newton (G=1), sans collision, a l'instant t *)
Record newton (m1 m2 m3:R) (q:mouvement) (t:R) : Prop := Nw {
 nc12 : 0 < D12 q t; nc13 : 0 < D13 q t; nc23 : 0 < D23 q t;
 n1x : is_derive (x1 q) t (vx1 q t); n1y : is_derive (y1 q) t (vy1 q t);
 n2x : is_derive (x2 q) t (vx2 q t); n2y : is_derive (y2 q) t (vy2 q t);
 n3x : is_derive (x3 q) t (vx3 q t); n3y : is_derive (y3 q) t (vy3 q t);
 a1x : is_derive (vx1 q) t (acc m2 m3 (x1 q t) (x2 q t) (x3 q t) (D12 q t) (D13 q t));
 a1y : is_derive (vy1 q) t (acc m2 m3 (y1 q t) (y2 q t) (y3 q t) (D12 q t) (D13 q t));
 a2x : is_derive (vx2 q) t (acc m1 m3 (x2 q t) (x1 q t) (x3 q t) (D12 q t) (D23 q t));
 a2y : is_derive (vy2 q) t (acc m1 m3 (y2 q t) (y1 q t) (y3 q t) (D12 q t) (D23 q t));
 a3x : is_derive (vx3 q) t (acc m1 m2 (x3 q t) (x1 q t) (x2 q t) (D13 q t) (D23 q t));
 a3y : is_derive (vy3 q) t (acc m1 m2 (y3 q t) (y1 q t) (y2 q t) (D13 q t) (D23 q t)) }.
Definition cinetique m1 m2 m3 q t := (m1*(vx1 q t^2+vy1 q t^2)+m2*(vx2 q t^2+vy2 q t^2)+m3*(vx3 q t^2+vy3 q t^2))/2.
Definition potentiel m1 m2 m3 q t := m1*m2/D12 q t+m1*m3/D13 q t+m2*m3/D23 q t.
Definition energie m1 m2 m3 q t := cinetique m1 m2 m3 q t-potentiel m1 m2 m3 q t.
Definition moment m1 m2 m3 q t := m1*(x1 q t*vy1 q t-y1 q t*vx1 q t)+m2*(x2 q t*vy2 q t-y2 q t*vx2 q t)+m3*(x3 q t*vy3 q t-y3 q t*vx3 q t).
Definition impx m1 m2 m3 q t := m1*vx1 q t+m2*vx2 q t+m3*vx3 q t.
Definition impy m1 m2 m3 q t := m1*vy1 q t+m2*vy2 q t+m3*vy3 q t.

Lemma UD (f:R->R) (x l:R) : is_derive f x l -> Derive (fun y => f y) x = l.
Proof. intro H. exact (is_derive_unique f x l H). Qed.
Lemma d_dist (a b c d a' b' c' d':R->R) t : 0 < dist (a t) (b t) (c t) (d t) -> is_derive a t (a' t) -> is_derive b t (b' t) -> is_derive c t (c' t) -> is_derive d t (d' t) ->
 is_derive (fun t => dist (a t) (b t) (c t) (d t)) t (((a t-c t)*(a' t-c' t)+(b t-d t)*(b' t-d' t))/dist (a t) (b t) (c t) (d t)).
Proof. intros H Ha Hb Hc Hd. unfold dist in *. pose proof (arg _ _ H) as P. set (r := sqrt _) in *.
 auto_derive. { repeat split; try (eexists; eassumption); auto; try (eapply Rlt_le_trans; [exact P|apply Req_le; ring]). }
 rewrite (UD _ _ _ Ha),(UD _ _ _ Hb),(UD _ _ _ Hc),(UD _ _ _ Hd).
 replace (sqrt _) with r by (unfold r; f_equal; ring). field; lra. Qed.
Lemma cst (f:R->R) t0 : (forall t, t0<t -> is_derive f t 0) -> forall a b, t0<a -> t0<b -> f a = f b.
Proof. intros H. assert (K: forall a b, t0<a -> a<b -> f a = f b).
 { intros a b Ha Hb. destruct (MVT_gen f a b (fun _ => 0)) as [c [_ Hc]]. - intros x Hx. rewrite Rmin_left in Hx by lra. apply H; lra.
   - intros x Hx. rewrite Rmin_left in Hx by lra. apply continuity_pt_filterlim. apply (ex_derive_continuous (V:=R_NormedModule)). exists 0. apply H; lra. - lra. }
 intros a b Ha Hb. destruct (Rtotal_order a b) as [L|[->|L]]; auto. symmetry; auto. Qed.
Ltac exun H := lazymatch goal with | |- ex_derive (fun x => x1 _ x) _ => eexists; exact (n1x _ _ _ _ _ H) | |- ex_derive (fun x => y1 _ x) _ => eexists; exact (n1y _ _ _ _ _ H) | |- ex_derive (fun x => x2 _ x) _ => eexists; exact (n2x _ _ _ _ _ H) | |- ex_derive (fun x => y2 _ x) _ => eexists; exact (n2y _ _ _ _ _ H) | |- ex_derive (fun x => x3 _ x) _ => eexists; exact (n3x _ _ _ _ _ H) | |- ex_derive (fun x => y3 _ x) _ => eexists; exact (n3y _ _ _ _ _ H) | |- ex_derive (fun x => vx1 _ x) _ => eexists; exact (a1x _ _ _ _ _ H) | |- ex_derive (fun x => vy1 _ x) _ => eexists; exact (a1y _ _ _ _ _ H) | |- ex_derive (fun x => vx2 _ x) _ => eexists; exact (a2x _ _ _ _ _ H) | |- ex_derive (fun x => vy2 _ x) _ => eexists; exact (a2y _ _ _ _ _ H) | |- ex_derive (fun x => vx3 _ x) _ => eexists; exact (a3x _ _ _ _ _ H) | |- ex_derive (fun x => vy3 _ x) _ => eexists; exact (a3y _ _ _ _ _ H) | |- True => exact I end.
Ltac der H := repeat lazymatch goal with | |- context [Derive (fun x => x1 ?q x) ?t] => rewrite (UD (x1 q) t _ (n1x _ _ _ _ _ H)) | |- context [Derive (fun x => y1 ?q x) ?t] => rewrite (UD (y1 q) t _ (n1y _ _ _ _ _ H)) | |- context [Derive (fun x => x2 ?q x) ?t] => rewrite (UD (x2 q) t _ (n2x _ _ _ _ _ H)) | |- context [Derive (fun x => y2 ?q x) ?t] => rewrite (UD (y2 q) t _ (n2y _ _ _ _ _ H)) | |- context [Derive (fun x => x3 ?q x) ?t] => rewrite (UD (x3 q) t _ (n3x _ _ _ _ _ H)) | |- context [Derive (fun x => y3 ?q x) ?t] => rewrite (UD (y3 q) t _ (n3y _ _ _ _ _ H)) | |- context [Derive (fun x => vx1 ?q x) ?t] => rewrite (UD (vx1 q) t _ (a1x _ _ _ _ _ H)) | |- context [Derive (fun x => vy1 ?q x) ?t] => rewrite (UD (vy1 q) t _ (a1y _ _ _ _ _ H)) | |- context [Derive (fun x => vx2 ?q x) ?t] => rewrite (UD (vx2 q) t _ (a2x _ _ _ _ _ H)) | |- context [Derive (fun x => vy2 ?q x) ?t] => rewrite (UD (vy2 q) t _ (a2y _ _ _ _ _ H)) | |- context [Derive (fun x => vx3 ?q x) ?t] => rewrite (UD (vx3 q) t _ (a3x _ _ _ _ _ H)) | |- context [Derive (fun x => vy3 ?q x) ?t] => rewrite (UD (vy3 q) t _ (a3y _ _ _ _ _ H)) end.
Section Conserv.
Variables m1 m2 m3 t0:R. Variable q:mouvement. Hypotheses (M1:0<m1)(M2:0<m2)(M3:0<m3).
Hypothesis N : forall t, t0<t -> newton m1 m2 m3 q t.
Ltac exd H := repeat split; try exun H.
Lemma c_px a b : t0<a -> t0<b -> impx m1 m2 m3 q a = impx m1 m2 m3 q b.
Proof. apply (cst (impx m1 m2 m3 q)). intros t Ht. pose proof (N t Ht) as H. unfold impx. auto_derive. { exd H. } der H. unfold acc. pose proof (nc12 _ _ _ _ _ H). pose proof (nc13 _ _ _ _ _ H). pose proof (nc23 _ _ _ _ _ H). field. repeat split; lra. Qed.
Lemma c_py a b : t0<a -> t0<b -> impy m1 m2 m3 q a = impy m1 m2 m3 q b.
Proof. apply (cst (impy m1 m2 m3 q)). intros t Ht. pose proof (N t Ht) as H. unfold impy. auto_derive. { exd H. } der H. unfold acc. pose proof (nc12 _ _ _ _ _ H). pose proof (nc13 _ _ _ _ _ H). pose proof (nc23 _ _ _ _ _ H). field. repeat split; lra. Qed.
Lemma c_L a b : t0<a -> t0<b -> moment m1 m2 m3 q a = moment m1 m2 m3 q b.
Proof. apply (cst (moment m1 m2 m3 q)). intros t Ht. pose proof (N t Ht) as H. unfold moment. auto_derive. { exd H. } der H. unfold acc. pose proof (nc12 _ _ _ _ _ H). pose proof (nc13 _ _ _ _ _ H). pose proof (nc23 _ _ _ _ _ H). field. repeat split; lra. Qed.
Lemma dd12 t : t0<t -> is_derive (D12 q) t (((x1 q t-x2 q t)*(vx1 q t-vx2 q t)+(y1 q t-y2 q t)*(vy1 q t-vy2 q t))/D12 q t).
Proof. intro Ht. pose proof (N t Ht) as H. apply d_dist; apply H. Qed.
Lemma dd13 t : t0<t -> is_derive (D13 q) t (((x1 q t-x3 q t)*(vx1 q t-vx3 q t)+(y1 q t-y3 q t)*(vy1 q t-vy3 q t))/D13 q t).
Proof. intro Ht. pose proof (N t Ht) as H. apply d_dist; apply H. Qed.
Lemma dd23 t : t0<t -> is_derive (D23 q) t (((x2 q t-x3 q t)*(vx2 q t-vx3 q t)+(y2 q t-y3 q t)*(vy2 q t-vy3 q t))/D23 q t).
Proof. intro Ht. pose proof (N t Ht) as H. apply d_dist; apply H. Qed.
Lemma d_inv (f:R->R) c n t : f t <> 0 -> is_derive f t (n/f t) -> is_derive (fun t => c/f t) t (-c*n*(/f t)^3).
Proof. intros H D. auto_derive. { repeat split; auto. eexists; eassumption. } rewrite (UD f t _ D). field. auto. Qed.
Lemma acc_i m m' x y z d d' : acc m m' x y z d d' = -m*(x-y)*(/d)^3-m'*(x-z)*(/d')^3.
Proof. unfold acc,Rdiv. rewrite !pow_inv. reflexivity. Qed.
Lemma c_E a b : t0<a -> t0<b -> energie m1 m2 m3 q a = energie m1 m2 m3 q b.
Proof. apply (cst (energie m1 m2 m3 q)). intros t Ht. pose proof (N t Ht) as H. pose proof (nc12 _ _ _ _ _ H) as h1. pose proof (nc13 _ _ _ _ _ H) as h2. pose proof (nc23 _ _ _ _ _ H) as h3.
 pose proof (d_inv _ (m1*m2) _ t (Rgt_not_eq _ _ h1) (dd12 t Ht)) as K1. pose proof (d_inv _ (m1*m3) _ t (Rgt_not_eq _ _ h2) (dd13 t Ht)) as K2. pose proof (d_inv _ (m2*m3) _ t (Rgt_not_eq _ _ h3) (dd23 t Ht)) as K3.
 set (f1 := fun t => m1*m2/D12 q t) in *. set (f2 := fun t => m1*m3/D13 q t) in *. set (f3 := fun t => m2*m3/D23 q t) in *.
 change (is_derive (fun t => (m1*(vx1 q t^2+vy1 q t^2)+m2*(vx2 q t^2+vy2 q t^2)+m3*(vx3 q t^2+vy3 q t^2))/2-(f1 t+f2 t+f3 t)) t 0).
 match type of K1 with is_derive _ _ ?l => change (is_derive f1 t l) in K1 end. match type of K2 with is_derive _ _ ?l => change (is_derive f2 t l) in K2 end. match type of K3 with is_derive _ _ ?l => change (is_derive f3 t l) in K3 end.
 clearbody f1 f2 f3. auto_derive. { repeat split; try exun H.  all: eexists; first [exact K1|exact K2|exact K3]. }
 der H. rewrite (UD _ _ _ K1),(UD _ _ _ K2),(UD _ _ _ K3). rewrite !acc_i.
 generalize (/D12 q t) (/D13 q t) (/D23 q t). intros. field. Qed.
End Conserv.

(* ---- derivee de F le long d'une solution ---- *)
Section Comp.
Variables u1 u2 u3:R.
Lemma d_Pval (rij rik al bt s t:R->R) x drij drik dal dbe ds dt : s x<>0 -> t x<>0 -> is_derive rij x drij -> is_derive rik x drik -> is_derive al x dal -> is_derive bt x dbe -> is_derive s x ds -> is_derive t x dt ->
 is_derive (fun x => Pval (rij x) (rik x) (al x) (bt x) (s x) (t x)) x (dPval (rij x) (rik x) (al x) (bt x) (s x) (t x) drij drik dal dbe ds dt).
Proof. intros S T H1 H2 H3 H4 H5 H6. unfold Pval,dPval. auto_derive. { repeat split; try (eexists; eassumption); try (repeat apply Rmult_integral_contrapositive_currified; auto; lra). }
 rewrite (UD _ _ _ H1),(UD _ _ _ H2),(UD _ _ _ H3),(UD _ _ _ H4),(UD _ _ _ H5),(UD _ _ _ H6). field. auto. Qed.
Lemma d_w (a b c d s:R->R) x a' b' c' d' s' : s x<>0 -> is_derive a x a' -> is_derive b x b' -> is_derive c x c' -> is_derive d x d' -> is_derive s x s' ->
 is_derive (fun x => (a x*b x+c x*d x)/(2*s x)) x (((a'*b x+a x*b'+c'*d x+c x*d')*s x-(a x*b x+c x*d x)*s')/(2*s x^2)).
Proof. intros S H1 H2 H3 H4 H5. auto_derive. { repeat split; try (eexists; eassumption). lra. }
 rewrite (UD _ _ _ H1),(UD _ _ _ H2),(UD _ _ _ H3),(UD _ _ _ H4),(UD _ _ _ H5). field. auto. Qed.
Variables r12 r13 r23 a12 a13 b12 b23 c13 c23:R->R. Variable x:R.
Variables n11 n22 n33 n12 n13 n23:R.
Hypotheses (h1:0<r12 x)(h2:0<r13 x)(h3:0<r23 x)(h4:0<T3 (r12 x) (r13 x) (r23 x)).
Notation D12 := (dr12 u1 u2 (r12 x) (a12 x) (b12 x)). Notation D13 := (dr13 u1 u3 (r13 x) (a13 x) (c13 x)). Notation D23 := (dr23 u2 u3 (r23 x) (b23 x) (c23 x)).
Hypotheses (d1:is_derive r12 x D12)(d2:is_derive r13 x D13)(d3:is_derive r23 x D23)
 (d4:is_derive a12 x (da12 u1 u2 u3 (r12 x) (r13 x) (r23 x) n11 n12))(d5:is_derive a13 x (da13 u1 u2 u3 (r12 x) (r13 x) (r23 x) n11 n13))
 (d6:is_derive b12 x (db12 u1 u2 u3 (r12 x) (r13 x) (r23 x) n22 n12))(d7:is_derive b23 x (db23 u1 u2 u3 (r12 x) (r13 x) (r23 x) n22 n23))
 (d8:is_derive c13 x (dc13 u1 u2 u3 (r12 x) (r13 x) (r23 x) n33 n13))(d9:is_derive c23 x (dc23 u1 u2 u3 (r12 x) (r13 x) (r23 x) n33 n23)).
Notation DS := (dsp u1 u2 u3 (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x)).
Lemma d_sp : is_derive (fun x => sp (r12 x) (r13 x) (r23 x)) x DS.
Proof. unfold sp,dsp. auto_derive. { repeat split; eexists; eassumption. } rewrite (UD _ _ _ d1),(UD _ _ _ d2),(UD _ _ _ d3). field. Qed.
Lemma d_dif f df : is_derive f x df -> is_derive (fun x => sp (r12 x) (r13 x) (r23 x)-f x) x (DS-df).
Proof. intro H. apply (is_derive_minus (V:=R_NormedModule)); auto. apply d_sp. Qed.
Lemma d_Fw (t1 t2 s w1 w2 q:R->R) y e1 e2 es f1 f2 f3 : s y<>0 -> is_derive t1 y e1 -> is_derive t2 y e2 -> is_derive s y es -> is_derive w1 y f1 -> is_derive w2 y f2 -> is_derive q y f3 ->
 is_derive (fun x => Fw (t1 x) (t2 x) (s x) (w1 x) (w2 x) (q x)) y (dFw (t1 y) (t2 y) (s y) (w1 y) (w2 y) (q y) e1 e2 es f1 f2 f3).
Proof. intros S H1 H2 H3 H4 H5 H6. unfold Fw at 1. auto_derive. { repeat split; try (eexists; eassumption). repeat apply Rmult_integral_contrapositive_currified; auto; lra. }
 rewrite (UD _ _ _ H1),(UD _ _ _ H2),(UD _ _ _ H3),(UD _ _ _ H4),(UD _ _ _ H5),(UD _ _ _ H6). unfold dFw,dNw,Fw. field. auto. Qed.
Lemma d_FV : is_derive (fun x => FV (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x)) x
  (dFV u1 u2 u3 (r12 x) (r13 x) (r23 x) (a12 x) (a13 x) (b12 x) (b23 x) (c13 x) (c23 x) n11 n22 n33 n12 n13 n23).
Proof. assert (hs: sp (r12 x) (r13 x) (r23 x) <> 0) by (unfold sp; lra). unfold FV,dFV.
 apply (d_Fw (fun x => T1 (r12 x) (r13 x) (r23 x)) (fun x => T2 (r12 x) (r13 x) (r23 x)) (fun x => sp (r12 x) (r13 x) (r23 x)) (fun x => wA (r12 x) (r13 x) (r23 x) (a12 x) (a13 x)) (fun x => wB (r12 x) (r13 x) (r23 x) (b12 x) (b23 x)) (fun x => Q3 (r12 x) (r13 x) (r23 x) (c13 x) (c23 x))); auto.
 - unfold T1. now apply d_dif. - unfold T2. now apply d_dif. - apply d_sp.
 - unfold wA,dwA. apply (d_w r13 a12 r12 a13 (fun x => sp (r12 x) (r13 x) (r23 x))); auto. apply d_sp.
 - unfold wB,dwB. apply (d_w r23 b12 r12 b23 (fun x => sp (r12 x) (r13 x) (r23 x))); auto. apply d_sp.
 - unfold Q3,dQ3. apply (d_Pval r13 r23 c13 c23 (fun x => sp (r12 x) (r13 x) (r23 x)) (fun x => T3 (r12 x) (r13 x) (r23 x))); auto; try lra. apply d_sp. unfold T3. now apply d_dif. Qed.
End Comp.
Lemma f1i m m' r : 0<m -> 0<m' -> 0<r -> -1/(/m*/m'*r) = -(m*m'*/r). Proof. intros; field; repeat split; lra. Qed.
Lemma f2i m m' r n : 0<m -> 0<m' -> 0<r -> n/(/m*/m'*r^3) = n*m*m'*(/r)^3. Proof. intros; field; repeat split; lra. Qed.
Lemma f4i m m' r d : 0<m -> 0<m' -> 0<r -> r^2=d -> -1/(/m*/m'*r) = -(m*m'*(d*(/r)^3)). Proof. intros ? ? ? <-; field; repeat split; lra. Qed.
Lemma f5i m m' r d : 0<m -> 0<m' -> 0<r -> r^2=d -> 1/(/m*/m'*r) = m*m'*(d*(/r)^3). Proof. intros ? ? ? <-; field; repeat split; lra. Qed.
Lemma f3i r d : 0<r -> r^2 = d -> /r = d*(/r)^3. Proof. intros H <-; field; lra. Qed.
Section Sol.
Variables m1 m2 m3 t0:R. Variable q:mouvement. Hypotheses (M1:0<m1)(M2:0<m2)(M3:0<m3).
Hypothesis N : forall t, t0<t -> newton m1 m2 m3 q t.
Hypotheses (Px : forall t, t0<t -> impx m1 m2 m3 q t = 0) (Py : forall t, t0<t -> impy m1 m2 m3 q t = 0).
Definition es t := E (x1 q t-x2 q t) (y1 q t-y2 q t) (x1 q t-x3 q t) (y1 q t-y3 q t) (m1*vx1 q t) (m1*vy1 q t) (m2*vx2 q t) (m2*vy2 q t).
Lemma e23 t : R23 (es t) = D23 q t. Proof. unfold R23,D23,dist,gx,gy; simpl. f_equal. ring. Qed.
Lemma e_rx t : t0<t -> rx (es t) = m3*vx3 q t. Proof. intro H. pose proof (Px t H) as K. unfold impx in K. unfold rx; simpl. lra. Qed.
Lemma e_ry t : t0<t -> ry (es t) = m3*vy3 q t. Proof. intro H. pose proof (Py t H) as K. unfold impy in K. unfold ry; simpl. lra. Qed.
Definition vF := fun t => FV (R12 (es t)) (R13 (es t)) (R23 (es t)) (va12 (es t)) (va13 (es t)) (vb12 (es t)) (vb23 (es t)) (vc13 (es t)) (vc23 (es t)).
Definition sp_ t := (D12 q t+D13 q t+D23 q t)/2.
Ltac ex H := auto_derive; [repeat split; exun H| der H].
Ltac fin v d := match goal with H: newton _ _ _ _ ?t, k12:_=_, k22:_=_, k32:_=_, J12:-1/(/m1*/m2*_)=_, J13:-1/(/m1*/m3*_)=_, J23:-1/(/m2*/m3*_)=_, I12:1/(/m1*/m2*_)=_, I13:1/(/m1*/m3*_)=_, I23:1/(/m2*/m3*_)=_, X:rx _=_, Y:ry _=_, W1:vx3 _ _=_, W2:vy3 _ _=_ |- _ =>
   unfold d; rewrite e23; change (R12 (es t)) with (D12 q t); change (R13 (es t)) with (D13 q t); rewrite ?k12,?k22,?k32; rewrite ?J12,?J13,?J23,?I12,?I13,?I23; rewrite ?f2i by assumption;
   unfold v11,v22,v33,v12,v13,v23; rewrite ?X,?Y; clear X Y; unfold v,rx,ry,gx,gy; cbn [es ax ay bx by_ px py qx qy];
   ex H; rewrite ?acc_i; rewrite ?W1,?W2; generalize (/D12 q t) (/D13 q t) (/D23 q t); intros; clear -M1 M2 M3; field; repeat split; lra end.
Lemma dvF t : t0<t -> 0<T3 (R12 (es t)) (R13 (es t)) (R23 (es t)) ->
 is_derive vF t (dFV (/m1) (/m2) (/m3) (R12 (es t)) (R13 (es t)) (R23 (es t)) (va12 (es t)) (va13 (es t)) (vb12 (es t)) (vb23 (es t)) (vc13 (es t)) (vc23 (es t)) (v11 (es t)) (v22 (es t)) (v33 (es t)) (v12 (es t)) (v13 (es t)) (v23 (es t))).
Proof. intros Ht H1. pose proof (N t Ht) as H. pose proof (nc12 _ _ _ _ _ H) as c12. pose proof (nc13 _ _ _ _ _ H) as c13. pose proof (nc23 _ _ _ _ _ H) as c23.
 assert (I1: 0</m1) by (now apply Rinv_0_lt_compat). assert (I2: 0</m2) by (now apply Rinv_0_lt_compat). assert (I3: 0</m3) by (now apply Rinv_0_lt_compat).
 pose proof (e_rx t Ht) as X. pose proof (e_ry t Ht) as Y. pose proof (Px t Ht) as X0. pose proof (Py t Ht) as Y0. unfold impx in X0. unfold impy in Y0.
 assert (W1: vx3 q t = -(m1*vx1 q t+m2*vx2 q t)/m3) by (field_simplify_eq; lra). assert (W2: vy3 q t = -(m1*vy1 q t+m2*vy2 q t)/m3) by (field_simplify_eq; lra).
 assert (s12: D12 q t^2 = (x1 q t-x2 q t)^2+(y1 q t-y2 q t)^2) by (unfold D12,dist; apply pow2_sqrt; apply Rlt_le,arg,c12).
 assert (s13: D13 q t^2 = (x1 q t-x3 q t)^2+(y1 q t-y3 q t)^2) by (unfold D13,dist; apply pow2_sqrt; apply Rlt_le,arg,c13).
 assert (s23: D23 q t^2 = (x2 q t-x3 q t)^2+(y2 q t-y3 q t)^2) by (unfold D23,dist; apply pow2_sqrt; apply Rlt_le,arg,c23).
 assert (dr: forall (r:R->R) (r':R) (f:R->R), (forall t, f t = r t) -> is_derive r t r' -> is_derive f t r') by (intros r r' f Hf Hr; apply (is_derive_ext (V:=R_NormedModule) r); auto).
 assert (k12: k1 (D12 q t) (D13 q t) (D23 q t) = (x1 q t-x2 q t)*(x1 q t-x3 q t)+(y1 q t-y2 q t)*(y1 q t-y3 q t)) by (unfold k1; rewrite s12,s13,s23; field).
 assert (k22: k2 (D12 q t) (D13 q t) (D23 q t) = -((x1 q t-x2 q t)*(x2 q t-x3 q t)+(y1 q t-y2 q t)*(y2 q t-y3 q t))) by (unfold k2; rewrite s12,s13,s23; field).
 assert (k32: kk3 (D12 q t) (D13 q t) (D23 q t) = (x1 q t-x3 q t)*(x2 q t-x3 q t)+(y1 q t-y3 q t)*(y2 q t-y3 q t)) by (unfold kk3; rewrite s12,s13,s23; field).
 pose proof (f4i _ _ _ _ M1 M2 c12 s12) as J12. pose proof (f4i _ _ _ _ M1 M3 c13 s13) as J13. pose proof (f4i _ _ _ _ M2 M3 c23 s23) as J23. pose proof (f5i _ _ _ _ M1 M2 c12 s12) as I12. pose proof (f5i _ _ _ _ M1 M3 c13 s13) as I13. pose proof (f5i _ _ _ _ M2 M3 c23 s23) as I23.
 assert (G0: forall t, t0<t -> True) by auto.
 apply (d_FV (/m1) (/m2) (/m3) (fun t => R12 (es t)) (fun t => R13 (es t)) (fun t => R23 (es t)) (fun t => va12 (es t)) (fun t => va13 (es t)) (fun t => vb12 (es t)) (fun t => vb23 (es t)) (fun t => vc13 (es t)) (fun t => vc23 (es t))); auto.
 - rewrite e23; auto.
 - replace (dr12 _ _ _ _ _) with (((x1 q t-x2 q t)*(vx1 q t-vx2 q t)+(y1 q t-y2 q t)*(vy1 q t-vy2 q t))/D12 q t). apply (dd12 m1 m2 m3 t0 q N t Ht).
   unfold dr12,va12,vb12; simpl. change (R12 (es t)) with (D12 q t). field. repeat split; lra.
 - replace (dr13 _ _ _ _ _) with (((x1 q t-x3 q t)*(vx1 q t-vx3 q t)+(y1 q t-y3 q t)*(vy1 q t-vy3 q t))/D13 q t). apply (dd13 m1 m2 m3 t0 q N t Ht).
   unfold dr13,va13,vc13. rewrite X,Y; simpl. change (R13 (es t)) with (D13 q t). field. repeat split; lra.
 - apply (dr (D23 q)). apply e23. replace (dr23 _ _ _ _ _) with (((x2 q t-x3 q t)*(vx2 q t-vx3 q t)+(y2 q t-y3 q t)*(vy2 q t-vy3 q t))/D23 q t). apply (dd23 m1 m2 m3 t0 q N t Ht).
   unfold dr23,vb23,vc23. rewrite X,Y,e23; unfold gx,gy; simpl. field. repeat split; lra.
 - fin va12 da12.
 - fin va13 da13.
 - fin vb12 db12.
 - fin vb23 db23.
 - fin vc13 dc13.
 - fin vc23 dc23.
Qed.
End Sol.
