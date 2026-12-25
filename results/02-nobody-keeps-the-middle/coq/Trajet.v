(* Solutions des equations de Newton ; F decroit le long du mouvement. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot.
Require Import Mecanique Forme Etat Limite.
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
