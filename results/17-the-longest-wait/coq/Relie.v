(* Du mouvement de Newton de l'enonce aux variables de la preuve *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Champ Flot Bloc4 Lien2 Lien4 Trois Aire Mono Ricc Croit Nouv Dyn1 Dyn2 Dyn6 Colle Bouts Borne Attente Libre Fort. Require Statement8. Import ListNotations. Open Scope R_scope.
Definition fr (m:Statement8.motion) : mouvement := Mv (Statement8.x m) (Statement8.y m) (Statement8.vx m) (Statement8.vy m).
Section R.
Variables (m:Statement8.motion)(A B h:R). Hypotheses (h0:0<h)(H:Statement8.no_spin m A B h).
Lemma rel_Mv7 a b : A<a -> b<B -> Mv7 (Yn (fr m)) h a b.
Proof. destruct H as [N [s [Hs [[PU PV] [L E]]]]]. change (newton (fr m) A B) in N. intros Ha Hb.
 assert (D: forall t, A<t<B -> forall i, (i<11)%nat -> is_derive (fun t => Yn (fr m) t i) t (Gn 1 (Yn (fr m) t) i)) by (intros t Ht i Hi; now apply (lib_Y (fr m) A B s N Hs PU PV)).
 set (y := Yn (fr m)) in *. cbn in PU,PV.
 assert (e23: 0<ecart (fr m) 2 3 s) by (apply (ecp (fr m) A B N); auto using Lien4.c2,Lien4.c3). assert (e13: 0<ecart (fr m) 1 3 s) by (apply (ecp (fr m) A B N); auto using Lien4.c1,Lien4.c3). assert (e12: 0<ecart (fr m) 1 2 s) by (apply (ecp (fr m) A B N); auto using Lien4.c1,Lien4.c2).
 assert (U1: Statement8.vx m 1%nat s = -(Statement8.vx m 2%nat s+Statement8.vx m 3%nat s)) by lra. assert (V1: Statement8.vy m 1%nat s = -(Statement8.vy m 2%nat s+Statement8.vy m 3%nat s)) by lra.
 assert (J0: J3y (y s) = 0). { unfold Statement8.angular_momentum in L. rewrite U1,V1 in L. unfold J3y,vp,vq,vr,vs,y. cbn [Yn fr X Y U V]. match type of L with ?l = 0 => transitivity (3*l); [ring|rewrite L; ring] end. }
 assert (E0: T6y (y s) = 6*(Uy (y s)-h)). { unfold Statement8.energy in E. rewrite U1,V1 in E. change (Statement8.dist m 1 2 s) with (ecart (fr m) 1 2 s) in E. change (Statement8.dist m 1 3 s) with (ecart (fr m) 1 3 s) in E. change (Statement8.dist m 2 3 s) with (ecart (fr m) 2 3 s) in E. unfold T6y,Uy,vp,vq,vr,vs,y. cbn [Yn fr X Y U V]. unfold Rdiv in E. rewrite !Rmult_1_l in E. fold (fr m). lra. }
 intros t Ht. split. apply D. lra. split. apply (cotesN (fr m) A B N). lra. split.
 - rewrite <- J0. apply (cste (fun t => J3y (y t)) A B); auto; try lra. intros u Hu. apply dJ3. now apply D.
 - assert (Q: T6y (y t)/6-Uy (y t) = T6y (y s)/6-Uy (y s)). { apply (cste (fun t => T6y (y t)/6-Uy (y t)) A B); auto; try lra. intros u Hu. apply dE. now apply D. } lra. Qed.
Lemma rel_D t : Statement8.aligned m t <-> Dy (Yn (fr m) t) = 0. Proof. exact (aligne_D (fr m) t). Qed.
Definition omh := sqrt (h/2).
Lemma om0 : 0<omh. Proof. apply sqrt_lt_R0. lra. Qed.
Lemma om2 : omh*omh = h/2. Proof. apply sqrt_sqrt. lra. Qed.
Lemma w0 : 0<Statement8.wait h. Proof. unfold Statement8.wait. pose proof PI_RGT_0. assert (0<sqrt 2) by (apply sqrt_lt_R0; lra). assert (0<sqrt h) by now apply sqrt_lt_R0. apply Rdiv_lt_0_compat. lra. repeat apply Rmult_lt_0_compat; auto. Qed.
Lemma cw : c3 omh*Statement8.wait h = 3/4*PI.
Proof. unfold c3. rewrite om2. unfold omh. rewrite (sqrt_div h 2) by lra. unfold Statement8.wait. assert (s2: 0<sqrt 2) by (apply sqrt_lt_R0; lra). assert (sh: 0<sqrt h) by now apply sqrt_lt_R0. assert (S: sqrt 2*sqrt 2 = 2) by (apply sqrt_sqrt; lra).
 transitivity (3*PI/(2*(sqrt 2*sqrt 2))). field. split; lra. rewrite S. field. Qed.
Lemma court d : c3 omh*d<3/4*PI -> d<Statement8.wait h. Proof. intro K. rewrite <- cw in K. now apply Rmult_lt_reg_l in K; [|apply c3p; exact om0]. Qed.
Lemma court2 d : c3 omh*d<3/8*PI -> d<Statement8.wait h/2. Proof. intro K. assert (c3 omh*(2*d)<3/4*PI) by lra. apply court in H0. lra. Qed.
Theorem wait_closed a b : A<a -> a<=b -> b<B -> (forall t, a<=t<=b -> ~Statement8.aligned m t) -> b-a<Statement8.wait h.
Proof. intros Ha ab Hb Z. apply court. apply (fort (Yn (fr m)) h a b omh om0 om2 (rel_Mv7 a b Ha Hb) a b); try lra. intros t Ht K. apply (Z t Ht). now apply rel_D. Qed.
Theorem wait_strict a b : A<a -> a<b -> b<B -> Statement8.aligned m a -> Statement8.aligned m b -> (forall t, a<t<b -> ~Statement8.aligned m t) -> b-a<Statement8.wait h.
Proof. intros Ha ab Hb Za Zb Z. apply court. apply (attente (Yn (fr m)) h a b omh h0 om0 om2 (rel_Mv7 a b Ha Hb) ab). now apply rel_D. now apply rel_D. intros t Ht K. apply (Z t Ht). now apply rel_D. Qed.
Lemma repos t : Statement8.at_rest m t -> bT (Yn (fr m)) t = 0 /\ zT (Yn (fr m)) t = 0.
Proof. intro R. destruct (R 2%nat ltac:(right; left; auto)) as [u2 v2]. destruct (R 3%nat ltac:(right; right; auto)) as [u3 v3]. assert (vp (Yn (fr m) t) = 0 /\ vq (Yn (fr m) t) = 0 /\ vr (Yn (fr m) t) = 0 /\ vs (Yn (fr m) t) = 0) as [e1 [e2 [e3 e4]]].
 { unfold vp,vq,vr,vs. cbn [Yn fr X Y U V]. rewrite u2,v2,u3,v3. repeat split; ring. }
 assert (W: W1y (Yn (fr m) t) = 0) by (unfold W1y; rewrite e1,e2,e3,e4; ring). assert (D: D1y (Yn (fr m) t) = 0) by (unfold D1y; rewrite e1,e2,e3,e4; ring). unfold zT,bT. rewrite W,D. split; unfold Rdiv; ring. Qed.
Theorem wait_rest a b : A<a -> a<=b -> b<B -> Statement8.at_rest m a -> (forall t, a<=t<=b -> ~Statement8.aligned m t) -> b-a<Statement8.wait h/2.
Proof. intros Ha ab Hb R Z. destruct (repos a R) as [Rb Rz]. apply court2. apply (fort_arret (Yn (fr m)) h a b omh om0 om2 (rel_Mv7 a b Ha Hb) a b); try lra; auto. intros t Ht K. apply (Z t Ht). now apply rel_D. Qed.
End R.
