(* In English: an escape criterion. If at some instant body 2 is far enough to the right of the pair (1,3), fast enough, and the pair is tight and turning,
   then the solution exists for ever after, the pair stays tight, body 2 goes away at least at speed 11/10 and is never in the middle again. *)
(* L'ejection : si a un instant le corps 2 est assez loin a droite du couple (1,3), assez rapide, et le couple serre et en rotation, alors la suite existe pour toujours et le corps 2 s'en va. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Forme6 Unic6.
Open Scope R_scope.
(* ---- outils ---- *)
Lemma ind_reelle (P:R->Prop) T : (forall t, {P t}+{~P t}) -> P 0 -> (forall t, 0<=t<T -> P t -> exists d, 0<d /\ forall s, t<s<t+d -> P s) ->
 (forall t, 0<t<T -> (forall s, 0<=s<t -> P s) -> P t) -> forall t, 0<=t<T -> P t.
Proof. intros De P0 Ou Fe t1 Ht1. destruct (De t1) as [|N]; auto. exfalso. set (E := fun t => 0<=t<=t1 /\ forall s, 0<=s<=t -> P s).
 assert (B: bound E) by (exists t1; intros x [Hx _]; lra). assert (NE: exists x, E x). { exists 0. split. lra. intros s Hs. now replace s with 0 by lra. }
 destruct (completeness E B NE) as [m [U L]]. assert (m0: 0<=m). { apply U. split. lra. intros s Hs. now replace s with 0 by lra. } assert (m1: m<=t1) by (apply L; intros x [Hx _]; lra).
 assert (Q: forall s, 0<=s<m -> P s). { intros s Hs. destruct (De s) as [|n]; auto. exfalso. assert (m<=s); [|lra]. apply L. intros x [Hx Px]. destruct (Rle_dec x s); auto. exfalso. apply n,Px. lra. }
 assert (Pm: P m). { destruct (Req_dec m 0) as [->|n]; auto. apply Fe; auto. lra. } destruct (Req_dec m t1) as [e|n]. apply N. now rewrite <- e.
 destruct (Ou m ltac:(lra) Pm) as [d [d0 Hd]]. set (e := Rmin (d/2) (t1-m)). assert (e0: 0<e /\ e<=d/2 /\ e<=t1-m) by (unfold e; split; [apply Rmin_pos; lra|split; [apply Rmin_l|apply Rmin_r]]).
 assert (m+e<=m); [|lra]. apply U. split. lra. intros s Hs. destruct (Rlt_dec s m) as [a|a]. apply Q. lra. destruct (Req_dec s m) as [->|b]; auto. apply Hd. lra. Qed.
Lemma cont_ouv (h:R->R) t c : continuous h t -> c<h t -> exists d, 0<d /\ forall s, Rabs (s-t)<d -> c<h s.
Proof. intros C H. destruct (proj1 (filterlim_locally h (h t)) C (mkposreal (h t-c) ltac:(lra))) as [d Hd]. exists d. split. apply cond_pos. intros s Hs. specialize (Hd s Hs). change (Rabs (h s-h t)<h t-c) in Hd. apply Rabs_lt_between in Hd. lra. Qed.
Lemma cont_ferme (h:R->R) t c : 0<t -> continuous h t -> (forall s, 0<=s<t -> c<=h s) -> c<=h t.
Proof. intros t0 C H. destruct (Rle_dec c (h t)) as [|n]; auto. exfalso. destruct (cont_ouv (fun s => -h s) t (-c)) as [d [d0 Hd]]. apply (continuous_opp h). exact C. lra.
 set (s := Rmax 0 (t-d/2)). assert (Hs: 0<=s<t /\ t-d/2<=s) by (unfold s; split; [split; [apply Rmax_l|apply Rmax_lub_lt; lra]|apply Rmax_r]). pose proof (H s ltac:(lra)). specialize (Hd s). rewrite Rabs_left in Hd by lra. specialize (Hd ltac:(lra)). lra. Qed.
Lemma croit (h dh:R->R) a b : a<=b -> (forall t, a<=t<=b -> is_derive h t (dh t)) -> (forall t, a<t<b -> 0<=dh t) -> h a<=h b.
Proof. intros ab D N. destruct (Req_dec a b) as [->|n]. lra. destruct (MVT_cor2 h dh a b ltac:(lra)) as [c [E Hc]]. { intros c Hc. apply is_derive_Reals. now apply D. } specialize (N c Hc). assert (0<=dh c*(b-a)) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma der_moy (g1 g2:R->R) t l1 l2 c : is_derive g1 t l1 -> is_derive g2 t l2 -> is_derive (fun t => (g1 t+g2 t)/2-c) t ((l1+l2)/2).
Proof. intros H1 H2. auto_derive. split; [now exists l1|split; [now exists l2|auto]]. rewrite (UD g1 t l1 H1),(UD g2 t l2 H2). field. Qed.
Lemma der_prod2 (a b c e:R->R) t a' b' c' e' : is_derive a t a' -> is_derive b t b' -> is_derive c t c' -> is_derive e t e' -> is_derive (fun t => a t*b t-c t*e t) t (a'*b t+a t*b'-(c'*e t+c t*e')).
Proof. intros H1 H2 H3 H4. auto_derive. repeat split; try (eexists; eassumption). rewrite (UD a t a' H1),(UD b t b' H2),(UD c t c' H3),(UD e t e' H4). ring. Qed.
(* ---- existence locale a pas uniforme ---- *)
Definition Ma (y:etat) : etat := fun p c => match c with CX|CY => 2*/y p CG | CU|CV => 11 | CG => 2*y p CG end.
Definition h1 := 1/100000.
Lemma bon_xg y p : bon y -> 0<y p CG /\ Rabs (y p CX)<=/y p CG /\ Rabs (y p CY)<=/y p CG.
Proof. intros [H _]. destruct (H p) as [g0 E]. assert (K: forall x z, y p CG^2*(x^2+z^2) = 1 -> Rabs x<=/y p CG).
 { intros x z Q. apply Rmult_le_reg_l with (y p CG); auto. rewrite Rinv_r by lra. rewrite <- (Rabs_right (y p CG)) by lra. rewrite <- Rabs_mult. apply Rabs_le. pose proof (pow2_ge_0 (y p CG*z)). split; nra. }
 split; auto. split. now apply (K _ (y p CY)). apply (K _ (y p CX)). rewrite <- E. ring. Qed.
Lemma crs p : Rabs (cr 1 p A3)+Rabs (cr 1 p A2)+Rabs (cr 1 p A1) = 8 /\ 0<=Rabs (cr 1 p A3)<=4 /\ 0<=Rabs (cr 1 p A2)<=4 /\ 0<=Rabs (cr 1 p A1)<=4.
Proof. destruct p; unfold cr; unfold Rabs; repeat destruct (Rcase_abs _); lra. Qed.
Lemma majo_loc y : bon y -> (forall p, y p CG<=12) -> (forall p, Rabs (y p CU)<=10 /\ Rabs (y p CV)<=10) -> majo 1 h1 y (Ma y).
Proof. intros By G W. assert (g0: forall p, 0<y p CG) by (intro p; now apply bon_xg). assert (i0: forall p, 0</y p CG) by (intro; now apply Rinv_0_lt_compat).
 assert (ig: forall p, 1/12<=/y p CG). { intro p. apply Rmult_le_reg_l with (y p CG); auto. rewrite Rinv_r by (specialize (g0 p); lra). specialize (G p). lra. }
 assert (pg: forall p, (2*/y p CG)*(2*y p CG)^3 = 16*(y p CG)^2) by (intro p; field; specialize (g0 p); lra).
 assert (g2: forall p, 0<=16*(y p CG)^2<=16*144). { intro p. specialize (g0 p). specialize (G p). split. pose proof (pow2_ge_0 (y p CG)). lra. apply Rmult_le_compat_l. lra. simpl. nra. }
 assert (S: forall p, 0<=sg (fun q => Rabs (cr 1 p q)*((2*/y q CG)*(2*y q CG)^3))/2<=4*(16*144)).
 { intro p. unfold sg. rewrite !pg. destruct (crs p) as [s0 [c3 [c2 c1]]]. pose proof (g2 A3) as a3. pose proof (g2 A2) as a2. pose proof (g2 A1) as a1. set (e3 := 16*(y A3 CG)^2) in *. set (e2 := 16*(y A2 CG)^2) in *. set (e1 := 16*(y A1 CG)^2) in *. set (k3 := Rabs (cr 1 p A3)) in *. set (k2 := Rabs (cr 1 p A2)) in *. set (k1 := Rabs (cr 1 p A1)) in *.
   assert (P: forall k e, 0<=k<=4 -> 0<=e<=16*144 -> 0<=k*e<=k*(16*144)) by (intros k e Hk He; split; [apply Rmult_le_pos; lra|apply Rmult_le_compat_l; lra]). pose proof (P k3 e3 c3 a3). pose proof (P k2 e2 c2 a2). pose proof (P k1 e1 c1 a1). lra. }
 unfold majo, h1. split; [|split; [|split; [|split; [|split]]]].
 - intros p c. specialize (g0 p). specialize (i0 p). destruct c; unfold Ma; lra.
 - intro p. destruct (bon_xg y p By) as [_ [a _]]. specialize (ig p). unfold Ma. lra.
 - intro p. destruct (bon_xg y p By) as [_ [_ a]]. specialize (ig p). unfold Ma. lra.
 - intro p. destruct (W p) as [a _]. specialize (S p). unfold Ma. lra.
 - intro p. destruct (W p) as [_ a]. specialize (S p). unfold Ma. lra.
 - intro p. specialize (g0 p). specialize (G p). unfold Ma. rewrite Rabs_right by lra. replace ((2*/y p CG*11+2*/y p CG*11)*(2*y p CG)^3) with (22*((2*/y p CG)*(2*y p CG)^3)) by ring. rewrite pg. simpl. nra. Qed.
Lemma loc y : bon y -> (forall p, y p CG<=12) -> (forall p, Rabs (y p CU)<=10 /\ Rabs (y p CV)<=10) -> exists f, sol 1 f (-h1) h1 /\ f 0 = y.
Proof. intros By G W. pose proof (majo_loc y By G W) as M. assert (h0: 0<h1) by (unfold h1; lra). assert (Hg: forall p, Ma y p CG<=2*y p CG) by (intro; unfold Ma; lra).
 exists (fun t => Y 1 h1 y (t/h1)). split. eapply sol_inc; [| |exact (sol_Y 1 h1 y (Ma y) h0 M By Hg)]; lra. replace (0/h1) with 0 by (field; lra). apply (Y0 1 h1 y). Qed.
(* ---- les grandeurs de l'ejection ---- *)
Definition st (y:etat) := (y A1 CX+y A2 CX)/2-1/2.
Definition vt (y:etat) := (y A1 CU+y A2 CU)/2.
Definition tt (y:etat) := y A3 CY*y A3 CU-y A3 CX*y A3 CV.
Definition acc (y:etat) := 3/2*(y A1 CX*y A1 CG^3+y A2 CX*y A2 CG^3).
Definition crit (y:etat) := bon y /\ ene y = -1 /\ 6<=st y /\ 0<vt y /\ 121/100+6*/st y<=vt y^2 /\ 1<y A3 CG /\ 7/10<=tt y.
Lemma pres y : bon y -> 1<=y A3 CG -> Rabs (y A3 CX)<=1 /\ Rabs (y A3 CY)<=1.
Proof. intros B H. destruct (bon_xg y A3 B) as [g0 [a b]]. assert (/y A3 CG<=1) by (rewrite <- Rinv_1; apply Rinv_le_contravar; lra). lra. Qed.
Lemma un_loin g x z S : 0<g -> g^2*(x^2+z^2) = 1 -> 0<S -> S<=x -> g<=/S /\ 0<=x*g^3<=/S^2.
Proof. intros g0 E S0 L. assert (a: g*x<=1). { pose proof (pow2_ge_0 (g*z)). assert (0<g*x) by (apply Rmult_lt_0_compat; lra). nra. } assert (b: g*S<=1) by (assert (g*S<=g*x) by (apply Rmult_le_compat_l; lra); lra).
 assert (c: g<=/S) by (apply Rmult_le_reg_r with S; auto; rewrite Rinv_l by lra; lra). split; auto. assert (iS: 0</S) by now apply Rinv_0_lt_compat. split.
 - apply Rmult_le_pos. lra. apply pow_le. lra. - replace (x*g^3) with ((g*x)*(g*g)) by ring. replace (/S^2) with (1*(/S*/S)) by (field; lra). apply Rmult_le_compat; try nra. Qed.
Lemma loin2 y : bon y -> 1<=y A3 CG -> 0<st y -> st y<=y A1 CX /\ st y<=y A2 CX /\ y A1 CG<=/st y /\ y A2 CG<=/st y /\ 0<=acc y<=3*/(st y)^2.
Proof. intros B H S0. destruct (pres y B H) as [px _]. apply Rabs_le_between in px. pose proof B as [G [hx _]]. assert (a1: st y<=y A1 CX) by (unfold st; lra). assert (a2: st y<=y A2 CX) by (unfold st; lra).
 destruct (G A1) as [g1 e1]. destruct (G A2) as [g2 e2]. destruct (un_loin _ _ _ _ g1 e1 S0 a1) as [b1 c1]. destruct (un_loin _ _ _ _ g2 e2 S0 a2) as [b2 c2]. repeat split; auto; unfold acc; lra. Qed.
Lemma ener y : bon y -> ene y = -1 -> 1+vt y^2/3<=y A3 CG+y A1 CG+y A2 CG.
Proof. intros B E. unfold ene in E. unfold vt. pose proof (pow2_ge_0 (y A1 CU-y A2 CU)). pose proof (pow2_ge_0 (y A1 CV)). pose proof (pow2_ge_0 (y A2 CV)). pose proof (pow2_ge_0 (y A3 CU)). pose proof (pow2_ge_0 (y A3 CV)). nra. Qed.
(* ---- le long d'une solution ---- *)
Section Ap.
Variables (f:R->etat)(d T:R). Hypotheses (d0:0<d)(T0:0<T)(Sf:sol 1 f (-d) T)(Cr:crit (f 0)).
Lemma Bf t : 0<=t<T -> bon (f t). Proof. intro H. apply Sf. lra. Qed.
Lemma Df t p c : 0<=t<T -> is_derive (fun t => f t p c) t (champ 1 (f t) p c). Proof. intro H. apply Sf. lra. Qed.
Lemma Cf t p c : 0<=t<T -> continuous (fun t => f t p c) t. Proof. intro H. apply (ex_derive_continuous (fun t => f t p c)). eexists. now apply Df. Qed.
Lemma Ef t : 0<=t<T -> ene (f t) = -1. Proof. intro H. destruct (cons f (-d) T Sf t 0 ltac:(lra) ltac:(lra)) as [_ ->]. apply Cr. Qed.
Lemma d_st t : 0<=t<T -> is_derive (fun t => st (f t)) t (vt (f t)).
Proof. intro H. exact (der_moy (fun t => f t A1 CX) (fun t => f t A2 CX) t _ _ (1/2) (Df t A1 CX H) (Df t A2 CX H)). Qed.
Lemma d_vt t : 0<=t<T -> is_derive (fun t => vt (f t)) t (-acc (f t)).
Proof. intro H. unfold vt. apply (is_derive_ext (fun t => (f t A1 CU+f t A2 CU)/2-0)). intro u. simpl. ring. evar_last. exact (der_moy (fun t => f t A1 CU) (fun t => f t A2 CU) t _ _ 0 (Df t A1 CU H) (Df t A2 CU H)). unfold acc,champ,sg,cr. field. Qed.
Lemma c_st t : 0<=t<T -> continuous (fun t => st (f t)) t. Proof. intro H. apply (ex_derive_continuous (fun t => st (f t))). eexists. now apply d_st. Qed.
Lemma c_vt t : 0<=t<T -> continuous (fun t => vt (f t)) t. Proof. intro H. apply (ex_derive_continuous (fun t => vt (f t))). eexists. now apply d_vt. Qed.
Definition HH (y:etat) := vt y^2-6*/st y.
Lemma d_HH t : 0<=t<T -> st (f t)<>0 -> is_derive (fun t => HH (f t)) t (2*vt (f t)*(3*/(st (f t))^2-acc (f t))).
Proof. intros H N. unfold HH. evar_last. apply (is_derive_minus (fun t => vt (f t)^2) (fun t => 6*/st (f t))). apply (is_derive_pow (fun t => vt (f t)) 2 t _ (d_vt t H)). apply (is_derive_scal (fun t => /st (f t)) t 6). apply (is_derive_inv (fun t => st (f t)) t _ (d_st t H) N).
 unfold minus,plus,opp; simpl. field. exact N. Qed.
(* tant que le couple reste serre et que le corps 2 s'eloigne, il garde sa vitesse *)
Lemma mieux t : 0<=t<T -> (forall s, 0<=s<t -> 1<f s A3 CG /\ 0<vt (f s)) -> 1<=f t A3 CG /\ 11/10<=vt (f t) /\ st (f 0)+11/10*t<=st (f t).
Proof. intros Ht H. destruct Cr as [B0 [E0 [S6 [v0 [K0 [g0 _]]]]]]. destruct (Req_dec t 0) as [->|n0]. split. lra. split; [|lra]. assert (0</st (f 0)) by (apply Rinv_0_lt_compat; lra). nra.
 assert (Sx: forall s, 0<=s<=t -> 6<=st (f s)). { intros s Hs. eapply Rle_trans; [exact S6|]. apply (croit (fun s => st (f s)) (fun s => vt (f s)) 0 s); try lra. intros u Hu. apply d_st. lra. intros u Hu. apply Rlt_le,H. lra. }
 assert (Vx: forall s, 0<=s<t -> 11/10<=vt (f s)). { intros s Hs. assert (Q: HH (f 0)<=HH (f s)). { apply (croit (fun s => HH (f s)) (fun t => 2*vt (f t)*(3*/(st (f t))^2-acc (f t))) 0 s); try lra. intros u Hu. apply d_HH. lra. pose proof (Sx u ltac:(lra)). lra.
     intros u Hu. destruct (H u ltac:(lra)) as [a b]. pose proof (Sx u ltac:(lra)). destruct (loin2 (f u) (Bf u ltac:(lra)) (Rlt_le _ _ a) ltac:(lra)) as [_ [_ [_ [_ c]]]]. apply Rmult_le_pos; lra. }
   unfold HH in Q. pose proof (Sx s ltac:(lra)). assert (0</st (f s)) by (apply Rinv_0_lt_compat; lra). destruct (H s Hs) as [_ b]. nra. }
 split; [|split].
 - apply (cont_ferme (fun s => f s A3 CG) t 1); try lra. now apply Cf. intros s Hs. apply Rlt_le,H. lra.
 - apply (cont_ferme (fun s => vt (f s)) t (11/10)); try lra. now apply c_vt. exact Vx.
 - assert (Q: st (f 0)-11/10*0<=st (f t)-11/10*t). { apply (croit (fun s => st (f s)-11/10*s) (fun s => vt (f s)-11/10) 0 t); try lra. intros s Hs. apply (is_derive_minus (fun s => st (f s)) (fun s => 11/10*s)). apply d_st. lra. evar_last. apply (is_derive_scal (fun s:R => s) s (11/10)). apply is_derive_id. unfold one; simpl. ring. intros s Hs. pose proof (Vx s ltac:(lra)). lra. } lra. Qed.
Lemma serre y : bon y -> ene y = -1 -> 1<=y A3 CG -> 6<=st y -> 11/10<=vt y -> 1<y A3 CG.
Proof. intros B E G S V. destruct (loin2 y B G ltac:(lra)) as [_ [_ [a [b _]]]]. pose proof (ener y B E). assert (/st y<=/6) by (apply Rinv_le_contravar; lra). nra. Qed.
Theorem tient t : 0<=t<T -> 1<f t A3 CG /\ 0<vt (f t).
Proof. revert t. apply (ind_reelle (fun t => 1<f t A3 CG /\ 0<vt (f t)) T).
 - intro t. destruct (Rlt_dec 1 (f t A3 CG)); [|right; tauto]. destruct (Rlt_dec 0 (vt (f t))); [left; auto|right; tauto].
 - destruct Cr as [_ [_ [_ [a [_ [b _]]]]]]. auto.
 - intros t Ht [a b]. destruct (cont_ouv (fun s => f s A3 CG) t 1 (Cf t A3 CG Ht) a) as [d1 [d1p H1]]. destruct (cont_ouv (fun s => vt (f s)) t 0 (c_vt t Ht) b) as [d2 [d2p H2]]. exists (Rmin d1 d2). split. now apply Rmin_pos. intros s Hs. pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2). split; [apply H1|apply H2]; rewrite Rabs_right; lra.
 - intros t Ht H. destruct (mieux t ltac:(lra) H) as [a [b c]]. destruct Cr as [_ [_ [S6 _]]]. split; [|lra]. apply serre; auto. apply Bf; lra. apply Ef; lra. lra. Qed.
Theorem loin_vite t : 0<=t<T -> 1<f t A3 CG /\ 11/10<=vt (f t) /\ st (f 0)+11/10*t<=st (f t) /\ 6<=st (f t).
Proof. intro Ht. destruct (mieux t Ht) as [_ [b c]]. intros s Hs. apply tient. lra. destruct Cr as [_ [_ [S6 _]]]. split. now apply tient. split; auto. split; auto. lra. Qed.
(* ---- la rotation du couple ne s'annule pas ---- *)
Lemma d_tt t : 0<=t<T -> is_derive (fun t => tt (f t)) t (aire (f t)*(f t A1 CG^3-f t A2 CG^3)).
Proof. intro H. unfold tt. evar_last. exact (der_prod2 (fun t => f t A3 CY) (fun t => f t A3 CU) (fun t => f t A3 CX) (fun t => f t A3 CV) t _ _ _ _ (Df t A3 CY H) (Df t A3 CU H) (Df t A3 CX H) (Df t A3 CV H)).
 destruct (Bf t H) as [_ [e1 [e2 _]]]. unfold champ,sg,cr,aire. rewrite e1,e2. field. Qed.
Lemma cs2 x1 y1 x2 y2 a b : 0<=a -> 0<=b -> x1^2+y1^2 = a^2 -> x2^2+y2^2 = b^2 -> x1*x2+y1*y2<=a*b.
Proof. intros a0 b0 E F. apply Rsqr_incr_0_var; [|now apply Rmult_le_pos]. unfold Rsqr. assert (Q: a*b*(a*b) = (x1*x2+y1*y2)*(x1*x2+y1*y2)+(x1*y2-x2*y1)^2) by (replace (a*b*(a*b)) with (a^2*b^2) by ring; rewrite <- E,<- F; ring). pose proof (pow2_ge_0 (x1*y2-x2*y1)). lra. Qed.
Lemma inv_r g x z : 0<g -> g^2*(x^2+z^2) = 1 -> x^2+z^2 = (/g)^2. Proof. intros g0 E. apply Rmult_eq_reg_l with (g^2). rewrite E. field. lra. apply pow_nonzero. lra. Qed.
(* le couple de marees est petit *)
Lemma maree y : bon y -> 1<=y A3 CG -> 0<st y -> Rabs (aire y*(y A1 CG^3-y A2 CG^3))<=3*/(st y)^3.
Proof. intros B H S0. destruct (loin2 y B H S0) as [_ [_ [G1 [G2 _]]]]. destruct B as [G [hx [hy _]]]. destruct (G A1) as [g1 e1]. destruct (G A2) as [g2 e2]. destruct (G A3) as [g3 e3].
 pose proof (inv_r _ _ _ g1 e1) as q1. pose proof (inv_r _ _ _ g2 e2) as q2. pose proof (inv_r _ _ _ g3 e3) as q3. pose proof (Rinv_0_lt_compat _ g1) as r1. pose proof (Rinv_0_lt_compat _ g2) as r2. pose proof (Rinv_0_lt_compat _ g3) as r3.
 assert (r31: /y A3 CG<=1) by (rewrite <- Rinv_1; apply Rinv_le_contravar; lra). set (S := /st y) in *.
 assert (a1: Rabs (aire y)<=/y A1 CG). { unfold aire. assert (A: y A3 CX*y A2 CY-y A3 CY*y A2 CX = y A3 CX*y A1 CY-y A3 CY*y A1 CX) by (rewrite hx,hy; ring). rewrite A.
   pose proof (cs2 (y A3 CX) (y A3 CY) (y A1 CY) (-y A1 CX) _ _ (Rlt_le _ _ r3) (Rlt_le _ _ r1) q3 ltac:(rewrite <- q1; ring)) as u1. pose proof (cs2 (y A3 CX) (y A3 CY) (-y A1 CY) (y A1 CX) _ _ (Rlt_le _ _ r3) (Rlt_le _ _ r1) q3 ltac:(rewrite <- q1; ring)) as u2.
   assert (/y A3 CG*/y A1 CG<=1*/y A1 CG) by (apply Rmult_le_compat_r; lra). apply Rabs_le. lra. }
 assert (d1: Rabs (y A1 CG-y A2 CG)<=y A1 CG*y A2 CG). { assert (K: (/y A2 CG-/y A1 CG)^2<=1). { pose proof (cs2 _ _ _ _ _ _ (Rlt_le _ _ r1) (Rlt_le _ _ r2) q1 q2) as u. assert (E: y A3 CX^2+y A3 CY^2 = (/y A1 CG)^2+(/y A2 CG)^2-2*(y A1 CX*y A2 CX+y A1 CY*y A2 CY)) by (rewrite <- q1,<- q2,hx,hy; ring). rewrite q3 in E. assert ((/y A3 CG)^2<=1) by (simpl; nra). nra. }
   assert (K2: Rabs (/y A2 CG-/y A1 CG)<=1) by (apply Rabs_le; nra). replace (y A1 CG-y A2 CG) with ((y A1 CG*y A2 CG)*(/y A2 CG-/y A1 CG)) by (field; lra). rewrite Rabs_mult,(Rabs_right (y A1 CG*y A2 CG)) by (apply Rle_ge,Rmult_le_pos; lra). rewrite <- (Rmult_1_r (y A1 CG*y A2 CG)) at 2. apply Rmult_le_compat_l; auto. apply Rmult_le_pos; lra. }
 set (g := y A1 CG) in *. set (k := y A2 CG) in *. set (a := aire y) in *. replace (a*(g^3-k^3)) with ((a*(g-k))*(g*g+g*k+k*k)) by ring. rewrite Rabs_mult,(Rabs_right (g*g+g*k+k*k)) by nra. rewrite Rabs_mult.
 assert (P: Rabs a*Rabs (g-k)<=/g*(g*k)) by (apply Rmult_le_compat; auto using Rabs_pos). replace (/g*(g*k)) with k in P by (field; lra). assert (S1: 0<S) by lra. replace (3*/(st y)^3) with (S*(3*(S*S))) by (unfold S; field; lra). apply Rmult_le_compat. apply Rmult_le_pos; apply Rabs_pos. nra. lra.
 assert (g*g<=S*S) by (apply Rmult_le_compat; lra). assert (g*k<=S*S) by (apply Rmult_le_compat; lra). assert (k*k<=S*S) by (apply Rmult_le_compat; lra). lra. Qed.
Theorem tourne t : 0<=t<T -> 6/10<=tt (f t).
Proof. intro Ht. destruct Cr as [_ [_ [S6 [_ [_ [_ c0]]]]]]. assert (L: tt (f 0)-15/11*/(st (f 0))^2<=tt (f t)-15/11*/(st (f t))^2).
 { apply (croit (fun t => tt (f t)-15/11*/(st (f t))^2) (fun t => aire (f t)*(f t A1 CG^3-f t A2 CG^3)+30/11*vt (f t)*/(st (f t))^3) 0 t); try lra.
   - intros s Hs. destruct (loin_vite s ltac:(lra)) as [_ [_ [_ Ss]]]. evar_last. apply (is_derive_minus (fun t => tt (f t)) (fun t => 15/11*/(st (f t))^2)). apply d_tt. lra. apply (is_derive_scal (fun t => /(st (f t))^2) s (15/11)). apply (is_derive_inv (fun t => st (f t)^2) s). apply (is_derive_pow (fun t => st (f t)) 2 s _ (d_st s ltac:(lra))). apply pow_nonzero. lra.
     unfold minus,plus,opp; simpl. field. lra.
   - intros s Hs. destruct (loin_vite s ltac:(lra)) as [a [b [_ c]]]. pose proof (maree (f s) (Bf s ltac:(lra)) (Rlt_le _ _ a) ltac:(lra)) as M. apply Rabs_le_between in M. assert (P: 0</(st (f s))^3) by (apply Rinv_0_lt_compat,pow_lt; lra). set (p := /(st (f s))^3) in *. assert (3*p<=30/11*vt (f s)*p) by (apply Rmult_le_compat_r; lra). lra. }
 assert (A: 0</(st (f t))^2). { destruct (loin_vite t Ht) as [_ [_ [_ c]]]. apply Rinv_0_lt_compat,pow_lt. lra. } assert (B: /(st (f 0))^2<=/36). { apply Rinv_le_contravar. lra. simpl. nra. } lra. Qed.
End Ap.
(* ---- bornes ---- *)
Lemma bornes y : bon y -> ene y = -1 -> 1<=y A3 CG -> 6<=st y -> 6/10<=tt y -> (forall p, y p CG<=12) /\ forall p, Rabs (y p CU)<=10 /\ Rabs (y p CV)<=10.
Proof. intros B E H S C. destruct (loin2 y B H ltac:(lra)) as [_ [_ [G1 [G2 _]]]]. assert (S': /st y<=/6) by (apply Rinv_le_contravar; lra). pose proof B as [G [_ [_ [hu hv]]]]. destruct (G A3) as [g3 e3]. pose proof (inv_r _ _ _ g3 e3) as q3. pose proof (Rinv_0_lt_compat _ g3) as r3.
 set (g := y A3 CG) in *. set (N := y A3 CU^2+y A3 CV^2). assert (N0: 0<=N) by (unfold N; pose proof (pow2_ge_0 (y A3 CU)); pose proof (pow2_ge_0 (y A3 CV)); lra).
 assert (E1: (y A3 CU^2+y A3 CV^2+(y A2 CU^2+y A2 CV^2)+(y A1 CU^2+y A1 CV^2))/6<=g-2/3). { unfold ene in E. fold g in E. lra. }
 assert (E2: N/4<=g). { unfold N. rewrite hu,hv in E1. pose proof (pow2_ge_0 (y A3 CU+2*y A2 CU)). pose proof (pow2_ge_0 (y A3 CV+2*y A2 CV)). lra. }
 assert (C1: tt y<=/g*sqrt N). { unfold tt. replace (y A3 CY*y A3 CU-y A3 CX*y A3 CV) with (y A3 CX*-y A3 CV+y A3 CY*y A3 CU) by ring. apply cs2; try lra. apply sqrt_pos. unfold N. rewrite pow2_sqrt by exact N0. ring. }
 assert (C2: g*(6/10)<=sqrt N). { apply Rmult_le_reg_l with (/g); auto. rewrite <- Rmult_assoc,Rinv_l,Rmult_1_l by lra. lra. }
 assert (C3: g^2*(36/100)<=N). { rewrite <- (pow2_sqrt N N0). pose proof (sqrt_pos N). nra. }
 assert (g12: g<=12) by nra. assert (V: forall x, x^2<=68 -> Rabs x<=10) by (intros x Hx; apply Rabs_le; nra).
 pose proof (pow2_ge_0 (y A3 CU)). pose proof (pow2_ge_0 (y A3 CV)). pose proof (pow2_ge_0 (y A2 CU)). pose proof (pow2_ge_0 (y A2 CV)). pose proof (pow2_ge_0 (y A1 CU)). pose proof (pow2_ge_0 (y A1 CV)).
 split. intros [| |]; [exact g12|lra|lra]. intros [| |]; split; apply V; lra. Qed.
(* ---- la solution se prolonge pour toujours ---- *)
Theorem prolonge y0 d : 0<d -> crit y0 -> (exists f, sol 1 f (-d) d /\ f 0 = y0) -> forall n, exists f, sol 1 f (-d) (d+INR n*(h1/2)) /\ f 0 = y0.
Proof. intros d0 Cr [f0 [S0 F0]] n. assert (hp: 0<h1) by (unfold h1; lra). induction n as [|n [f [Sf Ff]]]. exists f0. split; auto. simpl. now replace (d+0*(h1/2)) with d by ring.
 pose proof (pos_INR n) as nn. set (T := d+INR n*(h1/2)) in *. assert (nh: 0<=INR n*(h1/2)) by (apply Rmult_le_pos; lra). set (e := Rmin (h1/2) (d/2)). assert (e0: 0<e /\ e<=h1/2 /\ e<=d/2) by (unfold e; split; [apply Rmin_pos; lra|split; [apply Rmin_l|apply Rmin_r]]).
 assert (T0: 0<T) by (unfold T; lra). assert (Cr': crit (f 0)) by now rewrite Ff. set (u := T-e). assert (Hu: 0<=u<T) by (unfold u,T; lra).
 destruct (loin_vite f d T d0 T0 Sf Cr' u Hu) as [a1 [a2 [a3 a4]]]. pose proof (tourne f d T d0 T0 Sf Cr' u Hu) as a5. pose proof (Bf f d T d0 Sf u Hu) as Bu. pose proof (Ef f d T d0 T0 Sf Cr' u Hu) as Eu.
 destruct (bornes _ Bu Eu (Rlt_le _ _ a1) a4 a5) as [b1 b2]. destruct (loc _ Bu b1 b2) as [g [Sg Fg]].
 exists (fun t => if Rle_dec t u then f t else g (t-u)). split.
 - rewrite S_INR. replace (d+(INR n+1)*(h1/2)) with (T+h1/2) by (unfold T; ring). apply (colle_sol 1 f (fun t => g (t-u)) u (-d) (T+h1/2) e); try lra. eapply sol_inc; [| |exact Sf]; unfold u; lra.
   eapply sol_inc; [| |exact (sol_dec 1 g _ _ u Sg)]; unfold u; lra. now rewrite Rminus_diag_eq,Fg by reflexivity.
 - destruct (Rle_dec 0 u); [exact Ff|lra]. Qed.
Theorem prolonge_tout y0 d : 0<d -> crit y0 -> (exists f, sol 1 f (-d) d /\ f 0 = y0) -> forall T, exists f, sol 1 f (-d) T /\ f 0 = y0.
Proof. intros d0 Cr H T. assert (hp: 0<h1) by (unfold h1; lra). destruct (nfloor_ex (Rmax 0 (T/(h1/2))) (Rmax_l _ _)) as [n [_ Hn]]. destruct (prolonge y0 d d0 Cr H (S n)) as [f [Sf Ff]]. exists f. split; auto. eapply sol_inc; [| |exact Sf]. lra.
 rewrite <- S_INR in Hn. pose proof (Rmax_r 0 (T/(h1/2))) as r. assert (K: T = T/(h1/2)*(h1/2)) by (field; lra). assert (T/(h1/2)*(h1/2)<=INR (S n)*(h1/2)) by (apply Rmult_le_compat_r; lra). lra. Qed.
(* ce que l'on sait pour toujours : le couple reste a moins de 1, le corps 2 s'eloigne au moins a la vitesse 11/10 et n'est plus jamais au milieu *)
Definition parti (y:etat) (D:R) := bon y /\ 1<y A3 CG /\ D<=y A1 CX /\ D<=y A2 CX /\ y A1 CG*D<=1 /\ y A2 CG*D<=1.
Theorem parti_pour_toujours f d T : 0<d -> sol 1 f (-d) T -> crit (f 0) -> forall t, 0<=t<T -> parti (f t) (6+11/10*t).
Proof. intros d0 Sf Cr t Ht. destruct (loin_vite f d T d0 ltac:(lra) Sf Cr t Ht) as [a1 [a2 [a3 a4]]]. pose proof (Bf f d T d0 Sf t Ht) as B. destruct Cr as [_ [_ [S6 _]]]. destruct (loin2 _ B (Rlt_le _ _ a1) ltac:(lra)) as [b1 [b2 [b3 [b4 _]]]]. set (D := 6+11/10*t). assert (D1: 0<D<=st (f t)) by (unfold D; lra).
 destruct B as [G H]. destruct (G A1) as [g1 _]. destruct (G A2) as [g2 _]. assert (K: forall g, 0<g -> g<=/st (f t) -> g*D<=1). { intros g g0 Hg. apply Rle_trans with (/st (f t)*st (f t)). apply Rmult_le_compat; lra. rewrite Rinv_l; lra. } repeat split; auto; try lra; try apply G; try apply H. Qed.
Lemma parti_pas_milieu y D : 0<D -> parti y D -> ~typ 2 y.
Proof. intros D0 [B [_ [a [b _]]]] [A P]. unfold aire in A. unfold Arc.ps in P. destruct B as [_ [hx [hy _]]]. rewrite hx,hy in *. set (x3 := y A3 CX) in *. set (y3 := y A3 CY) in *. set (x2 := y A2 CX) in *. set (y2 := y A2 CY) in *.
 assert (Q: x2*((x2*(x3+x2)+y2*(y3+y2))) = (x3+x2)*(x2^2+y2^2)). { transitivity ((x3+x2)*(x2^2+y2^2)-y2*(x3*y2-y3*x2)). ring. rewrite A. ring. }
 assert (0<x2) by lra. assert (0<=(x3+x2)*(x2^2+y2^2)) by (apply Rmult_le_pos; [lra|pose proof (pow2_ge_0 x2); pose proof (pow2_ge_0 y2); lra]). nra. Qed.
