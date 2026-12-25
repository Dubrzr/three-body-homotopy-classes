(* Masses egales a 1. L'horloge decroit tant que le corps 3 n'est pas au milieu ; une solution bornee ne peut pas l'eviter. *)
From Coq Require Import Reals ZArith Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot.
Require Import Mecanique Forme2 Etats2 Limite2 Continu2 Mouvement2 Croissance2 Perm2 Taille2.
Open Scope R_scope.
(* une fonction de derivee positive croit *)
Lemma monte (f:R->R) a b : a<=b -> (forall x, a<=x<=b -> exists l, is_derive f x l /\ 0<=l) -> f a<=f b.
Proof. intros L H. destruct (Req_dec a b) as [->|NE]; [lra|]. destruct (mvt f (Derive f) a b) as [c [Hc E]]; [lra| |].
 - intros x Hx. destruct (H x Hx) as [l [D _]]. apply Derive_correct. now exists l.
 - destruct (H c Hc) as [l [D P]]. assert (K: Derive f c = l) by (apply is_derive_unique; exact D). rewrite K in E. assert (0<=l*(b-a)) by (apply Rmult_le_pos; lra). lra. Qed.
Definition kap := /(64*2704).
Lemma kap_p : 0<kap. Proof. unfold kap. apply Rinv_0_lt_compat. lra. Qed.
Section H2.
Variable t0 ka:R. Variable q:mouvement. Hypothesis KA:0<ka.
Hypothesis N : forall t, t0<t -> newton 1 1 1 q t.
Hypothesis C : forall t, t0<t -> impx 1 1 1 q t = 0 /\ impy 1 1 1 q t = 0 /\ moment 1 1 1 q t = 0 /\ energie 1 1 1 q t = -ka.
Definition F2 := vF 1 1 q.
Lemma cin0 t : 0<=cinetique 1 1 1 q t.
Proof. unfold cinetique. pose proof (pow2_ge_0 (vx1 q t)). pose proof (pow2_ge_0 (vy1 q t)). pose proof (pow2_ge_0 (vx2 q t)). pose proof (pow2_ge_0 (vy2 q t)). pose proof (pow2_ge_0 (vx3 q t)). pose proof (pow2_ge_0 (vy3 q t)). lra. Qed.
Lemma Pxx t : t0<t -> impx 1 1 1 q t = 0. Proof. intro H. apply (C t H). Qed.
Lemma Pyy t : t0<t -> impy 1 1 1 q t = 0. Proof. intro H. apply (C t H). Qed.
Lemma faits t : t0<t -> let e := es 1 1 q t in R12 e = D12 q t /\ R13 e = D13 q t /\ R23 e = D23 q t /\ sp (R12 e) (R13 e) (R23 e) = sp_ q t /\ Lz e = 0 /\ vU e = potentiel 1 1 1 q t /\ vT e = cinetique 1 1 1 q t /\ vT e<vU e.
Proof. intros Ht e. destruct (C t Ht) as [px0 [py0 [lz en]]]. pose proof (N t Ht) as Nt. pose proof (nc12 _ _ _ _ _ Nt) as c12. pose proof (nc13 _ _ _ _ _ Nt) as c13. pose proof (nc23 _ _ _ _ _ Nt) as c23.
 pose proof (e_rx 1 1 1 t0 q Pxx t Ht) as ex1. pose proof (e_ry 1 1 1 t0 q Pyy t Ht) as ey1. pose proof (e23 1 1 q t) as e23'. fold e in ex1,ey1,e23'.
 assert (r12: R12 e = D12 q t) by reflexivity. assert (r13: R13 e = D13 q t) by reflexivity.
 assert (EU: vU e = potentiel 1 1 1 q t) by (unfold vU,UP,potentiel; rewrite r12,r13,e23'; field; repeat split; lra).
 assert (ET: vT e = cinetique 1 1 1 q t) by (unfold vT,TP,v33; rewrite ex1,ey1; unfold v11,v22,cinetique,e; simpl; field).
 repeat split; auto.
 - rewrite r12,r13,e23'; reflexivity.
 - rewrite <- lz. unfold impx in px0. unfold impy in py0. unfold Lz,moment,gx,gy,e; simpl. replace (vx3 q t) with (-(vx1 q t+vx2 q t)) by lra. replace (vy3 q t) with (-(vy1 q t+vy2 q t)) by lra. ring.
 - rewrite EU,ET. unfold energie in en. lra. Qed.
Lemma vF_eq t : F2 t = FV (R12 (es 1 1 q t)) (R13 (es 1 1 q t)) (R23 (es 1 1 q t)) (va12 (es 1 1 q t)) (va13 (es 1 1 q t)) (vb12 (es 1 1 q t)) (vb23 (es 1 1 q t)) (vc13 (es 1 1 q t)) (vc23 (es 1 1 q t)).
Proof. reflexivity. Qed.
Theorem horloge2 t : t0<t -> D12 q t<D13 q t+D23 q t -> exists l, is_derive F2 t l /\ l<= -kap*(D12 q t/(sp_ q t)^2)*(ka+F2 t^2).
Proof. intros Ht T3p. destruct (faits t Ht) as [r12 [r13 [r23 [S0 [LZ [EU [ET TU]]]]]]]. set (e := es 1 1 q t) in *.
 pose proof (N t Ht) as Nt. pose proof (nc12 _ _ _ _ _ Nt) as c12. pose proof (nc13 _ _ _ _ _ Nt) as c13. pose proof (nc23 _ _ _ _ _ Nt) as c23.
 destruct (tri3 q t) as [u1 [u2 u3]].
 assert (K3: 0<T3 (R12 e) (R13 e) (R23 e)) by (unfold T3,sp; rewrite r12,r13,r23; lra).
 pose proof (dvF 1 1 1 t0 q Rlt_0_1 Rlt_0_1 Rlt_0_1 N Pxx Pyy t Ht K3) as D. fold e in D. rewrite Rinv_1 in D. change (is_derive F2 t (vdF e)) in D.
 exists (vdF e). split; auto.
 assert (J: vJ e<=0) by (apply vJ_all; auto; rewrite ?r12,?r13,?r23; auto). unfold vJ in J. rewrite S0,r12 in J.
 assert (FQ: F2 t^2<=1352*(vU e+vQ3 e^2)) by (rewrite vF_eq; fold e; apply F_sq; try (rewrite ?r12,?r13,?r23; auto; fail); lra).
 assert (kU: ka<=vU e). { rewrite EU. destruct (C t Ht) as [_ [_ [_ en]]]. pose proof (cin0 t). unfold energie in en. lra. }
 assert (Ps: 0<sp_ q t) by (unfold sp_; lra). assert (G: 0<=D12 q t/sp_ q t^2) by (apply Rlt_le,Rdiv_lt_0_compat; auto; now apply pow_lt).
 set (g := D12 q t/sp_ q t^2) in *. set (V := vU e+vQ3 e^2) in *. assert (B: ka+F2 t^2<=2704*V). { unfold V in *. pose proof (pow2_ge_0 (vQ3 e)). lra. }
 assert (g*(ka+F2 t^2)<=g*(2704*V)) by (apply Rmult_le_compat_l; lra). unfold kap. rewrite Rinv_mult. replace (-(/64*/2704)*g*(ka+F2 t^2)) with (-(1/64)*(/2704*(g*(ka+F2 t^2)))) by field. lra. Qed.
(* G = -atan(F/w)/(kap w) : fonction bornee dont la derivee depasse D12/s^2 *)
Definition ww := sqrt ka.
Lemma ww_p : 0<ww /\ ww*ww = ka. Proof. unfold ww. split. now apply sqrt_lt_R0. apply sqrt_sqrt. lra. Qed.
Definition G2 t := -atan (F2 t/ww)/(kap*ww).
Definition Gam := PI/(kap*ww).
Lemma kw_p : 0<kap*ww. Proof. destruct ww_p. apply Rmult_lt_0_compat; [apply kap_p|assumption]. Qed.
Lemma Gam_p : 0<Gam. Proof. unfold Gam. apply Rdiv_lt_0_compat. apply PI_RGT_0. apply kw_p. Qed.
Lemma G2_b a b : G2 b-G2 a<=Gam.
Proof. unfold G2,Gam. destruct (atan_bound (F2 a/ww)). destruct (atan_bound (F2 b/ww)). pose proof kw_p as P. destruct ww_p as [w0 _]. pose proof kap_p as k0.
 apply Rmult_le_reg_r with (kap*ww); auto. replace ((-atan (F2 b/ww)/(kap*ww)- -atan (F2 a/ww)/(kap*ww))*(kap*ww)) with (atan (F2 a/ww)-atan (F2 b/ww)) by (field; split; lra).
 unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. Qed.
Lemma dG2 t : t0<t -> D12 q t<D13 q t+D23 q t -> exists g, is_derive G2 t g /\ D12 q t/(sp_ q t)^2<=g.
Proof. intros Ht T. destruct (horloge2 t Ht T) as [l [D L]]. destruct ww_p as [w0 w2]. pose proof kap_p as k0. pose proof (pow2_ge_0 (F2 t)) as f2.
 exists (-(l*ww/(ka+F2 t^2))/(kap*ww)). split.
 - assert (D2: is_derive (fun t => -atan (F2 t/ww)/(kap*ww)) t (-(l*ww/(ww*ww+F2 t^2))/(kap*ww))).
   { set (H := F2) in *. clearbody H. auto_derive. { now exists l. } rewrite (UD H t l D). field. repeat split; try lra; nra. }
   rewrite w2 in D2. exact D2.
 - assert (P: 0<ka+F2 t^2) by lra. apply Rmult_le_reg_r with (kap*(ka+F2 t^2)). now apply Rmult_lt_0_compat. replace (-(l*ww/(ka+F2 t^2))/(kap*ww)*(kap*(ka+F2 t^2))) with (-l) by (field; repeat split; lra).
   replace (D12 q t/sp_ q t^2*(kap*(ka+F2 t^2))) with (kap*(D12 q t/sp_ q t^2)*(ka+F2 t^2)) by ring. lra. Qed.
End H2.
(* ---- viriel ---- *)
Section Vir.
Variable t0 E0:R. Variable q:mouvement.
Hypothesis N : forall t, t0<t -> newton 1 1 1 q t.
Hypothesis C : forall t, t0<t -> impx 1 1 1 q t = 0 /\ impy 1 1 1 q t = 0 /\ energie 1 1 1 q t = E0.
Definition JJ t := (x1 q t-x2 q t)*(vx1 q t-vx2 q t)+(y1 q t-y2 q t)*(vy1 q t-vy2 q t)+(x1 q t-x3 q t)*(vx1 q t-vx3 q t)+(y1 q t-y3 q t)*(vy1 q t-vy3 q t)+(x2 q t-x3 q t)*(vx2 q t-vx3 q t)+(y2 q t-y3 q t)*(vy2 q t-vy3 q t).
Definition I1 t := D12 q t^2+D13 q t^2+D23 q t^2.
Lemma dI1 t : t0<t -> is_derive I1 t (2*JJ t).
Proof. intro Ht. pose proof (N t Ht) as Nt. pose proof (nc12 _ _ _ _ _ Nt) as c12. pose proof (nc13 _ _ _ _ _ Nt) as c13. pose proof (nc23 _ _ _ _ _ Nt) as c23.
 pose proof (dd12 1 1 1 t0 q N t Ht) as d1. pose proof (dd13 1 1 1 t0 q N t Ht) as d2. pose proof (dd23 1 1 1 t0 q N t Ht) as d3.
 unfold I1. auto_derive. { repeat split; eexists; eassumption. } rewrite (UD _ _ _ d1),(UD _ _ _ d2),(UD _ _ _ d3). unfold JJ. field. repeat split; lra. Qed.
Lemma dJJ t : t0<t -> is_derive JJ t (3*potentiel 1 1 1 q t+6*E0).
Proof. intro Ht. pose proof (N t Ht) as H. pose proof (nc12 _ _ _ _ _ H) as c12. pose proof (nc13 _ _ _ _ _ H) as c13. pose proof (nc23 _ _ _ _ _ H) as c23.
 destruct (C t Ht) as [X0 [Y0 EE]]. unfold impx in X0. unfold impy in Y0.
 assert (s12: D12 q t^2 = (x1 q t-x2 q t)^2+(y1 q t-y2 q t)^2) by (unfold D12,dist; apply pow2_sqrt; apply Rlt_le,arg,c12).
 assert (s13: D13 q t^2 = (x1 q t-x3 q t)^2+(y1 q t-y3 q t)^2) by (unfold D13,dist; apply pow2_sqrt; apply Rlt_le,arg,c13).
 assert (s23: D23 q t^2 = (x2 q t-x3 q t)^2+(y2 q t-y3 q t)^2) by (unfold D23,dist; apply pow2_sqrt; apply Rlt_le,arg,c23).
 pose proof (f3i _ _ c12 s12) as J1. pose proof (f3i _ _ c13 s13) as J2. pose proof (f3i _ _ c23 s23) as J3.
 assert (W1: vx3 q t = -(vx1 q t+vx2 q t)) by lra. assert (W2: vy3 q t = -(vy1 q t+vy2 q t)) by lra.
 assert (P: potentiel 1 1 1 q t = /D12 q t+/D13 q t+/D23 q t) by (unfold potentiel,Rdiv; ring).
 replace (3*potentiel 1 1 1 q t+6*E0) with (6*cinetique 1 1 1 q t-3*potentiel 1 1 1 q t) by (rewrite <- EE; unfold energie; ring). rewrite P,J1,J2,J3. unfold cinetique.
 unfold JJ. auto_derive. { repeat split; exun H. } der H. rewrite !acc_i. rewrite W1,W2. generalize (/D12 q t) (/D13 q t) (/D23 q t); intros. field. Qed.
End Vir.
