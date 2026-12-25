(* De la solution relative au mouvement de trois corps, au sens exact des theoremes 1 et 2 (memes definitions : Mouvement2, Perm2, Final2, Suites2). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Sorted FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2.
Require Import Suite Flot Arc Point Bouts Certif Sym Enum.
Import ListNotations. Open Scope R_scope.
(* barycentre immobile a l'origine, masses 1, 1, mu ; u = q1-q3, w = q2-q1 *)
Definition mv mu (Q:R->etat) : mouvement := Mv
 (fun t => (mu*Q t A3 CX+(-1)*Q t A2 CX)/(2+mu)) (fun t => (mu*Q t A3 CY+(-1)*Q t A2 CY)/(2+mu)) (fun t => (mu*Q t A3 CX+(1+mu)*Q t A2 CX)/(2+mu)) (fun t => (mu*Q t A3 CY+(1+mu)*Q t A2 CY)/(2+mu))
 (fun t => ((-2)*Q t A3 CX+(-1)*Q t A2 CX)/(2+mu)) (fun t => ((-2)*Q t A3 CY+(-1)*Q t A2 CY)/(2+mu))
 (fun t => (mu*Q t A3 CU+(-1)*Q t A2 CU)/(2+mu)) (fun t => (mu*Q t A3 CV+(-1)*Q t A2 CV)/(2+mu)) (fun t => (mu*Q t A3 CU+(1+mu)*Q t A2 CU)/(2+mu)) (fun t => (mu*Q t A3 CV+(1+mu)*Q t A2 CV)/(2+mu))
 (fun t => ((-2)*Q t A3 CU+(-1)*Q t A2 CU)/(2+mu)) (fun t => ((-2)*Q t A3 CV+(-1)*Q t A2 CV)/(2+mu)).
Lemma lc (g1 g2:R->R) (a b c t l1 l2 l:R) : is_derive g1 t l1 -> is_derive g2 t l2 -> l = (a*l1+b*l2)/c -> is_derive (fun t:R => (a*g1 t+b*g2 t)/c) t l.
Proof. intros K1 K2 ->. auto_derive. split; [now exists l1|split; [now exists l2|auto]]. rewrite (Flot.UD g1 t l1 K1),(Flot.UD g2 t l2 K2). unfold Rdiv. ring. Qed.
Lemma inv_d G X Y : 0<G -> G^2*(X^2+Y^2) = 1 -> sqrt (X^2+Y^2) = /G.
Proof. intros H E. assert (E2: X^2+Y^2 = (/G)^2). { apply Rmult_eq_reg_l with (G^2). rewrite E. field. lra. apply Rgt_not_eq,pow_lt; auto. } rewrite E2. apply sqrt_pow2. apply Rlt_le,Rinv_0_lt_compat; auto. Qed.
Section B.
Variable mu:R. Hypothesis M0 : 0<mu.
Section Q.
Variable Q:R->etat.
Notation q := (mv mu Q).
Lemma dis t : bon (Q t) -> D13 q t = /Q t A3 CG /\ D12 q t = /Q t A2 CG /\ D23 q t = /Q t A1 CG.
Proof. intros [B [s1 [s2 _]]]. unfold D13,D12,D23,dist; cbn [mv x1 y1 x2 y2 x3 y3]. repeat split.
 - rewrite <- (inv_d _ _ _ (proj1 (B A3)) (proj2 (B A3))). f_equal. field. lra. - rewrite <- (inv_d _ _ _ (proj1 (B A2)) (proj2 (B A2))). f_equal. field. lra.
 - rewrite <- (inv_d _ _ _ (proj1 (B A1)) (proj2 (B A1))). f_equal. rewrite s1,s2. field. lra. Qed.
Lemma newton_mv t : bon (Q t) -> (forall p c, is_derive (fun t => Q t p c) t (champ mu (Q t) p c)) -> newton 1 1 mu q t.
Proof. intros B H. destruct (dis t B) as [d1 [d2 d3]]. destruct B as [B [s1 [s2 _]]]. pose proof (proj1 (B A3)) as g3. pose proof (proj1 (B A2)) as g2. pose proof (proj1 (B A1)) as g1.
 constructor; rewrite ?d1,?d2,?d3; try (apply Rinv_0_lt_compat; assumption); cbn [mv x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3].
 all: eapply lc; [exact (H A3 _)|exact (H A2 _)|]; unfold champ,sg,cr,acc; rewrite ?s1,?s2; try reflexivity; field; repeat split; lra. Qed.
Lemma imp0 t : impx 1 1 mu q t = 0 /\ impy 1 1 mu q t = 0.
Proof. unfold impx,impy; cbn [mv vx1 vy1 vx2 vy2 vx3 vy3]. split; field; lra. Qed.
(* alignements *)
Lemma colin a b c d : a*d-b*c = 0 -> 0<c^2+d^2 -> a = (a*c+b*d)/(c^2+d^2)*c /\ b = (a*c+b*d)/(c^2+d^2)*d.
Proof. intros H P. split; apply Rmult_eq_reg_r with (c^2+d^2); try lra; unfold Rdiv.
 - transitivity (a*(c^2+d^2)); [ring|]. replace ((a*c+b*d)*/(c^2+d^2)*c*(c^2+d^2)) with ((a*c+b*d)*c) by (field; lra). transitivity ((a*c+b*d)*c+d*(a*d-b*c)). ring. rewrite H. ring.
 - transitivity (b*(c^2+d^2)); [ring|]. replace ((a*c+b*d)*/(c^2+d^2)*d*(c^2+d^2)) with ((a*c+b*d)*d) by (field; lra). transitivity ((a*c+b*d)*d-c*(a*d-b*c)). ring. rewrite H. ring. Qed.
Lemma nz t p : bon (Q t) -> 0<Q t p CX^2+Q t p CY^2.
Proof. intros [B _]. destruct (B p) as [g e]. pose proof (pow2_ge_0 (Q t p CX)). pose proof (pow2_ge_0 (Q t p CY)). destruct (Req_dec (Q t p CX^2+Q t p CY^2) 0) as [z|]. rewrite z in e. lra. lra. Qed.
Lemma entre_rel x y x' y' x'' y'' A B C D : A = x-x'' -> B = y-y'' -> C = x'-x'' -> D = y'-y'' -> 0<C^2+D^2 -> entre x y x' y' x'' y'' <-> (A*D-B*C = 0 /\ 0<A*C+B*D<C^2+D^2).
Proof. intros EA EB EC ED P. split.
 - intros [l [Hl [E1 E2]]]. assert (e1: A = (1-l)*C) by (rewrite EA,EC,E1; ring). assert (e2: B = (1-l)*D) by (rewrite EB,ED,E2; ring). split. rewrite e1,e2; ring. replace (A*C+B*D) with ((1-l)*(C^2+D^2)) by (rewrite e1,e2; ring). split. apply Rmult_lt_0_compat; lra. rewrite <- (Rmult_1_l (C^2+D^2)) at 2. apply Rmult_lt_compat_r; lra.
 - intros [H1 [H2 H3]]. destruct (colin A B C D H1 P) as [e1 e2]. set (r := (A*C+B*D)/(C^2+D^2)) in *. assert (Hr: r*(C^2+D^2) = A*C+B*D) by (unfold r; field; lra). exists (1-r). split. split; apply Rmult_lt_reg_r with (C^2+D^2); auto; lra.
   split. transitivity (A+x''). lra. rewrite e1,EC. ring. transitivity (B+y''). lra. rewrite e2,ED. ring. Qed.
Lemma signes a b c d : a*d-b*c = 0 -> 0<a^2+b^2 -> 0<c^2+d^2 -> 0<(a+c)^2+(b+d)^2 ->
 (0<a*c+b*d <-> 0<a*(a+c)+b*(b+d)<(a+c)^2+(b+d)^2) /\ (c*(a+c)+d*(b+d)<0 <-> 0<(a+c)*a+(b+d)*b<a^2+b^2) /\ (a*(a+c)+b*(b+d)<0 <-> 0<(a+c)*c+(b+d)*d<c^2+d^2).
Proof. intros H n1 n2 n3. set (u := a*c+b*d). set (p := a^2+b^2) in *. set (r := c^2+d^2) in *. assert (L: u*u = p*r). { transitivity (p*r-(a*d-b*c)*(a*d-b*c)). unfold u,p,r; ring. rewrite H. ring. }
 replace (a*(a+c)+b*(b+d)) with (p+u) by (unfold p,u; ring). replace ((a+c)^2+(b+d)^2) with (p+2*u+r) in * by (unfold p,u,r; ring). replace (c*(a+c)+d*(b+d)) with (r+u) by (unfold r,u; ring). replace ((a+c)*a+(b+d)*b) with (p+u) by (unfold p,u; ring). replace ((a+c)*c+(b+d)*d) with (r+u) by (unfold r,u; ring).
 clearbody u p r. repeat split; intros; repeat match goal with K:_ /\ _ |- _ => destruct K end; try lra; nra. Qed.
Lemma type_typ k t : bon (Q t) -> type k q t <-> typ k (Q t).
Proof. intro B. pose proof (nz t A3 B) as n3. pose proof (nz t A2 B) as n2. pose proof (nz t A1 B) as n1. destruct B as [_ [s1 [s2 _]]]. unfold typ,aire,ps. rewrite s1,s2 in *. set (a := Q t A3 CX) in *. set (b := Q t A3 CY) in *. set (c := Q t A2 CX) in *. set (d := Q t A2 CY) in *.
 pose proof (signes a b c d) as SG. destruct k as [|[|[|[|k]]]]; cbn [type]; try tauto; cbn [mv x1 y1 x2 y2 x3 y3]; fold a b c d.
 - rewrite (entre_rel _ _ _ _ _ _ a b (a+c) (b+d)); auto; try (field; lra). replace (a*(b+d)-b*(a+c)) with (a*d-b*c) by ring. split; intros [h1 h2]; split; auto; destruct (SG h1 n3 n2 n1) as [S1 _]; tauto.
 - rewrite (entre_rel _ _ _ _ _ _ (a+c) (b+d) a b); auto; try (field; lra). replace ((a+c)*b-(b+d)*a) with (-(a*d-b*c)) by ring. split; intros [h1 h2].
   assert (h1': a*d-b*c = 0) by lra. destruct (SG h1' n3 n2 n1) as [_ [S1 _]]. split; auto. tauto. destruct (SG h1 n3 n2 n1) as [_ [S1 _]]. split. lra. tauto.
 - assert (n2': 0<(-c)^2+(-d)^2) by (replace ((-c)^2+(-d)^2) with (c^2+d^2) by ring; exact n2). rewrite (entre_rel _ _ _ _ _ _ (-(a+c)) (-(b+d)) (-c) (-d)); auto; try (field; lra). replace (-(a+c)*-d-(-(b+d)*-c)) with (a*d-b*c) by ring. replace (-(a+c)*-c+-(b+d)*-d) with ((a+c)*c+(b+d)*d) by ring. replace ((-c)^2+(-d)^2) with (c^2+d^2) by ring.
   split; intros [h1 h2]; split; auto; destruct (SG h1 n3 n2 n1) as [_ [_ S1]]; tauto. Qed.
End Q.
Lemma typ_unique y k k' : bon y -> typ k y -> typ k' y -> k = k'.
Proof. intros [B [s1 [s2 _]]] [A H] [_ H']. assert (P: forall p, 0<y p CX^2+y p CY^2). { intro p. destruct (B p) as [g e]. pose proof (pow2_ge_0 (y p CX)). pose proof (pow2_ge_0 (y p CY)). destruct (Req_dec (y p CX^2+y p CY^2) 0) as [z|]. rewrite z in e. lra. lra. }
 pose proof (P A3) as n3. pose proof (P A2) as n2. unfold aire in A. unfold ps in H,H'. rewrite s1,s2 in *. set (a := y A3 CX) in *. set (b := y A3 CY) in *. set (c := y A2 CX) in *. set (d := y A2 CY) in *.
 assert (L: (a*c+b*d)*(a*c+b*d) = (a^2+b^2)*(c^2+d^2)). { transitivity ((a^2+b^2)*(c^2+d^2)-(a*d-b*c)*(a*d-b*c)). ring. rewrite A. ring. }
 destruct k as [|[|[|[|k]]]]; destruct k' as [|[|[|[|k']]]]; try tauto; exfalso; nra. Qed.
(* apres le temps P, le triangle entier a seulement tourne de l'angle a *)
Definition tourne (q:mouvement) (P a:R) := forall t, (x1 q (t+P) = cos a*x1 q t-sin a*y1 q t /\ y1 q (t+P) = sin a*x1 q t+cos a*y1 q t) /\
 (x2 q (t+P) = cos a*x2 q t-sin a*y2 q t /\ y2 q (t+P) = sin a*x2 q t+cos a*y2 q t) /\ (x3 q (t+P) = cos a*x3 q t-sin a*y3 q t /\ y3 q (t+P) = sin a*x3 q t+cos a*y3 q t).
Theorem ballet lam x v T yT l : 0<lam -> -1<x<1 -> enR mu (dep lam mu x v)<0 -> arc mu T (dep lam mu x v) yT l -> (forall i, phi yT i = 0) ->
  let w := l++List.rev (removelast (tl l)) in
  exists q Per a tau, 0<Per /\ solution_globale 1 1 mu q /\ tourne q Per a /\ (forall t, D12 q (t+Per) = D12 q t /\ D13 q (t+Per) = D13 q t /\ D23 q (t+Per) = D23 q t) /\
   (forall n, tau n<tau (n+1)%Z) /\ (forall n, tau (n+Z.of_nat (length w))%Z = tau n+Per) /\ (forall n, type (sig w n) q (tau n)) /\ (forall t k, type k q t -> exists n, tau n = t /\ sig w n = k).
Proof. intros lp Hx En [T0 [f [d [L [d0 [Hf [F0 [FT [ML [OL [IL ZL]]]]]]]]]]] HP. subst yT.
 assert (H0: mir (f 0) = f 0). { rewrite F0. apply etat_ext. intros [| |] [| | | |]; unfold mir,dep; try reflexivity; ring. }
 destruct (angle mu T d f T0 d0 Hf) as [al [Hc Hs]]. set (Q := Qg T f al).
 assert (SQ: forall t, bon (Q t) /\ forall p c, is_derive (fun t => Q t p c) t (champ mu (Q t) p c)) by (intro t; exact (sol_Qg mu T d f T0 d0 Hf H0 HP al Hc Hs (t-1) (t+1) t ltac:(lra))).
 set (q := mv mu Q). assert (N: forall t, newton 1 1 mu q t) by (intro t; destruct (SQ t); now apply newton_mv).
 assert (Q0: forall t, 0<=t<=T -> Q t = f t) by (intros t Ht; exact (Qg_0 mu T d f T0 d0 Hf H0 HP al Hc Hs t Ht)).
 assert (Q1: forall t k, T<=t<=2*T -> typ k (Q t) <-> typ k (f (2*T-t))) by (intros t k Ht; exact (Qg_1 mu T d f T0 d0 Hf H0 HP al Hc Hs t k Ht)).
 assert (QP: forall t, Q (t+2*T) = rot (cos al) (sin al) (Q t)) by (intro t; exact (Qg_per mu T d f T0 d0 Hf H0 HP al Hc Hs t)).
 assert (Qz: Q 0 = dep lam mu x v) by (rewrite Q0; [exact F0|lra]).
 assert (px: 0<lam*(1+x)) by (apply Rmult_lt_0_compat; lra). assert (px': 0<lam*(1-x)) by (apply Rmult_lt_0_compat; lra).
 assert (R1: solution_globale 1 1 mu q).
 { intro t0. constructor. intros t _; apply N. assert (N1: forall t, -1<t -> newton 1 1 mu q t) by (intros; apply N). pose proof (Rmax_l t0 0). pose proof (Rmax_r t0 0). exists (Rmax t0 0+1). split. lra. destruct (imp0 Q (Rmax t0 0+1)) as [i1 i2]. split; [exact i1|]. split; [exact i2|]. split.
   + rewrite (c_L 1 1 mu (-1) q N1 (Rmax t0 0+1) 0 ltac:(lra) ltac:(lra)). unfold moment,q; cbn [mv x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3]. rewrite Qz. unfold dep. field. lra.
   + rewrite (c_E 1 1 mu (-1) q N1 (Rmax t0 0+1) 0 ltac:(lra) ltac:(lra)). unfold energie,potentiel. destruct (dis Q 0 (proj1 (SQ 0))) as [e1 [e2 e3]]. fold q in e1,e2,e3. rewrite e1,e2,e3. unfold cinetique,q; cbn [mv vx1 vy1 vx2 vy2 vx3 vy3]. rewrite Qz. unfold enR in En.
     set (Y := dep lam mu x v) in *. assert (z1: Y A3 CU = 0) by reflexivity. assert (z2: Y A2 CU = 0) by reflexivity. assert (z3: Y A1 CV = Y A3 CV+Y A2 CV) by reflexivity. rewrite z1,z2. rewrite z3 in En. assert (iv: forall a b:R, a/(/b) = a*b) by (intros; unfold Rdiv; now rewrite Rinv_inv). rewrite !iv.
     apply Rmult_lt_reg_l with (4*(2+mu)). lra. replace (4*(2+mu)*0) with 0 by ring. eapply Rle_lt_trans; [|exact En]. apply Req_le. field. lra. }
 assert (R2: forall t, D12 q (t+2*T) = D12 q t /\ D13 q (t+2*T) = D13 q t /\ D23 q (t+2*T) = D23 q t).
 { intro t. destruct (dis Q t (proj1 (SQ t))) as [e1 [e2 e3]]. destruct (dis Q (t+2*T) (proj1 (SQ (t+2*T)))) as [f1 [f2 f3]]. fold q in e1,e2,e3,f1,f2,f3. rewrite e1,e2,e3,f1,f2,f3,QP. repeat split; reflexivity. }
 assert (R3: tourne q (2*T) al) by (intro t; unfold q; cbn [mv x1 y1 x2 y2 x3 y3]; rewrite QP; unfold rot; repeat split; field; lra).
 exists q,(2*T),al.
 assert (TT: forall k t, type k q t <-> typ k (Q t)) by (intros; apply type_typ; apply SQ).
 assert (A0: aire (f 0) = 0) by (rewrite F0; unfold aire,dep; ring). assert (AT: aire (f T) = 0) by exact (HP I1).
   destruct (bouts L T T0 OL (fun u Hu => proj1 (IL u Hu)) (ZL 0 ltac:(lra) A0) (ZL T ltac:(lra) AT)) as [k0 [M [kT [EL [OM IM]]]]].
   assert (UN: forall t k, 0<=t<=T -> typ k (f t) -> In (t,k) L). { intros t k Ht Hk. pose proof (ZL t Ht (proj1 Hk)) as I. apply in_map_iff in I. destruct I as [[t' k'] [Et Hw]]. simpl in Et. subst t'. destruct (IL _ Hw) as [_ Hk']. simpl in Hk'. assert (Bt: bon (f t)) by (apply Hf; lra). now rewrite (typ_unique (f t) k k' Bt Hk Hk'). }
   rewrite <- ML,<- (double_types T L).
   destruct (enum (fun t k => type k q t) (2*T) (double T L)) as [tau Htau]; [lra| | | | | |rewrite map_length; exists tau; split; [lra|exact (conj R1 (conj R3 (conj R2 Htau)))]].
   + rewrite EL,double_ok. discriminate. + rewrite EL. now apply double_SS.
   + intros u Hu. rewrite TT. assert (IL': In u L -> 0<=fst u<2*T /\ typ (snd u) (Q (fst u))). { intro Hl. destruct (IL u Hl) as [h1 h2]. split. lra. rewrite Q0; auto. }
     rewrite EL,double_ok in Hu. change ((0,k0)::M++(T,kT)::List.rev (map (sym T) M)) with ([(0,k0)]++M++[(T,kT)]++List.rev (map (sym T) M)) in Hu. rewrite !in_app_iff in Hu.
     destruct Hu as [Hu|[Hu|[Hu|Hu]]]; try (apply IL'; rewrite EL; change ((0,k0)::M++[(T,kT)]) with ([(0,k0)]++M++[(T,kT)]); rewrite !in_app_iff; tauto).
     rewrite <- in_rev in Hu. apply in_map_iff in Hu. destruct Hu as [w [<- Hw]]. pose proof (IM w Hw) as Bw. unfold sym; simpl. split. lra. rewrite Q1 by lra. replace (2*T-(2*T-fst w)) with (fst w) by ring. apply IL. rewrite EL. right. apply in_or_app. now left.
   + intros t k. rewrite !TT,QP. apply typ_rot. pose proof (sin2_cos2 al) as K. unfold Rsqr in K. lra.
   + intros t k Ht Hk. rewrite TT in Hk. rewrite EL,double_ok. change ((0,k0)::M++(T,kT)::List.rev (map (sym T) M)) with ([(0,k0)]++M++[(T,kT)]++List.rev (map (sym T) M)). rewrite !in_app_iff.
     destruct (Rle_or_lt t T) as [h|h]. * rewrite Q0 in Hk by lra. pose proof (UN t k ltac:(lra) Hk) as I. rewrite EL in I. change ((0,k0)::M++[(T,kT)]) with ([(0,k0)]++M++[(T,kT)]) in I. rewrite !in_app_iff in I. tauto.
     * rewrite Q1 in Hk by lra. pose proof (UN (2*T-t) k ltac:(lra) Hk) as I. rewrite EL in I. right. right. right. rewrite <- in_rev. apply in_map_iff. exists (2*T-t,k). split. unfold sym; simpl. f_equal. ring. destruct I as [I|I]. injection I as I _. lra. apply in_app_or in I. destruct I as [I|[I|[]]]; auto. injection I as I _. lra. Qed.
End B.
