(* Si F prend une valeur negative et si le corps 3 n'est plus jamais au milieu, la solution reste bornee : impossible. *)
From Coq Require Import Reals ZArith Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot.
Require Import Mecanique Forme2 Etats2 Limite2 Continu2 Mouvement2 Croissance2 Perm2 Taille2 Borne2 Bornee2 Loin2.
Open Scope R_scope.
Section Demi.
Variable t0 ka a0 y0:R. Variable q:mouvement. Hypothesis KA:0<ka.
Hypothesis So : solution 1 1 1 t0 q.
Hypothesis C : forall t, t0<t -> impx 1 1 1 q t = 0 /\ impy 1 1 1 q t = 0 /\ moment 1 1 1 q t = 0 /\ energie 1 1 1 q t = -ka.
Hypothesis A0 : t0<a0.
Hypothesis T3 : forall t, a0<=t -> D12 q t<D13 q t+D23 q t.
Hypotheses (Y0:0<y0) (Fn : F2 q a0<= -y0).
Notation d := (d0 1 1 1 ka).
Let N := so_n _ _ _ _ _ So.
Lemma Fneg t : a0<=t -> F2 q t<= -y0.
Proof. intro Ht. assert (F2 q t<=F2 q a0). 2:lra. apply Ropp_le_cancel. apply (monte (fun t => -F2 q t) a0 t Ht). intros x Hx. assert (Hx0: t0<x) by lra. destruct (horloge2 t0 ka q KA N C x Hx0 (T3 x (proj1 Hx))) as [l [D L]]. exists (-l). split.
 - set (H := F2 q) in *. clearbody H. auto_derive. now exists l. rewrite (UD H x l D). ring.
 - assert (0<=kap*(D12 q x/sp_ q x^2)*(ka+F2 q x^2)). { destruct (tailles t0 q N x Hx0) as [[p1 _] _]. assert (Ps: 0<sp_ q x) by (destruct (tailles t0 q N x Hx0) as [[h1 h2] _]; lra). repeat apply Rmult_le_pos. apply Rlt_le,kap_p. lra. apply Rlt_le,Rinv_0_lt_compat; now apply pow_lt. pose proof (pow2_ge_0 (F2 q x)). lra. } lra. Qed.
Definition K0 := Rmax (KK 1 1 1 ka) (C1 ka/y0+1).
Definition K := K0+3*d.
Lemma Pd : 0<d. Proof. apply (p0 ka KA). Qed.
Lemma K0_p : KK 1 1 1 ka<=K0 /\ C1 ka/y0+1<=K0 /\ 3*d+1<=K0.
Proof. repeat split. apply Rmax_l. apply Rmax_r. eapply Rle_trans; [|apply Rmax_l]. unfold KK. destruct (p0 ka KA) as [h1 h5]. assert (0<27*CC 1 1 1 ka/(4*(1+1+1))) by (apply Rdiv_lt_0_compat; lra). lra. Qed.
(* la paire (1,2) serree, corps 3 loin : il se rapproche *)
Lemma approche t : a0<=t -> D12 q t<=d -> K0<=RR 1 1 q t -> RV 1 1 q t<0.
Proof. intros Ht H1 H2. destruct K0_p as [k1 [k2 k3]]. pose proof Pd as pd. destruct (Rlt_or_le (RV 1 1 q t) 0) as [|H3]; auto. exfalso.
 pose proof (loin t0 ka q KA N C t ltac:(lra) H1 ltac:(lra) ltac:(lra) H3) as L. pose proof (Fneg t Ht) as F. pose proof (C1_p ka KA) as c1.
 assert (R0: 0<RR 1 1 q t) by lra. assert (C1 ka/RR 1 1 q t<y0). { apply Rmult_lt_reg_r with (RR 1 1 q t); auto. replace (C1 ka/RR 1 1 q t*RR 1 1 q t) with (C1 ka) by (field; lra).
   apply Rlt_le_trans with (y0*(C1 ka/y0+1)). replace (y0*(C1 ka/y0+1)) with (C1 ka+y0) by (field; lra). lra. apply Rmult_le_compat_l; lra. }
 replace (-C1 ka/RR 1 1 q t) with (-(C1 ka/RR 1 1 q t)) in L by (unfold Rdiv; ring). lra. Qed.
Lemma F1 : fait (sp_ q) (D12 q) t0 d K0.
Proof. apply (fait_mon _ _ _ _ (KK 1 1 1 ka)). apply K0_p. apply fait12; auto; lra. Qed.
Lemma F2' : fait (sp_ q) (D13 q) t0 d K0.
Proof. apply (fait_mon _ _ _ _ (KK 1 1 1 ka)). apply K0_p. apply (fait_ext (sp_ (sw23 q)) (sp_ q) (D12 (sw23 q)) (D13 q) t0 d d); auto. apply ssp23.
 apply fait12; auto; try lra. now apply ssw23. intros t Ht. destruct (C t Ht) as [c1 [c2 [c3 c4]]]. unfold impx,impy,moment,energie,cinetique,potentiel,D12,D13,D23 in *; simpl in *. rewrite (ds (x3 q t) (y3 q t) (x2 q t) (y2 q t)). repeat split; try lra; try (rewrite <- c4; unfold Rdiv; ring). Qed.
Lemma F3' : fait (sp_ q) (D23 q) t0 d K0.
Proof. apply (fait_mon _ _ _ _ (KK 1 1 1 ka)). apply K0_p. apply (fait_ext (sp_ (sw23 (sw12 q))) (sp_ q) (D12 (sw23 (sw12 q))) (D23 q) t0 d d); auto. intro; rewrite ssp23; apply ssp12.
 apply fait12; auto; try lra. now apply ssw23,ssw12. intros t Ht. destruct (C t Ht) as [c1 [c2 [c3 c4]]]. unfold impx,impy,moment,energie,cinetique,potentiel,D12,D13,D23 in *; simpl in *. rewrite (ds (x3 q t) (y3 q t) (x1 q t) (y1 q t)),(ds (x2 q t) (y2 q t) (x1 q t) (y1 q t)). repeat split; try lra; try (rewrite <- c4; unfold Rdiv; ring). Qed.
Lemma P1 t : t0<t -> D12 q t<=d \/ D13 q t<=d \/ D23 q t<=d.
Proof. intros Ht. pose proof Pd as pd. destruct (Rle_or_lt (D12 q t) d) as [|h1]; auto. destruct (Rle_or_lt (D13 q t) d) as [|h2]; auto. destruct (Rle_or_lt (D23 q t) d) as [|h3]; auto. exfalso.
 destruct (C t Ht) as [_ [_ [_ c4]]]. unfold energie in c4. pose proof (cin0 q t). assert (potentiel 1 1 1 q t<ka). 2:lra.
 assert (E: ka = 1*1/d+1*1/d+1*1/d) by (unfold d0; field; lra). rewrite E at 1. unfold potentiel,Rdiv. repeat apply Rplus_lt_compat; apply Rmult_lt_compat_l; try lra; apply Rinv_lt_contravar; auto; apply Rmult_lt_0_compat; lra. Qed.
Definition paire r := r = D12 q \/ r = D13 q \/ r = D23 q.
Lemma P2 r : paire r -> forall a b, t0<a -> a<=b -> (forall x, a<=x<=b -> K<=sp_ q x) -> r a<=d -> forall x, a<=x<=b -> r x<=d.
Proof. intros Hr a b Ha Hab HK Ra x Hx. pose proof Pd as pd. destruct K0_p as [_ [_ k3]]. destruct (Rle_or_lt (r x) d) as [|h]; auto. exfalso.
 assert (Z: forall y, a<=y<=b -> r y<=d \/ 2*d<=r y). { intros y Hy. pose proof (HK y Hy) as k. pose proof (tri3 q y) as [t1 [t2 t3]]. pose proof (P1 y ltac:(lra)) as p. unfold sp_,K in k. destruct Hr as [->|[->| ->]]; lra. }
 assert (Cr: forall y, a<=y<=x -> continuous r y). { intros y Hy. destruct (cs_ 1 1 1 t0 q So y ltac:(lra)) as [k1 [k2 k4]]. destruct Hr as [->|[->| ->]]; auto. }
 destruct (Z x Hx) as [|h2]; [lra|]. destruct (ivt r a x (3/2*d)) as [y [Hy Ey]]; auto; try lra. destruct (Z y ltac:(lra)); lra. Qed.
Lemma P3 t : t0<t -> exists r, paire r /\ r t<=d /\ fait (sp_ q) r t0 d K0.
Proof. intro Ht. destruct (P1 t Ht) as [h|[h|h]]; [exists (D12 q)|exists (D13 q)|exists (D23 q)]; repeat split; auto; unfold paire; auto using F1,F2',F3'. Qed.
(* montee limitee : pendant une excursion ou f croit au plus lineairement, s reste sous une borne qui ne depend que de Fa et V *)
Definition limite (r:R->R) (f:R->R) := forall V Fa, 0<V -> 0<Fa -> exists Mx, forall al t, a0<=al<=t -> r al<=d -> (forall x, al<=x<=t -> K<=sp_ q x) -> (forall x, al<=x<=t -> f x<=Fa+V*(x-al)) -> sp_ q t<=Mx.
Lemma limite_log r f : r = D13 q \/ r = D23 q -> (forall t, t0<t -> r t<=d -> sp_ q t-3/2*d<=f t<=sp_ q t+d) -> limite r f.
Proof. intros Hr H2 V Fa PV PF. pose proof Pd as pd. destruct K0_p as [_ [_ k3]]. set (B := Fa+3/2*d). assert (PB: 0<B) by (unfold B; lra). exists (exp (ln B+2*V*Gam ka)). intros al t Hal Ral HK Hf.
 assert (Hr': paire r) by (unfold paire; tauto). assert (S0: forall x, al<=x<=t -> r x<=d) by (apply (P2 r Hr' al t); auto; lra).
 assert (S1: forall x, al<=x<=t -> sp_ q x<=B+V*(x-al)) by (intros x Hx; pose proof (proj1 (H2 x ltac:(lra) (S0 x Hx))); pose proof (Hf x Hx); unfold B; lra).
 assert (Q: G2 ka q al-/(2*V)*ln (B+V*(al-al))<=G2 ka q t-/(2*V)*ln (B+V*(t-al))).
 { apply (monte (fun t => G2 ka q t-/(2*V)*ln (B+V*(t-al))) al t (proj2 Hal)). intros x Hx. assert (Hx0: t0<x) by lra. destruct (dG2 t0 ka q KA N C x Hx0 (T3 x ltac:(lra))) as [g [Dg Lg]].
   assert (Px: 0<B+V*(x-al)) by (assert (0<=V*(x-al)) by (apply Rmult_le_pos; lra); lra). exists (g-/(2*(B+V*(x-al)))). split.
   - auto_derive. { split; [now exists g|auto]. } rewrite (UD (G2 ka q) x g Dg). field. lra.
   - pose proof (HK x Hx) as k. unfold K in k. pose proof (S1 x Hx) as s1. pose proof (S0 x Hx) as s0. destruct (tri3 q x) as [u1 [u2 u3]]. destruct (tailles t0 q N x Hx0) as [[p1 q1] [[p2 q2] [p3 q3]]].
     assert (h: sp_ q x-d<=D12 q x) by (unfold sp_ in *; destruct Hr as [->| ->]; lra). set (s := sp_ q x) in *. assert (Ps: 0<s) by lra.
     assert (/(2*(B+V*(x-al)))<=D12 q x/s^2). 2:lra. apply Rle_trans with (/(2*s)). apply Rinv_le_contravar; lra. apply Rmult_le_reg_r with (s^2). now apply pow_lt. replace (D12 q x/s^2*s^2) with (D12 q x) by (field; lra). replace (/(2*s)*s^2) with (s/2) by (field; lra). lra. }
 replace (B+V*(al-al)) with B in Q by ring. pose proof (G2_b ka q KA al t) as GB. pose proof (S1 t ltac:(lra)) as s1. assert (Pt: 0<B+V*(t-al)) by (assert (0<=V*(t-al)) by (apply Rmult_le_pos; lra); lra).
 apply Rle_trans with (B+V*(t-al)); auto. rewrite <- (exp_ln (B+V*(t-al)) Pt).
 assert (L: ln (B+V*(t-al))<=ln B+2*V*Gam ka). { apply Rmult_le_reg_l with (/(2*V)). apply Rinv_0_lt_compat; lra. replace (/(2*V)*(ln B+2*V*Gam ka)) with (/(2*V)*ln B+Gam ka) by (field; lra). lra. }
 destruct (Req_dec (ln (B+V*(t-al))) (ln B+2*V*Gam ka)) as [->|]; [lra|]. apply Rlt_le,exp_increasing. lra. Qed.
Lemma limite_12 : limite (D12 q) (RR 1 1 q).
Proof. intros V Fa PV PF. pose proof Pd as pd. exists (Fa+3/2*d). intros al t Hal Ral HK Hf.
 assert (Hr': paire (D12 q)) by (unfold paire; tauto). assert (S0: forall x, al<=x<=t -> D12 q x<=d) by (apply (P2 _ Hr' al t); auto; lra).
 assert (H2: forall x, al<=x<=t -> sp_ q x-3/2*d<=RR 1 1 q x). { intros x Hx. destruct (proche 1 1 q Rlt_0_1 Rlt_0_1 x) as [[A1 A2] [A3 A4]]. pose proof (nc12 _ _ _ _ _ (N x ltac:(lra))). pose proof (S0 x Hx). unfold sp_. lra. }
 assert (M: RR 1 1 q t<=RR 1 1 q al). { apply Ropp_le_cancel. apply (monte (fun t => -RR 1 1 q t) al t (proj2 Hal)). intros x Hx. assert (Hx0: t0<x) by lra. pose proof (HK x Hx) as k. unfold K in k. pose proof (H2 x Hx). destruct K0_p as [_ [_ k3]].
   pose proof (approche x ltac:(lra) (S0 x Hx) ltac:(lra)) as g. pose proof (dRR 1 1 1 t0 q Rlt_0_1 Rlt_0_1 N x Hx0 ltac:(lra)) as D. exists (-RV 1 1 q x). split; [|lra]. auto_derive. now eexists; exact D. rewrite (UD _ _ _ D). ring. }
 pose proof (Hf al ltac:(lra)) as h. replace (Fa+V*(al-al)) with Fa in h by ring. pose proof (H2 t ltac:(lra)). lra. Qed.
Lemma limite_ex r : paire r -> exists (f g h:R->R) (A:R), 0<A /\ (forall t, t0<t -> r t<=d -> sp_ q t-3/2*d<=f t<=sp_ q t+d) /\ (forall t, t0<t -> r t<=d -> K0<=f t -> is_derive f t (g t) /\ is_derive g t (h t) /\ -A/f t^2<=h t<=0 /\ 0<f t) /\ limite r f.
Proof. intros [->|[->| ->]].
 - exists (RR 1 1 q),(RV 1 1 q),(RA 1 1 1 q),(4*(1+1+1)). split; [lra|]. destruct K0_p as [k1 _]. split; [|split; [|apply limite_12]].
   + intros t Ht H. destruct (proche 1 1 q Rlt_0_1 Rlt_0_1 t) as [[A1 A2] [A3 A4]]. pose proof (nc12 _ _ _ _ _ (N t Ht)). unfold sp_. lra.
   + intros t Ht H1 H2. destruct (bornes 1 1 1 t0 ka q Rlt_0_1 Rlt_0_1 Rlt_0_1 KA N (fun t H => proj1 (C t H)) (fun t H => proj1 (proj2 (C t H))) (fun t H => proj1 (proj2 (proj2 (C t H)))) (fun t H => proj2 (proj2 (proj2 (C t H)))) t Ht H1 ltac:(lra)) as [B1 B2].
     split; [|split; [|split]]; auto. apply (dRR 1 1 1 t0 q Rlt_0_1 Rlt_0_1 N); auto. apply (dRV 1 1 1 t0 q Rlt_0_1 Rlt_0_1 N); auto.
 - destruct F2' as (f&g&h&A&PA&H2&H3). exists f,g,h,A. split; auto. split; auto. split; auto. apply limite_log; auto.
 - destruct F3' as (f&g&h&A&PA&H2&H3). exists f,g,h,A. split; auto. split; auto. split; auto. apply limite_log; auto. Qed.
Theorem reste_borne : exists a M, a0<=a /\ forall t, a<=t -> sp_ q t<=M.
Proof. pose proof Pd as pd. destruct K0_p as [k1 [k2 k3]].
 destruct (classic (exists a, a0<=a /\ forall t, a<=t -> K<=sp_ q t)) as [[a [Ha HK]]|NE].
 - destruct (P3 a ltac:(lra)) as [r [Hr [Ra _]]]. destruct (limite_ex r Hr) as (f&g&h&A&PA&H2&H3&L).
   assert (S0: forall t, a<=t -> r t<=d) by (intros t Ht; apply (P2 r Hr a t); auto; try lra; intros; apply HK; lra).
   assert (S1: forall t, a<=t -> K0<=f t) by (intros t Ht; pose proof (proj1 (H2 t ltac:(lra) (S0 t Ht))); pose proof (HK t Ht); unfold K in *; lra).
   pose proof (Rabs_pos (g a)) as ga. pose proof (S1 a (Rle_refl a)) as fa. destruct (L (Rabs (g a)+1) (f a) ltac:(lra) ltac:(lra)) as [Mx HM]. exists a,Mx. split; auto. intros t Ht. apply (HM a t); auto; try lra. intros; apply HK; lra.
   intros x Hx. pose proof (fuite f g h a x (proj1 Hx)) as Fu. assert (f x<=f a+Rabs (g a)*(x-a)). { apply Fu. intros z Hz. destruct (H3 z ltac:(lra) (S0 z Hz) (S1 z Hz)) as [q1 [q2 [q3 _]]]. split; [exact q1|split; [exact q2|lra]]. }
   replace ((Rabs (g a)+1)*(x-a)) with (Rabs (g a)*(x-a)+(x-a)) by ring. lra.
 - assert (Re: forall a, a0<=a -> exists t, a<=t /\ sp_ q t<K). { intros a Ha. apply NNPP. intro no. apply NE. exists a. split; auto. intros t Ht. destruct (Rle_or_lt K (sp_ q t)); auto. exfalso. apply no. now exists t. }
   destruct (Re a0 (Rle_refl a0)) as [a [Ha Sa]].
   assert (W: forall r, paire r -> exists Mx, forall al t be, a<=al -> al<t<be -> r al<=d -> sp_ q al=K -> sp_ q be=K -> (forall x, al<=x<=be -> K<=sp_ q x) -> sp_ q t<=Mx).
   { intros r Hr. destruct (limite_ex r Hr) as (f&g&h&A&PA&H2&H3&L). set (V := sqrt (2*A/K0)). assert (V0: 0<=V) by apply sqrt_pos. destruct (L (V+1) (K+d) ltac:(lra) ltac:(unfold K; lra)) as [Mx HM]. exists Mx. intros al t be Hal Ht Ral E1 E2 HK.
     assert (S0: forall x, al<=x<=be -> r x<=d) by (apply (P2 r Hr al be); auto; lra).
     assert (S1: forall x, al<=x<=be -> K0<=f x) by (intros x Hx; pose proof (proj1 (H2 x ltac:(lra) (S0 x Hx))); pose proof (HK x Hx); unfold K in *; lra).
     assert (fal: f al<=K+d) by (rewrite <- E1; apply (H2 al); [lra|apply S0; lra]). assert (fbe: f be<=K+d) by (rewrite <- E2; apply (H2 be); [lra|apply S0; lra]).
     apply (HM al t); auto; try lra. intros; apply HK; lra. intros x Hx. destruct (Req_dec al x) as [<-|NEx]. replace ((V+1)*(al-al)) with 0 by ring; lra.
     assert (Ex: f x<=K+d+V*(x-al)). { apply (excursion f g h A K0 PA ltac:(lra) al x be (K+d) ltac:(lra)); auto. intros z Hz. destruct (H3 z ltac:(lra) (S0 z Hz) (S1 z Hz)) as [q1 [q2 [q3 _]]]. auto. }
     replace ((V+1)*(x-al)) with (V*(x-al)+(x-al)) by ring. lra. }
   destruct (W (D12 q)) as [m1 w1]; [unfold paire; tauto|]. destruct (W (D13 q)) as [m2 w2]; [unfold paire; tauto|]. destruct (W (D23 q)) as [m3 w3]; [unfold paire; tauto|].
   exists a,(Rmax K (Rmax m1 (Rmax m2 m3))). split; auto. intros t Ht. destruct (Rle_or_lt (sp_ q t) K) as [h|h]. eapply Rle_trans; [exact h|apply Rmax_l].
   eapply Rle_trans; [|apply Rmax_r]. assert (Hat: a<t) by (destruct (Req_dec a t) as [<-|]; lra).
   destruct (dernier (sp_ q) K a t Hat) as [al [B1 [B2 B3]]]; [intros; apply (csp 1 1 1 t0 q So); lra|lra|auto|].
   destruct (Re t ltac:(lra)) as [b [Hb Sb]]. assert (Htb: t<b) by (destruct (Req_dec t b) as [<-|]; lra).
   destruct (premier (sp_ q) K t b Htb) as [be [D1 [D2 D3]]]; [intros; apply (csp 1 1 1 t0 q So); lra|lra|auto|].
   assert (HK: forall x, al<=x<=be -> K<=sp_ q x) by (intros x Hx; destruct (Rle_or_lt x t); [apply B3; lra|apply D3; lra]).
   assert (alt: al<t) by lra. destruct (P1 al ltac:(lra)) as [h'|[h'|h']].
   + eapply Rle_trans; [apply (w1 al t be); auto; lra|apply Rmax_l]. + eapply Rle_trans; [apply (w2 al t be); auto; lra|eapply Rle_trans; [apply Rmax_l|apply Rmax_r]]. + eapply Rle_trans; [apply (w3 al t be); auto; lra|eapply Rle_trans; [apply Rmax_r|apply Rmax_r]]. Qed.
Theorem demi : False.
Proof. destruct reste_borne as [a [M [Ha HM]]]. apply (bornee_impossible t0 ka a M q KA N C); auto; try lra. intros; apply T3; lra. Qed.
End Demi.
