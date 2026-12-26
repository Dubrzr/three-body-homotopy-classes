(* Deux fonctions derivables recollees : si chacune avance assez vite la ou elle sert, le recollement avance assez vite *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Open Scope R_scope.
Lemma der_eps (f:R->R) t l e : is_derive f t l -> 0<e -> exists d, 0<d /\ forall s, Rabs (s-t)<d -> Rabs (f s-f t-l*(s-t))<=e*Rabs (s-t).
Proof. intros H E. apply is_derive_Reals in H. destruct (H e E) as [d Hd]. exists d. split. apply cond_pos. intros s Hs. destruct (Req_dec s t) as [->|N]. replace (f t-f t-l*(t-t)) with 0 by ring. rewrite Rabs_R0. apply Rmult_le_pos; [lra|apply Rabs_pos].
 specialize (Hd (s-t) ltac:(lra) Hs). replace (t+(s-t)) with s in Hd by ring. assert (P: 0<Rabs (s-t)) by (apply Rabs_pos_lt; lra). replace (f s-f t-l*(s-t)) with (((f s-f t)/(s-t)-l)*(s-t)) by (field; lra). rewrite Rabs_mult. apply Rmult_le_compat_r; lra. Qed.
Lemma cont_eps (f:R->R) t e : continuous f t -> 0<e -> exists d, 0<d /\ forall s, Rabs (s-t)<d -> Rabs (f s-f t)<e.
Proof. intros C E. destruct (proj1 (filterlim_locally f (f t)) C (mkposreal e E)) as [d Hd]. exists d. split. apply cond_pos. intros s Hs. now apply Hd. Qed.
Section C.
Variables (f g phi:R->R)(a b c:R). Hypothesis ab : a<=b.
Hypothesis Cphi : forall t, a<=t<=b -> continuous phi t.
Hypothesis Hf : forall t, a<=t<=b -> phi t<=0 -> exists e, is_derive f t e /\ c<=e.
Hypothesis Hg : forall t, a<=t<=b -> 0<=phi t -> exists e, is_derive g t e /\ c<=e.
Hypothesis Eq : forall t, a<=t<=b -> phi t = 0 -> f t = g t.
Definition Rec t := if Rle_dec (phi t) 0 then f t else g t.
(* pres de t, Rec est f ou g, et vaut comme elles en t *)
Lemma pres t k : a<=t<=b -> (forall e, phi t<=0 -> is_derive f t e -> k<=e) -> (forall e, 0<=phi t -> is_derive g t e -> k<=e) -> forall eps, 0<eps -> exists d, 0<d /\ exists K, 0<=K /\ forall s, a<=s<=b -> Rabs (s-t)<d -> Rabs (Rec s-Rec t)<=K*Rabs (s-t) /\ (t<=s -> (k-eps)*(s-t)<=Rec s-Rec t).
Proof. intros Ht Kf Kg eps E.
 assert (loc: forall (u:R->R) l, is_derive u t l -> k<=l -> exists d, 0<d /\ exists K, 0<=K /\ forall s, Rabs (s-t)<d -> Rabs (u s-u t)<=K*Rabs (s-t) /\ (t<=s -> (k-eps)*(s-t)<=u s-u t)).
 { intros u l D L. destruct (der_eps u t l eps D E) as [d [d0 Hd]]. exists d. split; auto. exists (Rabs l+eps). split. pose proof (Rabs_pos l). lra. intros s Hs. specialize (Hd s Hs). split.
   - replace (u s-u t) with ((u s-u t-l*(s-t))+l*(s-t)) by ring. eapply Rle_trans. apply Rabs_triang. rewrite Rabs_mult. lra.
   - intro T. rewrite (Rabs_right (s-t)) in Hd by lra. pose proof (Rle_abs (-(u s-u t-l*(s-t)))) as Q. rewrite Rabs_Ropp in Q. assert (0<=(l-k)*(s-t)) by (apply Rmult_le_pos; lra). lra. }
 destruct (Rtotal_order (phi t) 0) as [N|[Z|P]].
 - destruct (Hf t Ht ltac:(lra)) as [e [D _]]. destruct (loc f e D (Kf e ltac:(lra) D)) as [d [d0 [K [K0 Hd]]]]. destruct (cont_eps phi t (-phi t) (Cphi t Ht) ltac:(lra)) as [d' [d1 Hd']]. exists (Rmin d d'). split. now apply Rmin_glb_lt. exists K. split; auto. intros s Hs Hst.
   pose proof (Rmin_l d d'). pose proof (Rmin_r d d'). specialize (Hd' s ltac:(lra)). apply Rabs_def2 in Hd'. unfold Rec. destruct (Rle_dec (phi s) 0); [|lra]. destruct (Rle_dec (phi t) 0); [|lra]. apply Hd. lra.
 - destruct (Hf t Ht ltac:(lra)) as [e [D _]]. destruct (Hg t Ht ltac:(lra)) as [e' [D' _]]. destruct (loc f e D (Kf e ltac:(lra) D)) as [d [d0 [K [K0 Hd]]]]. destruct (loc g e' D' (Kg e' ltac:(lra) D')) as [d' [d1 [K' [K1 Hd']]]]. exists (Rmin d d'). split. now apply Rmin_glb_lt. exists (K+K'). split. lra. intros s Hs Hst.
   pose proof (Rmin_l d d'). pose proof (Rmin_r d d'). destruct (Hd s ltac:(lra)) as [A1 A2]. destruct (Hd' s ltac:(lra)) as [B1 B2]. pose proof (Eq t Ht Z) as Et. pose proof (Rabs_pos (s-t)). assert (0<=K*Rabs (s-t)) by (apply Rmult_le_pos; auto). assert (0<=K'*Rabs (s-t)) by (apply Rmult_le_pos; auto). rewrite Rmult_plus_distr_r.
   unfold Rec. destruct (Rle_dec (phi t) 0); [|lra]. destruct (Rle_dec (phi s) 0). split; [lra|exact A2]. rewrite Et. split; [lra|exact B2].
 - destruct (Hg t Ht ltac:(lra)) as [e [D _]]. destruct (loc g e D (Kg e ltac:(lra) D)) as [d [d0 [K [K0 Hd]]]]. destruct (cont_eps phi t (phi t) (Cphi t Ht) ltac:(lra)) as [d' [d1 Hd']]. exists (Rmin d d'). split. now apply Rmin_glb_lt. exists K. split; auto. intros s Hs Hst.
   pose proof (Rmin_l d d'). pose proof (Rmin_r d d'). specialize (Hd' s ltac:(lra)). apply Rabs_def2 in Hd'. unfold Rec. destruct (Rle_dec (phi s) 0); [lra|]. destruct (Rle_dec (phi t) 0); [lra|]. apply Hd. lra. Qed.
Lemma uniq (u:R->R) t e e' : is_derive u t e -> is_derive u t e' -> e = e'. Proof. intros A B. rewrite <- (is_derive_unique u t e A). now apply is_derive_unique. Qed.
Lemma presc t eps : a<=t<=b -> 0<eps -> exists d, 0<d /\ exists K, 0<=K /\ forall s, a<=s<=b -> Rabs (s-t)<d -> Rabs (Rec s-Rec t)<=K*Rabs (s-t) /\ (t<=s -> (c-eps)*(s-t)<=Rec s-Rec t).
Proof. intros Ht E. apply pres; auto. intros e N D. destruct (Hf t Ht N) as [e' [D' L]]. now rewrite (uniq f t e e' D D'). intros e N D. destruct (Hg t Ht N) as [e' [D' L]]. now rewrite (uniq g t e e' D D'). Qed.
Theorem recolle : c*(b-a)<=Rec b-Rec a.
Proof. apply Rnot_lt_le. intro N. set (eta := (c*(b-a)-(Rec b-Rec a))/(2*(b-a+1))). assert (e0: 0<eta) by (apply Rdiv_lt_0_compat; lra).
 assert (Q: (c-eta)*(b-a)<=Rec b-Rec a). 2:{ assert (eta*(b-a)<c*(b-a)-(Rec b-Rec a)); [|lra]. set (X := c*(b-a)-(Rec b-Rec a)) in *. assert (X0: 0<X) by (unfold X; lra). unfold eta. replace (X/(2*(b-a+1))*(b-a)) with (X*((b-a)/(2*(b-a+1)))) by (field; lra). rewrite <- (Rmult_1_r X) at 2. apply Rmult_lt_compat_l; auto. apply (Rmult_lt_reg_r (2*(b-a+1))). lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 set (E := fun t => a<=t<=b /\ forall s, a<=s<=t -> (c-eta)*(s-a)<=Rec s-Rec a). destruct (completeness E) as [u [Hu1 Hu2]]. exists b. intros t [Ht _]. lra. exists a. split. lra. intros s Hs. replace s with a by lra. lra.
 assert (au: a<=u) by (apply Hu1; split; [lra|intros s Hs; replace s with a by lra; lra]). assert (ub: u<=b) by (apply Hu2; intros t [Ht _]; lra).
 assert (B: forall t, a<=t<u -> (c-eta)*(t-a)<=Rec t-Rec a). { intros t Ht. apply NNPP. intro K. assert (u<=t); [|lra]. apply Hu2. intros s [Hs Ks]. apply Rnot_lt_le. intro L. apply K. apply Ks. lra. }
 assert (G: (c-eta)*(u-a)<=Rec u-Rec a). { apply Rnot_lt_le. intro K. set (x := (c-eta)*(u-a)-(Rec u-Rec a)) in *. assert (x0: 0<x) by (unfold x; lra). destruct (Rle_lt_dec u a) as [W|W]. replace u with a in * by lra. unfold x in x0. lra.
   destruct (presc u 1 ltac:(lra) ltac:(lra)) as [d [d0 [L [L0 Hd]]]]. set (m := L+Rabs (c-eta)+1). assert (m0: 0<m) by (unfold m; pose proof (Rabs_pos (c-eta)); lra). set (dd := Rmin (d/2) (Rmin (u-a) (x/(2*m)))). assert (D0: 0<dd) by (unfold dd; repeat apply Rmin_glb_lt; try lra; apply Rdiv_lt_0_compat; lra).
   assert (D1: dd<=d/2) by apply Rmin_l. assert (D2: dd<=u-a) by (eapply Rle_trans; [apply Rmin_r|apply Rmin_l]). assert (D3: dd<=x/(2*m)) by (eapply Rle_trans; [apply Rmin_r|apply Rmin_r]). pose proof (B (u-dd) ltac:(lra)) as Bs. destruct (Hd (u-dd) ltac:(lra)) as [H1 _]. replace (u-dd-u) with (-dd) by ring. rewrite Rabs_Ropp,Rabs_right; lra.
   replace (u-dd-u) with (-dd) in H1 by ring. rewrite Rabs_Ropp,(Rabs_right dd) in H1 by lra. pose proof (Rle_abs (Rec (u-dd)-Rec u)). pose proof (Rle_abs (-(c-eta))) as Q1. rewrite Rabs_Ropp in Q1. pose proof (Rle_abs (c-eta)). assert (m*dd<=x/2). { apply (Rmult_le_compat_l m) in D3; [|lra]. replace (m*(x/(2*m))) with (x/2) in D3 by (field; lra). exact D3. }
   assert ((c-eta)*dd<=Rabs (c-eta)*dd) by (apply Rmult_le_compat_r; lra). unfold m in H2. unfold x in *. lra. }
 destruct ub as [ub| ->]; [|exact G]. exfalso. destruct (presc u eta ltac:(lra) e0) as [d [d0 [L [L0 Hd]]]]. set (v := Rmin b (u+d/2)). assert (v1: u<v) by (unfold v; apply Rmin_glb_lt; lra). assert (v2: v<=b) by apply Rmin_l. assert (v3: v<=u+d/2) by apply Rmin_r.
 assert (Ev: E v). { split. lra. intros s Hs. destruct (Rlt_dec s u) as [K|K]. apply B. lra. destruct (Hd s ltac:(lra)) as [_ H1]. rewrite Rabs_right; lra. specialize (H1 ltac:(lra)). lra. } specialize (Hu1 v Ev). lra. Qed.
End C.
