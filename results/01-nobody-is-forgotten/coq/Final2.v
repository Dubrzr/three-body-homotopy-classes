(* Trois masses egales, moment cinetique nul : aucun des trois corps ne peut etre oublie. *)
From Coq Require Import Reals ZArith Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot.
Require Import Mecanique Forme2 Etats2 Limite2 Continu2 Mouvement2 Croissance2 Perm2 Taille2 Borne2 Bornee2 Loin2 Globale2.
Open Scope R_scope.
(* une solution definie pour tout temps, sans collision, de moment cinetique nul et d'energie negative *)
Definition solution_globale m1 m2 m3 q := forall t0, solution m1 m2 m3 t0 q.
(* ---- renversement du temps ---- *)
Definition rev q := Mv (fun t => x1 q (-t)) (fun t => y1 q (-t)) (fun t => x2 q (-t)) (fun t => y2 q (-t)) (fun t => x3 q (-t)) (fun t => y3 q (-t))
  (fun t => -vx1 q (-t)) (fun t => -vy1 q (-t)) (fun t => -vx2 q (-t)) (fun t => -vy2 q (-t)) (fun t => -vx3 q (-t)) (fun t => -vy3 q (-t)).
Lemma d_rev (f:R->R) t l : is_derive f (-t) l -> is_derive (fun t => f (-t)) t (-l).
Proof. intro H. auto_derive. now exists l. rewrite (UD f (-t) l H). ring. Qed.
Lemma d_rev' (f:R->R) t l : is_derive f (-t) l -> is_derive (fun t => -f (-t)) t l.
Proof. intro H. auto_derive. now exists l. rewrite (UD f (-t) l H). ring. Qed.
Lemma nrev m1 m2 m3 q t : newton m1 m2 m3 q (-t) -> newton m1 m2 m3 (rev q) t.
Proof. intros [h1 h2 h3 a b c d e f g h i j k l]. constructor; unfold D12,D13,D23 in *; simpl; auto; try (apply d_rev; assumption); try (apply d_rev'; assumption). Qed.
Lemma F2rev q t : F2 (rev q) t = -F2 q (-t).
Proof. rewrite !vF_eq. set (e := es 1 1 q (-t)). set (e' := es 1 1 (rev q) t).
 assert (E1: R12 e' = R12 e) by reflexivity. assert (E2: R13 e' = R13 e) by reflexivity. assert (E3: R23 e' = R23 e) by reflexivity. rewrite E1,E2,E3.
 assert (A1: va12 e' = -va12 e) by (unfold va12,e,e'; simpl; ring). assert (A2: va13 e' = -va13 e) by (unfold va13,e,e'; simpl; ring). assert (A3: vb12 e' = -vb12 e) by (unfold vb12,e,e'; simpl; ring).
 assert (A4: vb23 e' = -vb23 e) by (unfold vb23,gx,gy,e,e'; simpl; ring). assert (A5: vc13 e' = -vc13 e) by (unfold vc13,rx,ry,e,e'; simpl; ring). assert (A6: vc23 e' = -vc23 e) by (unfold vc23,rx,ry,gx,gy,e,e'; simpl; ring).
 rewrite A1,A2,A3,A4,A5,A6. unfold FV,Fw,wA,wB,Q3,Pval,Rdiv. ring. Qed.
Lemma srev m1 m2 m3 q : 0<m1->0<m2->0<m3-> solution_globale m1 m2 m3 q -> solution_globale m1 m2 m3 (rev q).
Proof. intros M1 M2 M3 S t0. destruct (constantes m1 m2 m3 (-t0-2) q (S (-t0-2))) as [ka [KA C]]. constructor. intros t Ht. apply nrev. apply (so_n _ _ _ _ _ (S (-t-1))). lra.
 exists (t0+1). split. lra. destruct (C (-(t0+1)) ltac:(lra)) as [c1 [c2 [c3 c4]]]. unfold impx,impy,moment,energie,cinetique,potentiel,D12,D13,D23 in *; simpl in *. repeat split; lra. Qed.
(* ---- alignement de type 3 <-> D12 = D13+D23 ---- *)
Lemma pas3 m1 m2 m3 q t : newton m1 m2 m3 q t -> ~ type 3 q t -> D12 q t<D13 q t+D23 q t.
Proof. intros [c12 c13 c23 _ _ _ _ _ _ _ _ _ _ _ _] H. destruct (tri3 q t) as [t1 _]. destruct (Req_dec (D12 q t) (D13 q t+D23 q t)) as [e|]; [|lra]. exfalso. apply H. simpl. unfold D12,D13,D23 in *.
 rewrite (ds (x1 q t) (y1 q t) (x3 q t) (y3 q t)),(ds (x2 q t) (y2 q t) (x3 q t) (y3 q t)) in *. apply egal_entre; auto. Qed.
(* ---- masses egales a 1 : theoreme global pour le corps 3 ---- *)
Theorem globale3 q : solution_globale 1 1 1 q -> exists t, type 3 q t.
Proof. intro So. apply NNPP. intro no. assert (T3: forall t, D12 q t<D13 q t+D23 q t) by (intro t; apply (pas3 1 1 1); [apply (so_n _ _ _ _ _ (So (t-1))); lra|intro h; apply no; now exists t]).
 destruct (constantes 1 1 1 (-2) q (So (-2))) as [ka [KA C]]. pose proof (so_n _ _ _ _ _ (So (-2))) as N.
 destruct (Rlt_or_le (F2 q 1) 0) as [h|h].
 - apply (demi (-2) ka 1 (-F2 q 1) q KA (So (-2)) C); auto; lra.
 - assert (P: 0<F2 q 0).
   { destruct (mvt (F2 q) (Derive (F2 q)) 0 1) as [c [Hc E]]; [lra| |].
     - intros x Hx. destruct (horloge2 (-2) ka q KA N C x ltac:(lra) (T3 x)) as [l [D _]]. apply Derive_correct. now exists l.
     - destruct (horloge2 (-2) ka q KA N C c ltac:(lra) (T3 c)) as [l [D L]]. assert (K: Derive (F2 q) c = l) by (apply is_derive_unique; exact D). rewrite K in E.
       assert (0<kap*(D12 q c/sp_ q c^2)*(ka+F2 q c^2)). { destruct (tailles (-2) q N c ltac:(lra)) as [[p1 p2] _]. repeat apply Rmult_lt_0_compat. apply kap_p. lra. apply Rinv_0_lt_compat, pow_lt; lra. pose proof (pow2_ge_0 (F2 q c)). lra. } lra. }
   pose proof (srev 1 1 1 q Rlt_0_1 Rlt_0_1 Rlt_0_1 So) as So'. destruct (constantes 1 1 1 (-2) (rev q) (So' (-2))) as [ka' [KA' C']].
   apply (demi (-2) ka' 0 (F2 q 0) (rev q) KA' (So' (-2)) C'); auto; try lra. intros t _. exact (T3 (-t)). rewrite F2rev,Ropp_0. lra. Qed.
(* ---- solutions bornees ; la condition sur l'energie est alors automatique ---- *)
Record sol_nulle (m1 m2 m3 t0:R) (q:mouvement) : Prop := Sn {
 sn_n : forall t, t0<t -> newton m1 m2 m3 q t;
 sn_0 : exists t, t0<t /\ impx m1 m2 m3 q t = 0 /\ impy m1 m2 m3 q t = 0 /\ moment m1 m2 m3 q t = 0 }.
Definition bornee (t0:R) (q:mouvement) := exists a M, t0<a /\ forall t, a<=t -> D12 q t<=M /\ D13 q t<=M /\ D23 q t<=M.
Lemma sn_sol t0 q : sol_nulle 1 1 1 t0 q -> bornee t0 q -> solution 1 1 1 t0 q.
Proof. intros [N [u [Hu [H1 [H2 H3]]]]] [a [M [Ha HM]]]. constructor; auto. exists u. repeat split; auto.
 apply (bornee_neg t0 (energie 1 1 1 q u) a (3/2*M) q N); auto. 2: intros t Ht; destruct (HM t Ht) as [b1 [b2 b3]]; unfold sp_; lra.
 intros t Ht. repeat split. rewrite <- H1. now apply (c_px 1 1 1 t0). rewrite <- H2. now apply (c_py 1 1 1 t0). now apply (c_E 1 1 1 t0). Qed.
Theorem bornee3 t0 q : sol_nulle 1 1 1 t0 q -> bornee t0 q -> forall T, exists t, T<t /\ t0<t /\ type 3 q t.
Proof. intros S B T. pose proof (sn_sol t0 q S B) as So. destruct (constantes 1 1 1 t0 q So) as [ka [KA C]]. pose proof (so_n _ _ _ _ _ So) as N. destruct B as [a [M [Ha HM]]].
 apply NNPP. intro no. pose proof (Rmax_l a (T+1)). pose proof (Rmax_r a (T+1)). apply (bornee_impossible t0 ka (Rmax a (T+1)) (3/2*M) q KA N C); try lra.
 - intros t Ht. apply (pas3 1 1 1). apply N; lra. intro h. apply no. exists t. repeat split; auto; lra.
 - intros t Ht. destruct (HM t ltac:(lra)) as [b1 [b2 b3]]. unfold sp_. lra. Qed.
(* ---- trois masses egales a m : changement d'echelle de temps ---- *)
Definition ech c q := Mv (fun t => x1 q (t/c)) (fun t => y1 q (t/c)) (fun t => x2 q (t/c)) (fun t => y2 q (t/c)) (fun t => x3 q (t/c)) (fun t => y3 q (t/c))
  (fun t => vx1 q (t/c)/c) (fun t => vy1 q (t/c)/c) (fun t => vx2 q (t/c)/c) (fun t => vy2 q (t/c)/c) (fun t => vx3 q (t/c)/c) (fun t => vy3 q (t/c)/c).
Lemma d_ech (f:R->R) c t l : 0<c -> is_derive f (t/c) l -> is_derive (fun t => f (t/c)) t (l/c).
Proof. intros P H. auto_derive. now exists l. pose proof (UD f _ l H) as K. unfold Rdiv in *. rewrite K. field. lra. Qed.
Lemma d_ech' (f:R->R) c m t x y z d d' : 0<c -> c*c = m -> is_derive f (t/c) (acc m m x y z d d') -> is_derive (fun t => f (t/c)/c) t (acc 1 1 x y z d d').
Proof. intros P E H. auto_derive. now eexists; exact H. pose proof (UD f _ _ H) as K. unfold Rdiv in K |- *. rewrite K. unfold acc,Rdiv. rewrite <- E. generalize (/d^3) (/d'^3). intros. field. lra. Qed.
Lemma nech c m q t : 0<c -> c*c = m -> newton m m m q (t/c) -> newton 1 1 1 (ech c q) t.
Proof. intros P E [h1 h2 h3 a b c' d e f g h i j k l]. constructor; unfold D12,D13,D23 in *; simpl; auto; try (apply d_ech; assumption); try (apply (d_ech' _ c m); assumption). Qed.
Section Echelle.
Variable m:R. Hypothesis M:0<m. Let c := sqrt m.
Lemma cp : 0<c /\ c*c = m. Proof. unfold c. split. now apply sqrt_lt_R0. apply sqrt_sqrt. lra. Qed.
Lemma tc t t0 : t0<t/c <-> c*t0<t.
Proof. destruct cp as [P _]. split; intro H. replace t with (c*(t/c)) by (field; lra). now apply Rmult_lt_compat_l. apply Rmult_lt_reg_l with c; auto. replace (c*(t/c)) with t by (field; lra). exact H. Qed.
Lemma sol_ech t0 q : solution m m m t0 q -> solution 1 1 1 (c*t0) (ech c q).
Proof. destruct cp as [P E]. intros [N [u [Hu [H1 [H2 [H3 H4]]]]]]. constructor. intros t Ht. apply (nech c m); auto. apply N, tc, Ht.
 exists (c*u). split. now apply Rmult_lt_compat_l. unfold impx,impy,moment,energie,cinetique,potentiel,D12,D13,D23 in *; simpl in *. replace (c*u/c) with u by (field; lra).
 repeat split.
 - apply Rmult_eq_reg_r with (m*c). 2: apply Rgt_not_eq,Rmult_lt_0_compat; auto. rewrite Rmult_0_l,<- H1. field; lra. - apply Rmult_eq_reg_r with (m*c). 2: apply Rgt_not_eq,Rmult_lt_0_compat; auto. rewrite Rmult_0_l,<- H2. field; lra.
 - apply Rmult_eq_reg_r with (m*c). 2: apply Rgt_not_eq,Rmult_lt_0_compat; auto. rewrite Rmult_0_l,<- H3. field; lra.
 - apply Rmult_lt_reg_r with (m*m). now apply Rmult_lt_0_compat. rewrite Rmult_0_l. eapply Rle_lt_trans; [|exact H4]. apply Req_le. rewrite <- E. unfold Rdiv. repeat match goal with |- context[/dist ?a ?b ?c ?d] => generalize (/dist a b c d); intro end. field. lra. Qed.
Lemma sn_ech t0 q : sol_nulle m m m t0 q -> sol_nulle 1 1 1 (c*t0) (ech c q).
Proof. destruct cp as [P E]. intros [N [u [Hu [H1 [H2 H3]]]]]. constructor. intros t Ht. apply (nech c m); auto. apply N, tc, Ht.
 exists (c*u). split. now apply Rmult_lt_compat_l. unfold impx,impy,moment in *; simpl in *. replace (c*u/c) with u by (field; lra). repeat split.
 - apply Rmult_eq_reg_r with (m*c). 2: apply Rgt_not_eq,Rmult_lt_0_compat; auto. rewrite Rmult_0_l,<- H1. field; lra. - apply Rmult_eq_reg_r with (m*c). 2: apply Rgt_not_eq,Rmult_lt_0_compat; auto. rewrite Rmult_0_l,<- H2. field; lra.
 - apply Rmult_eq_reg_r with (m*c). 2: apply Rgt_not_eq,Rmult_lt_0_compat; auto. rewrite Rmult_0_l,<- H3. field; lra. Qed.
Lemma bo_ech t0 q : bornee t0 q -> bornee (c*t0) (ech c q).
Proof. destruct cp as [P _]. intros [a [B [Ha HB]]]. exists (c*a),B. split. now apply Rmult_lt_compat_l. intros t Ht. apply (HB (t/c)). apply Rmult_le_reg_l with c; auto. replace (c*(t/c)) with t by (field; lra). exact Ht. Qed.
Theorem g3 q : solution_globale m m m q -> exists t, type 3 q t.
Proof. destruct cp as [P _]. intro S. destruct (globale3 (ech c q)) as [t H]. intro t0. pose proof (sol_ech (t0/c) q (S (t0/c))) as K. replace (c*(t0/c)) with t0 in K by (field; lra). exact K. exists (t/c). exact H. Qed.
Theorem b3 t0 q : sol_nulle m m m t0 q -> bornee t0 q -> forall T, exists t, T<t /\ t0<t /\ type 3 q t.
Proof. intros S B T. destruct (bornee3 (c*t0) (ech c q) (sn_ech t0 q S) (bo_ech t0 q B) (c*T)) as [t [H1 [H2 H3]]]. exists (t/c). split. now apply tc. split. now apply tc. exact H3. Qed.
End Echelle.
