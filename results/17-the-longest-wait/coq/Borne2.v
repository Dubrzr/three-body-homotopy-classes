(* 0 < horloge < 3 pi/4, pour tout etat *)
From Coq Require Import Reals ZArith Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Champ Flot Bloc4 Gen5 Lien2 Aire Mono Ricc Croit Dyn1 Dyn2 Dyn3 Dyn4 Dyn6 Colle Bouts Borne. Open Scope R_scope.
Lemma Hor_K c g om r : 0<Kf c+om*(r*g) -> 0<Hor c g om r.
Proof. intro H. pose proof (c1p c) as P. replace (Hor c g om r) with ((Kf c+om*(r*g))*/(1+c*c)) by (unfold Hor,Kf,J; field; lra). apply Rmult_lt_0_compat; auto. now apply Rinv_0_lt_compat. Qed.
Lemma Kneg c : c<=0 -> 93/80*(1+c*c)-3/2*c<=Kf c.
Proof. intro H. rewrite Kf1. set (e := -c). assert (E: c = -e) by (unfold e; lra). assert (e0: 0<=e) by lra. clearbody e. subst c. rewrite atan_opp. replace (-e*-e) with (e*e) by ring. pose proof (c1p e) as P. pose proof pi31.
 assert (Q: e<=atan e*(1+e*e)). { destruct (Rle_lt_or_eq_dec 0 e e0) as [Z|Z]. 2:{ subst e. rewrite atan_0. lra. } pose proof (atan_inv e Z) as I. assert (F: atan (/e) <= /e) by (apply atan_le; apply Rlt_le; now apply Rinv_0_lt_compat).
   assert (G: forall x, 0<=x -> x/(1+x*x)<=atan x). { intros x X. assert (K: atan 0-0/(1+0*0)<=atan x-x/(1+x*x)). { apply (mono (fun x => atan x-x/(1+x*x)) (fun x => 2*(x*x)/((1+x*x)*(1+x*x)))); auto. intros t _. pose proof (c1p t). eapply dval. apply (dsub atan (fun x => x/(1+x*x))). apply d_at. apply (dmul (fun x => x) (fun x => /(1+x*x))). apply did. apply (dinv (fun x => 1+x*x)). apply (dadd (fun _ => 1) (fun x => x*x)). apply dcst. apply dq. lra. cbv beta. field. lra. intros t _. pose proof (c1p t). pose proof (sq0 t). unfold Rdiv. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat. now apply Rmult_lt_0_compat. } rewrite atan_0 in K. replace (0/(1+0*0)) with 0 in K by field. lra. }
   specialize (G e e0). apply (Rmult_le_compat_r (1+e*e)) in G; [|lra]. replace (e/(1+e*e)*(1+e*e)) with e in G by (field; lra). exact G. }
 assert (R: 31/20*(1+e*e)<=PI/2*(1+e*e)) by (apply Rmult_le_compat_r; lra). lra. Qed.
Lemma xq01 r z : 0<r -> 0<=xq r z<=1.
Proof. intro R0. unfold xq. assert (0<=r*(z*z)) by (apply Rmult_le_pos; [lra|apply sq0]). split. unfold Rdiv. apply Rmult_le_pos; auto. apply Rlt_le,Rinv_0_lt_compat. lra. apply (Rmult_le_reg_r (r*(z*z)+9)). lra. replace (r*(z*z)/(r*(z*z)+9)*(r*(z*z)+9)) with (r*(z*z)) by (field; lra). lra. Qed.
Lemma xq_op r z : xq r (-z) = xq r z. Proof. unfold xq. now replace (-z*-z) with (z*z) by ring. Qed.
Section P.
Variables (r om b B:R). Hypotheses (r0:0<r)(o0:0<om)(EB:B = r*(b*b)+r*(om*om)).
Lemma B0 : 0<B. Proof. rewrite EB. pose proof (Rmult_lt_0_compat _ _ r0 (Rmult_lt_0_compat _ _ o0 o0)). assert (0<=r*(b*b)) by (apply Rmult_le_pos; [lra|apply sq0]). lra. Qed.
Lemma ro_le : 0<r*(om*om)<=B. Proof. rewrite EB. pose proof (Rmult_lt_0_compat _ _ r0 (Rmult_lt_0_compat _ _ o0 o0)). assert (0<=r*(b*b)) by (apply Rmult_le_pos; [lra|apply sq0]). lra. Qed.
Lemma rob_le : Rabs (r*(om*b))<=B/2.
Proof. rewrite EB. pose proof (Rmult_le_pos _ _ (Rlt_le _ _ r0) (sq0 (b-om))). pose proof (Rmult_le_pos _ _ (Rlt_le _ _ r0) (sq0 (b+om))). apply Rabs_le. lra. Qed.
(* le cas c < 0 *)
Lemma negatif c al be : c<=0 -> 0<=al -> al*B<=1617/1000 -> 0<=be -> be*B<=1617/1000 -> 0<Kf c+(r*(om*om)*(c*al)-r*(om*b)*be).
Proof. intros C A A1 D D1. pose proof (Kneg c C) as K. pose proof ro_le as [R1 R2]. pose proof rob_le as R3. apply Rabs_le_between in R3. assert (S1: r*(om*om)*al<=1617/1000) by (apply Rle_trans with (2 := A1); rewrite (Rmult_comm al B); apply Rmult_le_compat_r; lra). assert (S2: r*(om*b)*be<=1617/2000). { apply Rle_trans with (B/2*be). apply Rmult_le_compat_r; lra. lra. }
 assert (S3: 1617/1000*c<=r*(om*om)*(c*al)) by (replace (r*(om*om)*(c*al)) with (r*(om*om)*al*c) by ring; apply (Rmult_le_compat_neg_l c) in S1; lra). pose proof (sq0 (c+1/10)). lra. Qed.
(* le cas c >= 0 *)
Lemma positif c al be : 0<=c -> be*B*(be*B)<4*Kf c*(Kf c+c*al*B) -> 0<Kf c+(r*(om*om)*(c*al)-r*(om*b)*be).
Proof. intros C D. destruct (K_ok c C) as [k0 _]. pose proof B0 as b0. pose proof (forme2 (Kf c) (be*B) (Kf c+c*al*B) b om k0 D o0) as F. replace (Kf c+(r*(om*om)*(c*al)-r*(om*b)*be)) with (r*(Kf c*(b*b)-be*B*(b*om)+(Kf c+c*al*B)*(om*om))*/B). apply Rmult_lt_0_compat. now apply Rmult_lt_0_compat. now apply Rinv_0_lt_compat.
 assert (Er: r*(b*b)+r*(om*om) = B) by lra. replace (r*(Kf c*(b*b)-be*B*(b*om)+(Kf c+c*al*B)*(om*om))) with (Kf c*(r*(b*b)+r*(om*om))+B*(r*(om*om)*(c*al)-r*(om*b)*be)) by ring. rewrite Er. field. lra. Qed.
Theorem pos_g z : B<=3/2 -> 0<Hor ((z+b)/(1*om)) (gamL B r b z) om r.
Proof. intro HB. apply Hor_K. set (c := (z+b)/(1*om)). assert (Ez: z = om*c-b) by (unfold c; field; lra). pose proof (xq01 r z r0) as X. unfold gamL. set (x := xq r z) in *. clearbody x. pose proof B0 as b0. set (w := 1-2/3*B). assert (Hw: 0<=w<1) by (unfold w; lra). assert (Bw: B = 3/2*(1-w)) by (unfold w; field).
 set (A := 439/500-4/25*w+(19/100+17/100*w)*x). assert (A1: 718/1000+16/100*(1-w)<=A) by (unfold A; assert (0<=(19/100+17/100*w)*x) by (apply Rmult_le_pos; lra); lra). assert (A2: A<=1078/1000) by (unfold A; assert ((19/100+17/100*w)*x<=19/100+17/100*w) by (rewrite <- (Rmult_1_r (19/100+17/100*w)) at 2; apply Rmult_le_compat_l; lra); lra).
 replace (om*(r*(z*A-b*(37/100*w)))) with (r*(om*om)*(c*A)-r*(om*b)*(A+37/100*w)) by (rewrite Ez; ring). clearbody c A. clear Ez. set (v := 1-w). assert (Hv: 0<v<=1) by (unfold v; lra). assert (Dv: v*((A+37/100*w)*(A+37/100*w))<=A*A). { replace w with (1-v) by (unfold v; ring). fold v in A1. clearbody v. assert (Q: 0<=(1-v)*(A*A-74/100*v*A-1369/10000*(v*(1-v)))). { apply Rmult_le_pos. lra. assert (0<=(A-(718/1000+16/100*v))*(A+718/1000+16/100*v-74/100*v)) by (apply Rmult_le_pos; lra). nra. } lra. }
 assert (BD: (A+37/100*w)*B<=1617/1000). { rewrite Bw. fold v. replace w with (1-v) by (unfold v; ring). clearbody v. assert (0<=(1078/1000-A)*v) by (apply Rmult_le_pos; lra). assert (0<=(1-v)*(1078/1000-37/100*v)) by (apply Rmult_le_pos; lra). lra. }
 destruct (Rle_dec 0 c) as [C|C].
 - apply positif; auto. destruct (K_ok c C) as [k0 k1]. pose proof (coeur (Kf c) c A A k0 C k1 ltac:(lra) A2) as Q. set (k := Kf c) in *. clearbody k. set (D := A+37/100*w) in *. clearbody D. assert (ck: 0<=c*k*A) by (apply Rmult_le_pos; [apply Rmult_le_pos; lra|lra]).
   replace (D*B*(D*B)) with (9/4*(v*(v*(D*D)))) by (rewrite Bw; unfold v; field). replace (4*k*(k+c*A*B)) with (4*(k*k)+6*(v*(c*k*A))) by (rewrite Bw; unfold v; field). clearbody v. assert (S1: v*(v*(D*D))<=v*(A*A)) by (apply Rmult_le_compat_l; lra). assert (S2: v*(A*A)<v*(16/9*(k*k)+8/3*(c*k*A))) by (apply Rmult_lt_compat_l; lra). assert (S3: v*(k*k)<=1*(k*k)) by (apply Rmult_le_compat_r; [apply sq0|lra]). lra.
 - apply negatif; try lra. apply Rle_trans with (2 := BD). apply Rmult_le_compat_r; lra. Qed.
Theorem pos_d z : 3/2<=B -> 0<Hor ((z+b)/((2*B-2)*om)) (gamM (/(2*B-2)) r b z) om r.
Proof. intro HB. apply Hor_K. set (l := 2*B-2). assert (l1: 1<=l) by (unfold l; lra). set (m := /l). assert (m0: 0<m) by (apply Rinv_0_lt_compat; lra). assert (m1: m<=1) by (unfold m; rewrite <- Rinv_1; apply Rinv_le_contravar; lra). assert (ml: m*l = 1) by (unfold m; field; lra). set (c := (z+b)/(l*om)). assert (Ez: z = l*om*c-b) by (unfold c; field; split; lra).
 assert (mB: m*B = (2*m+1)/2) by (replace B with (1+l/2) by (unfold l; field); lra). pose proof (xq01 r z r0) as X. unfold gamM. set (x := xq r z) in *. clearbody x. set (u := 1-m). assert (Hu: 0<=u<1) by (unfold u; lra).
 set (A := 439/500+u*(2/5+7/25*u)+(19/100-u*(11/25-13/50*u))*x). set (a2 := u*(37/50+34/25*u)). assert (a20: 0<=a2) by (unfold a2; apply Rmult_le_pos; nra).
 assert (A1: 877/1000<=A). { unfold A. assert (0<=u*u) by apply sq0. assert (0<=u*(1-x)) by (apply Rmult_le_pos; lra). assert (0<=u*u*x) by (apply Rmult_le_pos; lra). assert (0<=x*(1-u)) by (apply Rmult_le_pos; lra). lra. }
 replace (om*(r*(m*m*(z*A-b*a2)))) with (r*(om*om)*(c*(m*A))-r*(om*b)*(m*(m*(A+a2)))). 2:{ rewrite Ez. replace (om*(r*(m*m*((l*om*c-b)*A-b*a2)))) with (r*(om*om)*(c*(m*(m*l)*A))-r*(om*b)*(m*(m*(A+a2)))) by ring. rewrite ml. ring. }
 set (E := m*(A+a2)). assert (Em: E = (1-u)*(A+a2)) by (unfold E,u; ring). assert (E0: 0<=E) by (unfold E; apply Rmult_le_pos; lra).
 assert (EA: E<=A). { rewrite Em. unfold a2. assert (Q: 0<=u*(A-(1-u)*(37/50+34/25*u))). { apply Rmult_le_pos. lra. pose proof (sq0 (u-1/4)). lra. } lra. }
 assert (E1: E<=1078/1000). { rewrite Em. unfold A,a2. assert (u2: 0<=u*u) by apply sq0. assert (u3: 0<=u*(u*u)) by (apply Rmult_le_pos; lra).
   assert (T0: (1-u)*(439/500+u*(2/5+7/25*u)+u*(37/50+34/25*u))<=1078/1000). { pose proof (Rmult_le_pos u ((u-1/3)*(u-1/3)) ltac:(lra) (sq0 (u-1/3))). pose proof (sq0 (u-1/3)). lra. }
   assert (T1: (1-u)*(439/500+u*(2/5+7/25*u)+(19/100-u*(11/25-13/50*u))+u*(37/50+34/25*u))<=1078/1000). { pose proof (Rmult_le_pos u ((u-1/3)*(u-1/3)) ltac:(lra) (sq0 (u-1/3))). pose proof (sq0 (u-1/6)). lra. }
   replace ((1-u)*(439/500+u*(2/5+7/25*u)+(19/100-u*(11/25-13/50*u))*x+u*(37/50+34/25*u))) with ((1-x)*((1-u)*(439/500+u*(2/5+7/25*u)+u*(37/50+34/25*u)))+x*((1-u)*(439/500+u*(2/5+7/25*u)+(19/100-u*(11/25-13/50*u))+u*(37/50+34/25*u)))) by ring.
   apply (Rmult_le_compat_l (1-x)) in T0; [|lra]. apply (Rmult_le_compat_l x) in T1; [|lra]. lra. }
 assert (A3: (2*m+1)/2*A<=1617/1000). { replace m with (1-u) by (unfold u; ring). unfold A. assert (u2: 0<=u*u) by apply sq0. assert (u3: 0<=u*(u*u)) by (apply Rmult_le_pos; lra).
   assert (T0: (2*(1-u)+1)/2*(439/500+u*(2/5+7/25*u))<=1617/1000) by (pose proof (Rmult_le_pos u (1-u) ltac:(lra) ltac:(lra)); lra). assert (T1: (2*(1-u)+1)/2*(439/500+u*(2/5+7/25*u)+(19/100-u*(11/25-13/50*u)))<=1617/1000) by (pose proof (Rmult_le_pos u (1-u) ltac:(lra) ltac:(lra)); lra).
   replace ((2*(1-u)+1)/2*(439/500+u*(2/5+7/25*u)+(19/100-u*(11/25-13/50*u))*x)) with ((1-x)*((2*(1-u)+1)/2*(439/500+u*(2/5+7/25*u)))+x*((2*(1-u)+1)/2*(439/500+u*(2/5+7/25*u)+(19/100-u*(11/25-13/50*u))))) by field.
   apply (Rmult_le_compat_l (1-x)) in T0; [|lra]. apply (Rmult_le_compat_l x) in T1; [|lra]. lra. }
 clearbody c A E. clear Ez Em. assert (Ea: m*A*B = (2*m+1)/2*A) by (rewrite <- mB; ring). assert (Ee: m*E*B = (2*m+1)/2*E) by (rewrite <- mB; ring). destruct (Rle_dec 0 c) as [C|C].
 - apply positif; auto. destruct (K_ok c C) as [k0 k1]. pose proof (coeur (Kf c) c E A k0 C k1 ltac:(lra) E1) as Q. set (k := Kf c) in *. clearbody k. rewrite Ee. replace (c*(m*A)*B) with (c*(m*A*B)) by ring. rewrite Ea. set (n := 2*m+1). assert (Hn: 1<n<=3) by (unfold n; lra). clearbody n. assert (ck: 0<=c*k*A) by (apply Rmult_le_pos; [apply Rmult_le_pos; lra|lra]).
   assert (S1: n*n*(E*E)<n*n*(16/9*(k*k)+8/3*(c*k*A))) by (apply Rmult_lt_compat_l; [apply Rmult_lt_0_compat; lra|exact Q]). assert (nn: n*n<=9) by nra. assert (S2: n*n*(k*k)<=9*(k*k)) by (apply Rmult_le_compat_r; [apply sq0|lra]). assert (S3: n*n*(c*k*A)<=3*n*(c*k*A)) by (apply Rmult_le_compat_r; [lra|apply Rmult_le_compat_r; lra]). lra.
 - apply negatif; try lra. apply Rmult_le_pos; lra. apply Rmult_le_pos; lra. rewrite Ee. apply Rle_trans with (3/2*E). apply Rmult_le_compat_r; lra. lra. Qed.
End P.
