(* Question 7 : apres un effondrement, les alignements suivants des mouvements voisins sont aussi petits qu'on veut. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Ech Loc Bloc1 Bloc4 Bloc7 Lien1 Lien2 Lien3 Lien4 Lien5 Lien6 Mot Trois Tub7ok Pass7 Aire Mono Ricc Croit Appro Nouv Pres Val7 Proche Zer7 Atteint Entree Dans7 Aux7 Simp7. Require Ham. Import ListNotations. Open Scope R_scope.
(* somme des trois distances *)
Definition taille (m:mouvement) (t:R) := ecart m 1 2 t+ecart m 1 3 t+ecart m 2 3 t.
(* t est l'instant du j-ieme alignement apres le depart *)
Definition alignement (m:mouvement) (j:nat) (t:R) := 0<t /\ aligne m t /\ exists l, NoDup l /\ length l = j /\ forall u, In u l <-> 0<u<=t /\ aligne m u.
Lemma taille_W m t e : 0<e -> Wy (Yn m t)<e/3*(e/3) -> taille m t<e.
Proof. intros e0 H. rewrite W_ecart in H. assert (P: forall i j, 0<=ecart m i j t) by (intros; apply sqrt_pos). pose proof (P 1%nat 2%nat). pose proof (P 1%nat 3%nat). pose proof (P 2%nat 3%nat). assert (K: forall a, 0<=a -> a*a<e/3*(e/3) -> a<e/3) by (intros a Ha Hq; apply Rnot_le_lt; intro; nra). unfold taille. pose proof (K (ecart m 1 2 t) ltac:(auto) ltac:(nra)). pose proof (K (ecart m 1 3 t) ltac:(auto) ltac:(nra)). pose proof (K (ecart m 2 3 t) ltac:(auto) ltac:(nra)). lra. Qed.
(* de petites lettres donnent une petite taille *)
Lemma W_lettres x a : 0<=a -> (forall q, (q<3)%nat -> Rabs (x (2*q)%nat)<=a) -> 0<=Wx x<=12*(a*a*(a*a)).
Proof. intros a0 H. pose proof (H 0%nat ltac:(lia)) as H0. pose proof (H 1%nat ltac:(lia)) as H1. pose proof (H 2%nat ltac:(lia)) as H2. cbn [Nat.mul Nat.add] in *. assert (K: forall z, Rabs z<=a -> 0<=z*z<=a*a) by (intros z Hz; apply Rabs_le_between in Hz; split; nra). pose proof (K _ H0) as K0. pose proof (K _ H1) as K1. pose proof (K _ H2) as K2.
 assert (S: forall r, 0<=r<=2*(a*a) -> 0<=r*r<=4*(a*a*(a*a))) by (intros r Hr; split; nra). pose proof (S (R1 x) ltac:(unfold R1; lra)). pose proof (S (R2 x) ltac:(unfold R2; lra)). pose proof (S (R3 x) ltac:(unfold R3; lra)). unfold Wx. lra. Qed.
Lemma quasi_voisin x y s mu b0 d : quasi eB x s mu b0 -> d<=(e7-eB)*mu -> d<=e7-eB -> (forall i, (i<9)%nat -> Rabs (y i-x i)<=d) -> quasi e7 y s mu b0.
Proof. intros [Hs [m0 [Hb H]]] D1 D2 K. split; auto. split; auto. split; auto. intros j Hj. destruct (H j Hj) as [H1 H2]. assert (A: Rabs (s j) = 1) by (destruct (Hs j Hj) as [E|E]; rewrite E; [apply Rabs_R1|rewrite Rabs_left; lra]).
 assert (T: forall u v c e, Rabs (s j*u-c)<=e -> Rabs (v-u)<=d -> Rabs (s j*v-c)<=e+d). { intros u v c e Hu Hv. replace (s j*v-c) with ((s j*u-c)+s j*(v-u)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_mult,A,Rmult_1_l. lra. }
 split. eapply Rle_trans; [apply (T (x (2*j)%nat) _ mu (eB*mu) H1); apply K; lia|]. lra. eapply Rle_trans; [apply (T (x (2*j+1)%nat) _ b0 eB H2); apply K; lia|]. lra. Qed.
Lemma fin7_v x y : Wy y = Wx x -> W1y y = 3*Ax_ x -> cotes y -> fin7 x -> 0<W1y y /\ 647/100<=v2y y.
Proof. intros EW E1 C [H1 H2]. change (I3 x) with (Wx x) in H2. change (Ax x) with (Ax_ x) in H1,H2. pose proof (ry_p y C) as r0. pose proof (ry2 y C) as r2. rewrite EW in r2. rewrite E1. split. lra. unfold v2y. rewrite E1. set (a := Ax_ x) in *. set (r := ry y) in *. apply Rmult_le_reg_r with (36*r). lra. unfold Rdiv at 2. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. rewrite <- r2 in H2.
 apply Rnot_lt_le. intro L. assert (P: 0<=3*a*(3*a)) by nra. assert (Q: 3*a*(3*a)*(3*a*(3*a))<647/100*(36*r)*(647/100*(36*r))) by (apply Rmult_le_0_lt_compat; lra). assert (0<r*r) by nra. nra. Qed.
Lemma ry_le x l : cotes x -> 0<l -> Wy x<=l*l -> ry x<=l.
Proof. intros C l0 H. pose proof (ry_p x C) as r0. pose proof (ry2 x C) as r2. apply Rnot_lt_le. intro L. nra. Qed.
Section Q7.
Hypothesis HT : TUBE7.
Variables (p:mouvement)(A0 T:R)(k:nat).
Hypotheses (Np:newton p A0 T)(A0n:A0<0)(T0:0<T)(Ap:arret p 0)(NAp:~aligne p 0)(Ef:effondre p T)
 (Kp:exists l, NoDup l /\ length l = k /\ forall u, In u l <-> 0<u<T /\ aligne p u).
Theorem question_7 : forall j, (k<j)%nat -> forall eps, 0<eps -> exists del, 0<del /\
 forall (s:mouvement) (A B t:R), newton s A B -> A<0 -> 0<B -> arret s 0 -> proches p s del -> t<B -> alignement s j t -> taille s t<eps.
Proof. intros j Hj eps e0. destruct Kp as [lp [Nlp [Llp Clp]]]. set (h := hN p). pose proof (hN_p p A0 T Np A0n T0) as h0. fold h in h0.
 (* niveau de taille a ne pas depasser *)
 set (ell := Rmin (eps/3) (3/100/(h+1))). assert (Ell: 0<ell /\ ell<=eps/3 /\ ell*(h+1)<=3/100). { assert (0<3/100/(h+1)) by (apply Rdiv_lt_0_compat; lra). unfold ell. split. apply Rmin_glb_lt; lra. split. apply Rmin_l. apply Rle_trans with (3/100/(h+1)*(h+1)). apply Rmult_le_compat_r. lra. apply Rmin_r. right. field. lra. }
 set (Lw := ell*ell). assert (Lw0: 0<Lw) by (unfold Lw; nra). set (Kj := KR^(2^j)). assert (Kj1: 1<=Kj) by (apply pow_R1_Rle,KR_1).
 set (al := Rmin 1 (Lw/(24*Kj))). assert (Al: 0<al /\ al<=1 /\ al*(24*Kj)<=Lw). { assert (0<Lw/(24*Kj)) by (apply Rdiv_lt_0_compat; lra). unfold al. split. apply Rmin_glb_lt; lra. split. apply Rmin_l. apply Rle_trans with (Lw/(24*Kj)*(24*Kj)). apply Rmult_le_compat_r. lra. apply Rmin_r. right. field. lra. }
 assert (Al4: Kj*(12*(al*al*(al*al)))<Lw). { assert (al*al<=al) by nra. assert (al*al*(al*al)<=al) by nra. nra. }
 assert (Al5: 12*(al*al*(al*al))<Lw). { eapply Rle_lt_trans; [|exact Al4]. rewrite <- (Rmult_1_l (12*(al*al*(al*al)))) at 1. apply Rmult_le_compat_r; [|exact Kj1]. assert (0<=al*al) by (apply Rmult_le_pos; lra). apply Rmult_le_pos; [lra|now apply Rmult_le_pos]. }
 assert (s0: 0<s16 nE1) by (unfold s16,nE1; lra). set (mu0 := Rmin (al/128) (Rmin 1 (s16 nE1/(4*(h+1))))). assert (Mu: 0<mu0 /\ 128*mu0<=al /\ mu0<=1 /\ mu0*(4*(h+1))<=s16 nE1).
 { assert (Q: 0<s16 nE1/(4*(h+1))) by (apply Rdiv_lt_0_compat; lra). unfold mu0. split. repeat apply Rmin_glb_lt; lra. split. pose proof (Rmin_l (al/128) (Rmin 1 (s16 nE1/(4*(h+1))))). lra. split. eapply Rle_trans; [apply Rmin_r|apply Rmin_l]. apply Rle_trans with (s16 nE1/(4*(h+1))*(4*(h+1))). apply Rmult_le_compat_r. lra. eapply Rle_trans; [apply Rmin_r|apply Rmin_r]. right. field. lra. }
 (* le mouvement p entre tout pres du point de Lagrange *)
 destruct (apres lp T T0) as [a [Ha Ka]]. { intros u Iu. apply Clp in Iu. lra. }
 assert (Na: forall t, a<=t<T -> ~aligne p t). { intros t Ht Q. assert (I: In t lp) by (apply Clp; split; [lra|auto]). pose proof (Ka t I). lra. }
 destruct (entree p A0 T Np A0n T0 Ap NAp Ef a mu0 ltac:(lra) Na ltac:(lra)) as [t1 [Ht1 En]]. destruct (atteint p A0 T Np A0n T0 Ap NAp t1 ltac:(lra)) as [f [Af [Bf [u1 [Df [Hu1 Eu1]]]]]]. destruct (En f Af Bf u1 Df Hu1 Eu1) as [sg [mu [b0 [Qu Lm]]]]. pose proof (proj1 (proj2 Qu)) as m0.
 assert (Jf0: Af<0<Bf) by exact (Jf p f Af Bf Df). pose proof (th0 f) as th00. assert (u1p: 0<u1). { destruct (Rle_lt_or_eq_dec 0 u1 (proj1 Hu1)) as [|E]; auto. rewrite <- E,th00 in Eu1. lra. }
 assert (Tb: forall u, 0<=u<=u1 -> 0<=th f u<=t1). { intros u Hu. pose proof (th_mono p f Af Bf Df 0 u ltac:(lra) ltac:(lra)). pose proof (th_mono p f Af Bf Df u u1 ltac:(lra) ltac:(lra)). lra. }
 (* les zeros de p *)
 destruct (retour (th f) (fun u => 0<=u<=u1) lp) as [lz [Lz Kz]]. { intros u v Hu Hv E. pose proof (Tb u Hu). pose proof (Tb v Hv). apply (th_inj p A0 T Np A0n T0 Ap NAp f Af Bf Df u v); auto; lra. }
 destruct (majn 9 (fun t i _ => f t i) 0 u1 ltac:(lra)) as [M [M0 HM]]. { intros t i q Ht Hi. eapply cont_der. apply (proj1 (proj2 (proj2 Df)) t ltac:(lra) i Hi). }
 destruct (zeros_voisins (fun u => Pa (f u)) (fun u => dPa (f u)) u1 ltac:(lra)) with (l := lz) as [c [c0 Zv]].
 { intros t Ht. apply (d_Pa f Af Bf); [apply Df|lra]. }
 { intros t Ht. apply (cont_LB dPa M f t M0). apply lb_dPa. lra. intros i Hi. exact (HM t Ht i false Hi). intros i Hi. eapply cont_der. apply (proj1 (proj2 (proj2 Df)) t ltac:(lra) i Hi). }
 { intro Z. apply NAp. pose proof (aligne_P p A0 T Np A0n T0 Ap NAp f Af Bf Df 0 ltac:(lra) ltac:(lra)) as Q. rewrite th00 in Q. now apply Q. }
 { intro Z. apply (Na t1 ltac:(lra)). rewrite <- Eu1. apply (aligne_P p A0 T Np A0n T0 Ap NAp f Af Bf Df u1 ltac:(lra) ltac:(lra)). exact Z. }
 { intros t Ht Z. destruct (Req_dec t 0) as [->|nz]. exfalso. apply NAp. pose proof (aligne_P p A0 T Np A0n T0 Ap NAp f Af Bf Df 0 ltac:(lra) ltac:(lra)) as Q. rewrite th00 in Q. now apply Q. pose proof (Tb t Ht). apply (zero_simple p A0 T Np A0n T0 Ap NAp f Af Bf Df t); auto; lra. }
 { intros t Ht Z. apply Kz. lra. apply Clp. pose proof (Tb t ltac:(lra)). pose proof (th_strict p A0 T Np A0n T0 Ap NAp f Af Bf Df 0 t ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)) as Q. rewrite th00 in Q. split. lra. apply (aligne_P p A0 T Np A0n T0 Ap NAp f Af Bf Df t); auto; lra. }
 (* voisinage du depart *)
 destruct (lb_Pa (M+1) ltac:(lra)) as [_b1 [K1 [_ [K1p [_ L1]]]]]. destruct (lb_dPa (M+1) ltac:(lra)) as [_b2 [K2 [_ [K2p [_ L2]]]]].
 set (eta := Rmin 1 (Rmin (c/(K1+K2+1)) (Rmin ((e7-eB)*mu) (e7-eB)))). assert (de: 0<e7-eB) by (unfold e7,eB; lra). assert (Et: 0<eta /\ eta<=1 /\ eta*(K1+K2+1)<=c /\ eta<=(e7-eB)*mu /\ eta<=e7-eB).
 { assert (Q1: 0<c/(K1+K2+1)) by (apply Rdiv_lt_0_compat; lra). assert (Q2: 0<(e7-eB)*mu) by (apply Rmult_lt_0_compat; lra). unfold eta. split. repeat apply Rmin_glb_lt; lra. split. apply Rmin_l. split. apply Rle_trans with (c/(K1+K2+1)*(K1+K2+1)). apply Rmult_le_compat_r. lra. eapply Rle_trans; [apply Rmin_r|apply Rmin_l]. right. field. lra. split; (eapply Rle_trans; [apply Rmin_r|]; eapply Rle_trans; [apply Rmin_r|]). apply Rmin_l. apply Rmin_r. }
 destruct (proche f Af Bf (y0 p) u1 eta Df ltac:(lra) (proj1 Et)) as [d [d0 Pr]].
 assert (nq: ecart p 2 3 0<>0 /\ ecart p 1 3 0<>0 /\ ecart p 1 2 0<>0). { pose proof (cotesN p A0 T Np 0 ltac:(lra)) as [p1 [p2 [p3 _]]]. cbn [Yn] in p1,p2,p3. repeat split; intro Z; rewrite Z,Rinv_0 in *; lra. } destruct nq as [nq1 [nq2 nq3]].
 destruct (pc_all p 9 (fun i s => y0 s i) (pc_y0 p nq1 nq2 nq3) (Rmin d 1) ltac:(apply Rmin_glb_lt; lra)) as [del1 [del1p Hd1]].
 assert (Dp0: Dy (Yn p 0)<>0) by (intro Z; apply NAp; now apply aligne_D). destruct (pc_aire p (Rabs (Dy (Yn p 0))/2)) as [del2 [del2p Hd2]]. pose proof (Rabs_pos_lt _ Dp0). lra.
 exists (Rmin del1 del2). split. now apply Rmin_glb_lt. intros s A B t Ns An Bp As Prs HtB [t0p [Alt [ls [Nls [Lls Cls]]]]].
 assert (NAs: ~aligne s 0). { intro Z. apply aligne_D in Z. pose proof (Hd2 s (pc_le p (Rmin del1 del2) del2 s (Rmin_r _ _) Prs)) as Q. rewrite Z in Q. replace (0-Dy (Yn p 0)) with (-Dy (Yn p 0)) in Q by ring. rewrite Rabs_Ropp in Q. pose proof (Rabs_pos_lt _ Dp0). lra. }
 pose proof (Hd1 s (pc_le p (Rmin del1 del2) del1 s (Rmin_l _ _) Prs)) as Cy.
 assert (Hh: 0<=hN s<=h+1). { split. apply Rlt_le,(hN_p s A B Ns An Bp). pose proof (Cy 8%nat ltac:(lia)) as Q. rewrite (h8 s),(h8 p) in Q. apply Rabs_le_between in Q. pose proof (Rmin_r d 1). unfold h. lra. }
 destruct (Pr (y0 s)) as [g [Ag [Bg [Dg [Hg Cg]]]]]. { intros i Hi. eapply Rle_trans; [apply (Cy i Hi)|apply Rmin_l]. }
 destruct (atteint s A B Ns An Bp As NAs t ltac:(lra)) as [fs [As_ [Bs [u [Ds [Hu Eu]]]]]]. assert (Js: As_<0<Bs) by exact (Jf s fs As_ Bs Ds). assert (Jg: Ag<0<Bg) by exact (Jf s g Ag Bg Dg). pose proof (th0 fs) as ths0.
 assert (up: 0<u). { destruct (Rle_lt_or_eq_dec 0 u (proj1 Hu)) as [|E]; auto. rewrite <- E,ths0 in Eu. lra. }
 assert (Tbs: forall w, 0<=w<=u -> 0<=th fs w<=t). { intros w Hw. pose proof (th_mono s fs As_ Bs Ds 0 w ltac:(lra) ltac:(lra)). pose proof (th_mono s fs As_ Bs Ds w u ltac:(lra) ltac:(lra)). lra. }
 (* les deux solutions regularisees de s coincident *)
 assert (Eg: forall w, 0<=w<=u1 -> w<=u -> forall i, (i<9)%nat -> g w i = fs w i).
 { intros w Hw1 Hw2. apply (uniB g fs (Rmax Ag As_) (Rmin Bg Bs) 0). apply (solB_inc g Ag Bg); [apply Rmax_l|apply Rmin_l|apply Dg]. apply (solB_inc fs As_ Bs); [apply Rmax_r|apply Rmin_r|apply Ds]. split; [apply Rmax_lub_lt; lra|apply Rmin_glb_lt; lra]. intros i Hi. destruct Dg as [_ [_ [_ G0]]]. destruct Ds as [_ [_ [_ S0]]]. rewrite (G0 i Hi),(S0 i Hi). reflexivity. split; [apply Rlt_le_trans with 0; [apply Rmax_lub_lt; lra|lra]|apply Rmin_glb_lt; lra]. }
 assert (Bfm: forall w, 0<=w<=u1 -> brnv (M+1) (f w)) by (intros w Hw i Hi; pose proof (HM w Hw i false Hi) as Q; cbv beta in Q; lra).
 assert (Bgm: forall w, 0<=w<=u1 -> brnv (M+1) (g w)). { intros w Hw i Hi. replace (g w i) with ((g w i-f w i)+f w i) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (Cg w i Hw Hi). pose proof (HM w Hw i false Hi) as Q. cbv beta in Q. lra. }
 destruct (Rle_lt_dec u u1) as [Lu|Lu].
 - (* impossible : j alignements avant u1 *)
   exfalso. destruct (remonte (th fs) (fun v => 0<v<=u /\ Pa (g v) = 0) ls Nls) as [l' [Nl' [Ll' Kl']]].
   { intros w Iw. apply Cls in Iw. destruct (th_ant s fs As_ Bs Ds u w ltac:(lra) ltac:(lra)) as [v [Hv Ev]]. exists v. split; auto. assert (v0: 0<v). { destruct (Rle_lt_or_eq_dec 0 v (proj1 Hv)) as [|E]; auto. rewrite <- E,ths0 in Ev. lra. } split. lra.
     assert (Q: Pa (fs v) = 0). { apply (aligne_P s A B Ns An Bp As NAs fs As_ Bs Ds v ltac:(lra)). lra. rewrite Ev. apply Iw. } unfold Pa in *. rewrite !(Eg v) by (lra||lia). exact Q. }
   assert (Q: (length l'<=length lz)%nat). { apply (Zv (fun w => Pa (g w)) (fun w => dPa (g w))); auto.
     - intros w Hw. apply (d_Pa g Ag Bg); [apply Dg|lra]. - intros w Hw. pose proof (L1 (g w) (f w) eta ltac:(lra) (Bgm w Hw) (Bfm w Hw) (fun i Hi => Cg w i Hw Hi)). pose proof (L2 (g w) (f w) eta ltac:(lra) (Bgm w Hw) (Bfm w Hw) (fun i Hi => Cg w i Hw Hi)). assert (0<=K1*eta) by (apply Rmult_le_pos; lra). assert (0<=K2*eta) by (apply Rmult_le_pos; lra). split; lra.
     - intros v Iv. apply Kl' in Iv. split. lra. apply Iv. }
   pose proof (Nat.le_trans _ _ _ Q Lz) as Q2. assert (E1: length l' = j) by (transitivity (length ls); [exact Ll'|exact Lls]). assert (E2: length lp = k) by exact Llp. clear -Q2 E1 E2 Hj. rewrite E1,E2 in Q2. lia.
 - (* s traverse le bloc et le tube *)
   assert (Ex1: forall i, (i<9)%nat -> g u1 i = fs u1 i) by (apply Eg; lra). assert (Q7': quasi e7 (fs u1) sg mu b0). { apply (quasi_voisin (f u1) (fs u1) sg mu b0 eta); auto; try apply Et. intros i Hi. rewrite <- Ex1 by auto. apply Cg; auto. lra. }
   assert (X6: forall w, As_<w<Bs -> fs w 6%nat = 1) by (intros; now apply (F6 s fs As_ Bs Ds)). assert (X7: forall w, As_<w<Bs -> fs w 7%nat = 1) by (intros; now apply (F7 s fs As_ Bs Ds)). assert (X8: forall w, As_<w<Bs -> fs w 8%nat = hN s) by (intros w Hw; rewrite (f8 s fs As_ Bs Ds w Hw); apply h8).
   assert (Hsg: signes sg) by apply Q7'. destruct (quasi_InB (fs u1) sg mu b0 Q7' (X6 u1 ltac:(lra)) (X7 u1 ltac:(lra)) (FK s A B Ns An Bp NAs fs As_ Bs Ds u1 ltac:(lra))) as [Ib Mb].
   { rewrite X8 by lra. apply Hh. } { rewrite X8 by lra. assert (Q1: mu*mu<=mu0*1) by (apply Rmult_le_compat; lra). assert (Q2: hN s*(mu*mu)<=(h+1)*mu0) by (apply Rmult_le_compat; [apply Hh|apply Rmult_le_pos; lra|apply Hh|lra]). lra. }
   set (hs := fun v => Fs sg (fs (v+u1))). assert (Shs: solB hs (As_-u1) (Bs-u1)). { unfold hs. apply (solB_Fs sg (fun v => fs (v+u1))); auto. pose proof (solB_dec fs As_ Bs (-u1) (proj1 (proj2 (proj2 Ds)))) as K. intros v Hv i Hi. specialize (K v ltac:(lra) i Hi). cbv beta in K. replace (v+u1) with (v- -u1) by ring. eapply is_derive_ext; [|exact K]. intro w. cbv beta. f_equal. ring. intros v Hv. split; [apply X6|apply X7]; lra. }
   assert (I0: InB (hs 0)) by (unfold hs; rewrite Rplus_0_l; exact Ib). pose proof (passage HT hs (As_-u1) (Bs-u1) (u-u1) Shs ltac:(lra) ltac:(lra) I0) as PA. cbv zeta in PA. assert (Em: 64*mu_ (hs 0)<=al). { unfold hs. rewrite Rplus_0_l. lra. } set (Ma := 64*mu_ (hs 0)) in *.
   (* des lettres plus petites que al donnent la taille *)
   assert (Pet: forall v, 0<=v<=u-u1 -> (forall q, (q<3)%nat -> Rabs (hs v (2*q)%nat)<=Ma) -> Wy (Yn s (th fs (v+u1)))<=12*(al*al*(al*al)) /\ (exists ep ps0, Lie s fs ep ps0 (v+u1) (th fs (v+u1)))).
   { intros v Hv Hq. destruct (lien_tout s A B Ns An Bp As NAs fs As_ Bs Ds) as [ep [ps0 L]]. pose proof (Tbs (v+u1) ltac:(lra)) as Tv. pose proof (L ((t+B)/2) (v+u1) (v+u1) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)) as Li. split; [|now exists ep,ps0]. rewrite (val_W s fs ep ps0 (v+u1) _ Li). rewrite <- (Wx_Fs sg (fs (v+u1)) Hsg). apply (W_lettres (Fs sg (fs (v+u1))) al); [lra|]. intros q Hq'. eapply Rle_trans; [apply (Hq q Hq')|exact Em]. }
   assert (Tw: Wy (Yn s t)<Lw).
   { destruct PA as [PA|[T' [HT' [PA Fi]]]].
     - destruct (Pet (u-u1) ltac:(lra) (fun q Hq => PA q (u-u1) Hq ltac:(lra))) as [Q _]. replace (u-u1+u1) with u in Q by ring. rewrite Eu in Q. exact (Rle_lt_trans _ _ _ Q Al5).
     - destruct (Pet T' HT' (fun q Hq => PA q T' Hq ltac:(lra))) as [Q [ep [ps0 Li]]]. set (u2 := T'+u1) in *. assert (Hu2: 0<u2<=u) by (unfold u2; lra). pose proof (Tbs u2 ltac:(lra)) as T2. set (t2 := th fs u2) in *.
       assert (Fi': fin7 (fs u2)). { change (fin7 (Fs sg (fs u2))) in Fi. destruct Fi as [F1 F2]. change (0<Ax_ (Fs sg (fs u2))) in F1. change (22326*Wx (Fs sg (fs u2))<=100*Ax_ (Fs sg (fs u2))^4) in F2. rewrite (Ax_Fs sg _ Hsg) in F1,F2. rewrite (Wx_Fs sg _ Hsg) in F2. split; [exact F1|exact F2]. }
       destruct (fin7_v (fs u2) (Yn s t2) (val_W s fs ep ps0 u2 t2 Li) (val_W1 s fs ep ps0 u2 t2 Li) (cotesN s A B Ns t2 ltac:(lra)) Fi') as [V1 V2].
       apply (croissance (Yn s) (hN s) (proj1 Hh) ls t2 t Lw); auto; try lra.
       + apply (newton_Mv7 s A B Ns An Bp As); lra.
       + intros x Cx Wl. pose proof (ry_p x Cx) as r0. pose proof (ry2 x Cx) as r2. assert (ry x<=ell) by (apply (ry_le x ell Cx); [lra|exact Wl]). apply Rle_trans with ((h+1)*ell); [apply Rmult_le_compat; lra|lra].
       + intros w Hw Z. apply Cls. split. lra. now apply aligne_D.
       + rewrite Lls. fold Kj. eapply Rle_lt_trans; [apply Rmult_le_compat_l; [lra|exact Q]|exact Al4]. }
   apply (taille_W s t eps e0). apply Rlt_le_trans with Lw; auto. unfold Lw. apply Rmult_le_compat; lra. Qed.
End Q7.
