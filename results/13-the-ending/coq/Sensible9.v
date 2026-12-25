(* RESULTAT IX, suite : aussi pres qu'on veut du depart de chacun des mouvements periodiques de ChuteLibre9.v, a la meme energie, il y a un autre depart a l'arret dont le mouvement ne se repete jamais.
   Vocabulaire : Mouvement2.v, Perm2.v, Final2.v, debut de Repos9.v et de Borne9.v. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Mouvement2 Perm2 Final2 Suites2 Suite Flot Code Arc Point Bouts Sym Ballet Code6 Depart6 Vol6 Fam6 Lien6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9 Listes9 Don9 Atlas9 DicteeLibre9 Atlas9b Borne9 Bornes9 Atlas9c Voisin9.
Import ListNotations. Open Scope R_scope.
(* ---- l'etat a un alignement depend continument de ses coordonnees de boite ---- *)
Definition U4 := fct_UniformSpace i4 R_UniformSpace.
Lemma cK (i:i4) (z:U4) : @continuous U4 R_UniformSpace (fun z => z i) z.
Proof. apply filterlim_locally. intro eps. exists eps. intros y Hy. exact (Hy i). Qed.
Lemma c_plus (f g:U4->R) z : @continuous U4 R_UniformSpace f z -> @continuous U4 R_UniformSpace g z -> @continuous U4 R_UniformSpace (fun z => f z+g z) z. Proof. intros A B. exact (continuous_plus (V:=R_NormedModule) f g z A B). Qed.
Lemma c_mult (f g:U4->R) z : @continuous U4 R_UniformSpace f z -> @continuous U4 R_UniformSpace g z -> @continuous U4 R_UniformSpace (fun z => f z*g z) z. Proof. intros A B. exact (continuous_mult (K:=R_AbsRing) f g z A B). Qed.
Lemma c_opp (f:U4->R) z : @continuous U4 R_UniformSpace f z -> @continuous U4 R_UniformSpace (fun z => -f z) z. Proof. intros A. exact (continuous_opp (V:=R_NormedModule) f z A). Qed.
Lemma c_minus (f g:U4->R) z : @continuous U4 R_UniformSpace f z -> @continuous U4 R_UniformSpace g z -> @continuous U4 R_UniformSpace (fun z => f z-g z) z. Proof. intros A B. exact (continuous_minus (V:=R_NormedModule) f g z A B). Qed.
Lemma c_cst (r:R) z : @continuous U4 R_UniformSpace (fun _ => r) z. Proof. apply continuous_const. Qed.
Lemma c_inv (f:U4->R) z : @continuous U4 R_UniformSpace f z -> f z<>0 -> @continuous U4 R_UniformSpace (fun z => /f z) z. Proof. intros A N. apply (continuous_comp f Rinv). exact A. now apply continuous_Rinv. Qed.
Lemma c_sqrt (f:U4->R) z : @continuous U4 R_UniformSpace f z -> @continuous U4 R_UniformSpace (fun z => sqrt (f z)) z. Proof. intro A. apply (continuous_comp f sqrt). exact A. apply continuous_sqrt. Qed.
Ltac ct := repeat match goal with
 | H : @continuous _ _ ?f ?z |- @continuous _ _ ?f ?z => exact H
 | |- @continuous _ _ (fun z => @?f z+@?g z) _ => apply (c_plus f g)
 | |- @continuous _ _ (fun z => @?f z-@?g z) _ => apply (c_minus f g)
 | |- @continuous _ _ (fun z => @?f z*@?g z) _ => apply (c_mult f g)
 | |- @continuous _ _ (fun z => -@?f z) _ => apply (c_opp f)
 | |- @continuous _ _ (fun z => z ?i) _ => apply (cK i)
 | |- @continuous _ _ (fun z => ?r) _ => apply (c_cst r) end.
Lemma lin (k:R) (a b:i4->R) (z:U4) : @continuous U4 R_UniformSpace (fun z => k+s4 (fun j => a j*(b j*z j))) z. Proof. unfold s4. ct. Qed.
Lemma S6c (W:U4->v4) (z:U4) : sain (W z) -> (forall i, @continuous U4 R_UniformSpace (fun z => W z i) z) -> forall p c, @continuous U4 R_UniformSpace (fun z => S6 (W z) p c) z.
Proof. intros [h1 [h2 h3]] K. pose proof (K K1) as k1. pose proof (K K2) as k2. pose proof (K K3) as k3. pose proof (K K4) as k4.
 assert (r1: @continuous U4 R_UniformSpace (fun z => /W z K1) z) by (apply (c_inv (fun z => W z K1)); auto; lra). assert (r2: @continuous U4 R_UniformSpace (fun z => /W z K2) z) by (apply (c_inv (fun z => W z K2)); auto; lra).
 pose proof (Rinv_0_lt_compat _ h1) as p1. pose proof (Rinv_0_lt_compat _ h2) as p2.
 assert (a1: @continuous U4 R_UniformSpace (fun z => ra (W z)) z) by (unfold ra; ct). assert (b1: @continuous U4 R_UniformSpace (fun z => rb (W z)) z) by (unfold rb; ct).
 assert (g1: @continuous U4 R_UniformSpace (fun z => g12 (W z)) z) by (unfold g12; apply (c_inv (fun z => /W z K1+/W z K2)); [ct|lra]).
 assert (n1: @continuous U4 R_UniformSpace (fun z => nu6 (W z)) z) by (unfold nu6,Rdiv; ct).
 assert (d1: @continuous U4 R_UniformSpace (fun z => dD (/W z K1) (/W z K2)) z) by (unfold dD; ct).
 assert (G: @continuous U4 R_UniformSpace (fun z => gam (W z)) z) by (unfold gam; apply c_mult; [exact n1|apply (c_inv (fun z => dD (/W z K1) (/W z K2))); [exact d1|apply Rgt_not_eq,dD0; auto]]).
 assert (C: @continuous U4 R_UniformSpace (fun z => cc (W z)) z) by (unfold cc; apply (c_sqrt (fun z => gam (W z))); exact G).
 intros p c. destruct p,c; cbn [S6]; cbv zeta; ct. Qed.
(* un meme rayon pour un nombre fini de conditions *)
Lemma min_fini (I:Type) (Q:I->R->Prop) (l:list I) : (forall i d d', 0<d'<=d -> Q i d -> Q i d') -> (forall i, exists d, 0<d /\ Q i d) -> exists d, 0<d /\ forall i, In i l -> Q i d.
Proof. intros Mo H. induction l as [|x l [d [d0 Hd]]]. exists 1. split. lra. intros i []. destruct (H x) as [d' [d0' Hd']]. exists (Rmin d d'). assert (0<Rmin d d') by now apply Rmin_pos. split; auto. intros i [<-|J]. apply (Mo x d'); auto. split; auto. apply Rmin_r. apply (Mo i d); auto. split; auto. apply Rmin_l. Qed.
Definition tous15 : list (pa*co) := [(A3,CX);(A3,CY);(A3,CU);(A3,CV);(A3,CG);(A2,CX);(A2,CY);(A2,CU);(A2,CV);(A2,CG);(A1,CX);(A1,CY);(A1,CU);(A1,CV);(A1,CG)].
Lemma tous_in p c : In (p,c) tous15. Proof. destruct p,c; cbn; repeat (first [left; reflexivity|right]). Qed.
Lemma S6_proche P A (z:v4) : sain (carte P A z) -> forall eps, 0<eps -> exists eta, 0<eta /\ forall z':v4, (forall i, Rabs (z i-z' i)<eta) -> forall p c, Rabs (S6 (carte P A z) p c-S6 (carte P A z') p c)<=eps.
Proof. intros H eps He. destruct (min_fini (pa*co) (fun pc d => forall z':v4, (forall i, Rabs (z i-z' i)<d) -> Rabs (S6 (carte P A z) (fst pc) (snd pc)-S6 (carte P A z') (fst pc) (snd pc))<=eps) tous15) as [d [d0 Hd]].
 - intros pc d d' [h1 h2] G z' Hz. apply G. intro i. specialize (Hz i). lra.
 - intros [p c]. cbn [fst snd]. pose proof (proj1 (@filterlim_locally U4 R_UniformSpace (locally (z:U4)) _ _ _) (S6c (carte P A) z H (fun i => lin (IZR (zz (ce A i))/un P) (fun j => IZR (zz (re A i j))/un P) (ta (ep A)) z) p c) (mkposreal eps He)) as [d Hd]. exists d. split. apply cond_pos. intros z' Hz. rewrite Rabs_minus_sym. apply Rlt_le. apply (Hd z'). intro i. change (Rabs (z' i-z i)<d). rewrite Rabs_minus_sym. apply Hz.
 - exists d. split; auto. intros z' Hz p c. exact (Hd (p,c) (tous_in p c) z' Hz). Qed.
Lemma sol_proche f m : (forall A B, sol 1 f A B) -> forall eps, 0<eps -> exists d, 0<d /\ forall x, Rabs (m-x)<d -> forall p c, Rabs (f m p c-f x p c)<=eps.
Proof. intros S eps He. destruct (min_fini (pa*co) (fun pc d => forall x, Rabs (m-x)<d -> Rabs (f m (fst pc) (snd pc)-f x (fst pc) (snd pc))<=eps) tous15) as [d [d0 Hd]].
 - intros pc d d' [h1 h2] G x Hx. apply G. lra.
 - intros [p c]. cbn [fst snd]. assert (C: continuous (fun t => f t p c) m) by (apply (ex_derive_continuous (fun t => f t p c)); eexists; apply (S (m-1) (m+1)); lra).
   pose proof (proj1 (@filterlim_locally R R_UniformSpace (locally m) _ (fun t => f t p c) (f m p c)) C (mkposreal eps He)) as [d Hd]. exists d. split. apply cond_pos. intros x Hx. rewrite Rabs_minus_sym. apply Rlt_le. apply (Hd x). change (Rabs (x-m)<d). now rewrite Rabs_minus_sym.
 - exists d. split; auto. intros x Hx p c. exact (Hd (p,c) (tous_in p c) x Hx). Qed.
(* ---- la suite constante n, n, n, ... et la meme suite brisee a la place N ---- *)
Definition cst_ (n:nat) := fun _:nat => n.
Definition brise (n N j:nat) := if Nat.eqb j N then S n else n.
Lemma brise_np n N : ~se_repete (brise n N).
Proof. intros [p [p1 H]]. specialize (H N). unfold brise in H. rewrite Nat.eqb_refl in H. destruct (Nat.eqb (N+p) N) eqn:E. apply Nat.eqb_eq in E. lia. lia. Qed.
Lemma debut_c n k : debut (cst_ n) k = (k*mR n)%nat. Proof. induction k as [|k IH]. reflexivity. cbn [debut]. rewrite IH. unfold cst_. lia. Qed.
Lemma mot_c n l : mot (cst_ n) l = tyi n (l mod mR n).
Proof. pose proof (mR1 n) as m1. pose proof (Nat.div_mod l (mR n) ltac:(lia)) as D. pose proof (Nat.mod_upper_bound l (mR n) ltac:(lia)) as B. unfold mot. replace l with (debut (cst_ n) (l/mR n)+l mod mR n)%nat at 1 by (rewrite debut_c; lia). rewrite pos_uni by exact B. reflexivity. Qed.
Lemma debut_b n N k : (k<=N)%nat -> debut (brise n N) k = (k*mR n)%nat.
Proof. induction k as [|k IH]; intro H. reflexivity. cbn [debut]. rewrite IH by lia. unfold brise. replace (Nat.eqb k N) with false by (symmetry; apply Nat.eqb_neq; lia). lia. Qed.
Lemma mot_b n N l : (l<=N)%nat -> mot (brise n N) l = mot (cst_ n) l.
Proof. intro H. destruct (Nat.eq_dec N 0) as [->|N0]. replace l with 0%nat by lia. reflexivity. rewrite mot_c. pose proof (mR1 n) as m1. pose proof (Nat.div_mod l (mR n) ltac:(lia)) as D. pose proof (Nat.mod_upper_bound l (mR n) ltac:(lia)) as B.
 set (k := (l/mR n)%nat) in *. set (i := (l mod mR n)%nat) in *. assert (kN: (k<N)%nat) by nia. assert (E: brise n N k = n) by (unfold brise; replace (Nat.eqb k N) with false by (symmetry; apply Nat.eqb_neq; lia); reflexivity).
 unfold mot. replace l with (debut (brise n N) k+i)%nat by (rewrite debut_b by lia; lia). rewrite pos_uni by (rewrite E; exact B). now rewrite E. Qed.
Lemma per_c n l : tyP (mot (cst_ n)) (mR n) (Z.of_nat l) = mot (cst_ n) l.
Proof. pose proof (mR1 n) as m1. set (m := mR n) in *. unfold tyP. cbv zeta. replace (Z.to_nat (Z.of_nat l mod (2*Z.of_nat m))) with (l mod (2*m))%nat by (replace (2*Z.of_nat m)%Z with (Z.of_nat (2*m)) by lia; rewrite <- Nat2Z.inj_mod; now rewrite Nat2Z.id).
 pose proof (Nat.div_mod l (2*m) ltac:(lia)) as D. pose proof (Nat.mod_upper_bound l (2*m) ltac:(lia)) as B. set (r := (l mod (2*m))%nat) in *. set (q := (l/(2*m))%nat) in *.
 assert (R: (l mod m = r mod m)%nat). { rewrite D. replace (2*m*q+r)%nat with (r+(2*q)*m)%nat by lia. apply Nat.mod_add. lia. } rewrite !mot_c. fold m. rewrite R.
 destruct (Nat.leb r m) eqn:E. reflexivity. apply Nat.leb_gt in E. assert (R2: (r mod m = r-m)%nat). { replace r with ((r-m)+1*m)%nat at 1 by lia. rewrite Nat.mod_add by lia. apply Nat.mod_small. lia. } rewrite R2. rewrite (Nat.mod_small (2*m-r) m) by lia.
 replace (2*m-r)%nat with (m-(r-m))%nat by lia. unfold m. rewrite tyi_r by (fold m; lia). now rewrite rv_rv. Qed.
Lemma types_egaux n N l : (Z.abs l<=Z.of_nat N)%Z -> tyP (mot (cst_ n)) (mR n) l = tyI (mot (brise n N)) l.
Proof. intro H. pose proof (mR1 n) as m1. assert (w0: mot (cst_ n) 0 = LB) by reflexivity. assert (P: forall k:nat, (k<=N)%nat -> tyP (mot (cst_ n)) (mR n) (Z.of_nat k) = tyI (mot (brise n N)) (Z.of_nat k)) by (intros k Hk; rewrite per_c,tyI_n; symmetry; now apply mot_b).
 destruct (Z_le_dec 0 l) as [q|q]. replace l with (Z.of_nat (Z.to_nat l)) by lia. apply P. lia. replace l with (-Z.of_nat (Z.to_nat (-l)))%Z by lia. assert (wM: mot (cst_ n) (mR n) = LB) by (apply mot_LB; exists 1%nat; rewrite debut_c; lia). rewrite (tyP_sym (mot (cst_ n)) w0 (mR n) (Nat.lt_le_incl _ _ m1) wM). rewrite tyI_sym by reflexivity. now rewrite P by lia. Qed.
(* ---- l'enonce ---- *)
(* au depart, chaque coordonnee de chaque corps differe d'au plus eps d'un mouvement a l'autre *)
Definition departs_voisins (eps:R) (q q':mouvement) := (Rabs (x1 q 0-x1 q' 0)<=eps /\ Rabs (y1 q 0-y1 q' 0)<=eps) /\ (Rabs (x2 q 0-x2 q' 0)<=eps /\ Rabs (y2 q 0-y2 q' 0)<=eps) /\ (Rabs (x3 q 0-x3 q' 0)<=eps /\ Rabs (y3 q 0-y3 q' 0)<=eps).
Lemma petit2 eps : 0<eps -> exists N, 2*(63/64)^N<eps.
Proof. intro H. destruct (pow_lt_1_zero (63/64) ltac:(rewrite Rabs_right; lra) (eps/2) ltac:(lra)) as [n Hn]. exists n. specialize (Hn n (Nat.le_refl n)). rewrite Rabs_right in Hn by (apply Rle_ge,Rlt_le,pow_lt; lra). lra. Qed.
(* au depart, a l'arret, l'energie du mouvement mv 1 f se lit sur l'etat f 0 *)
Lemma ene_energie f : bon (f 0) -> nul (f 0) -> ene (f 0) = -1 -> energie 1 1 1 (mv 1 f) 0 = -1.
Proof. intros B N En. destruct (dis 1 ltac:(lra) f 0 B) as [d13 [d12 d23]]. pose proof (nul_arret f 0 N) as A0. destruct A0 as [[a b] [[a' b'] [a'' b'']]]. unfold energie,cinetique,potentiel. rewrite a,b,a',b',a'',b'',d12,d13,d23. unfold ene in En. destruct (N A3) as [u3 v3]. destruct (N A2) as [u2 v2]. destruct (N A1) as [u1 v1]. rewrite u1,u2,u3,v1,v2,v3 in En. unfold Rdiv. rewrite !Rinv_inv. lra. Qed.
(* Pour tout entier n, il existe un mouvement periodique q de trois masses egales, solution de la loi de Newton pour tout temps, sans collision, d'energie -1, a l'arret a l'instant 0 et de nouveau
   a l'instant P, apres exactement 265 + 16 n alignements, et qui repasse par les memes places apres la duree 2P. Et pour tout eps > 0, il existe un second mouvement q', sans collision, lui aussi
   d'energie -1 et a l'arret a l'instant 0, dont le depart differe de celui de q d'au plus eps (chaque coordonnee de chaque corps), qui ne s'arrete plus jamais et ne se repete jamais, et qui
   reste borne, avec une borne M qui ne depend ni de n ni de eps. (L'energie est la meme : le second n'est donc pas un simple agrandissement ou retrecissement d'un mouvement sans rapport.) *)
Theorem voisins : exists M:R, forall n:nat, exists (q:mouvement) (P:R),
 solution_globale 1 1 1 q /\ arret q 0 /\ energie 1 1 1 q 0 = -1 /\ 0<P /\ arret q P /\ (forall t, memes_places q (t+2*P) t) /\
 (exists tau:nat->R, 0<tau 0%nat /\ (forall i, tau i<tau (S i)) /\ tau (264+16*n)%nat<P /\ forall t, 0<=t<=P -> (aligne q t <-> exists i, (i<265+16*n)%nat /\ tau i = t)) /\
 forall eps:R, 0<eps -> exists q':mouvement,
 solution_globale 1 1 1 q' /\ arret q' 0 /\ energie 1 1 1 q' 0 = -1 /\ (forall t, borne_par M q' t) /\ (forall t, t<>0 -> ~arret q' t) /\ (forall T, T<>0 -> ~forall t, memes_places q' (t+T) t) /\
 departs_voisins eps q q'.
Proof. destruct atlas9c as [NP [NF [NB [TP [TF [TB [TM [a [b [HP [HF [HB [HR [UP [UF [UB AF]]]]]]]]]]]]]]]]. set (d := /IZR (2^12)). assert (d0: 0<d) by (apply Rinv_0_lt_compat,IZR_lt; reflexivity).
 exists (2*(1+Cb d TM)). intros n. set (m := mR n). pose proof (mR1 n) as m1. fold m in m1. assert (wm: mot (cst_ n) m = LB) by (apply mot_LB; exists 1%nat; rewrite debut_c; unfold m; lia).
 set (ty := tyP (mot (cst_ n)) m).
 assert (Hb: forall l, bon6 (ty l)) by (intro; apply tyP_bon; apply mot_bon). assert (Hc: forall l, comp6 (ty l) (ty (l+1)%Z)) by (intro; apply tyP_comp; auto using mot_0,mot_bon,mot_comp; lia).
 destruct (chaine_ex kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc) as [z [s HZ]].
 assert (y0: forall l, ty (2*Z.of_nat 0-l)%Z = rv6 (ty l)) by (intro l; apply tyP_sym; auto using mot_0; lia). assert (yM: forall l, ty (2*Z.of_nat m-l)%Z = rv6 (ty l)) by (intro l; apply tyP_symM; auto using mot_0; lia).
 assert (t0: ty (Z.of_nat 0) = LB) by (unfold ty; rewrite tyP_i by lia; apply mot_0). assert (tM: ty (Z.of_nat m) = LB) by (unfold ty; rewrite tyP_i by lia; exact wm).
 (* le mouvement periodique *)
 pose proof (arret_o kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 ty Hb Hc z s HZ 0%nat t0 y0) as A0. pose proof (arret_o kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 ty Hb Hc z s HZ m tM yM) as AM.
 replace (mil TP TF TB ty s 0-mil TP TF TB ty s 0) with 0 in A0 by ring. set (P := mil TP TF TB ty s m-mil TP TF TB ty s 0) in *.
 pose proof (tau_S kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as TS. pose proof (tau_0 kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as T0. pose proof tm9_0 as t9.
 set (ta := tau TP TF TB ty s) in *. assert (Tl: forall a b, (a<b)%nat -> ta a<ta b). { intros a' b' H. induction b' as [|b' IH]. lia. pose proof (TS b'). destruct (Nat.eq_dec a' b') as [->|N]. lra. specialize (IH ltac:(lia)). lra. }
 assert (EP: P = (ta (m-1)%nat+ta m)/2). { unfold P,ta,tau. unfold mil at 1. replace (S (m-1)) with m by lia. replace (Z.of_nat (S m)) with (Z.of_nat m+1)%Z by lia. field. }
 assert (P1: ta (m-1)%nat<P<ta m) by (rewrite EP; pose proof (Tl (m-1)%nat m ltac:(lia)); lra).
 assert (Pp: 0<P). { pose proof (Tl 0%nat (m-1)%nat ltac:(lia)). lra. }
 pose proof (Qo_sol kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as So. set (f := Qo cP9 cF9 TP TF TB ty z s) in *.
 assert (Bf: forall t, bon (f t)) by (intro t; apply (So (t-1) (t+1)); lra). assert (n0: nul (f 0)) by (apply arret_nul; auto). assert (nP: nul (f P)) by (apply arret_nul; auto).
 assert (per: forall t, f (t+2*P) = f t). { intro t. replace (t+2*P) with (P+(t+P)) by ring. rewrite (sym_arret f _ So nP). replace (P-(t+P)) with (0-t) by ring. rewrite <- (sym_arret f _ So n0). f_equal. ring. }
 exists (mv 1 f),P. split. exact (Qo_glob kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ). split. exact A0.
 split. { apply ene_energie; [apply Bf|exact n0|]. apply (eneQ kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ). }
 split. exact Pp. split. exact AM.
 split. { intro t. unfold memes_places; cbn [mv x1 y1 x2 y2 x3 y3]. rewrite per. repeat split. }
 split. { exists ta. split. exact T0. split. { intro i. pose proof (TS i). lra. } assert (m265: m = (265+16*n)%nat) by (unfold m,mR,nF; lia). split. { replace (264+16*n)%nat with (m-1)%nat by lia. apply P1. } rewrite <- m265.
   intros t Ht. unfold f. rewrite (tau_tous kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ t) by lra. fold ta. split; [|intros [i [_ E]]; exists i; exact E]. intros [i E]. exists i. split; auto. destruct (Nat.lt_ge_cases i m) as [q|q]; auto. exfalso. destruct (Nat.eq_dec i m) as [->|K]. lra. pose proof (Tl m i ltac:(lia)). lra. }
 intros eps He.
 (* un rayon pour l'etat au dernier alignement avant l'arret, puis une longueur N *)
 set (Q := Qz cP9 cF9 TP TF TB ty z s). pose proof (QsG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as SQ. fold Q in SQ.
 assert (Q00: Q 0 = S6 (cF9 nF (z 0%Z))). { destruct (QokG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ) as [_ [E _]]. unfold Q. rewrite E. unfold Wz. change 0%Z with (Z.of_nat 0). rewrite t0. reflexivity. }
 pose proof (sain_G kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ 0%Z) as Sa. unfold Wz in Sa. change 0%Z with (Z.of_nat 0) in Sa. rewrite t0 in Sa. cbn [gau] in Sa. change (Z.of_nat 0) with 0%Z in Sa.
 assert (Mil: forall ty' s', ty' 0%Z = LB -> mil TP TF TB ty' s' 0 = (a+b*s' 0%Z)/2). { intros ty' s' E. unfold mil. change (Z.of_nat 0) with 0%Z. rewrite tzSG,tz0G,E. cbn [Tt]. rewrite AF. field. }
 assert (TM0: 0<=TM). { pose proof (UB 0 ltac:(rewrite Rabs_R0; lra)) as u. pose proof (maillon_l) as _. pose proof (tziG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty Hb Hc z s HZ 0%Z) as q. rewrite tzSG,tz0G in q. change 0%Z with (Z.of_nat 0) in q. rewrite t0 in q. cbn [Tt] in q. destruct HZ as [_ hs _]. pose proof (UB _ (hs (Z.of_nat 0))). lra. }
 destruct (dep_cont Q TM TM0 SQ (eps/4) ltac:(lra)) as [e1 [e10 He1]]. destruct (S6_proche P_ (posF9 nF) (z 0%Z) Sa e1 e10) as [e2 [e20 He2]]. destruct (sol_proche Q (mil TP TF TB ty s 0) SQ (eps/4) ltac:(lra)) as [e3 [e30 He3]].
 set (x := Rmin e2 (e3/(Rabs b+1))). pose proof (Rabs_pos b) as b0. assert (x0: 0<x) by (unfold x; apply Rmin_pos; auto; apply Rdiv_lt_0_compat; lra). destruct (petit2 x x0) as [N HN].
 (* le mouvement qui ne se repete pas *)
 set (e' := brise n N). set (ty' := tyI (mot e')).
 assert (Hb': forall l, bon6 (ty' l)) by (intro; apply tyI_bon; apply mot_bon). assert (Hc': forall l, comp6 (ty' l) (ty' (l+1)%Z)) by (intro; apply tyI_comp; [apply mot_0|apply mot_bon|apply mot_comp]).
 destruct (chaine_ex kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB eq_refl S0 S1 ty' Hb' Hc') as [z' [s' HZ']]. assert (t0': ty' 0%Z = LB) by reflexivity.
 pose proof (Qo_sol kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty' Hb' Hc' z' s' HZ') as So'. set (f' := Qo cP9 cF9 TP TF TB ty' z' s') in *.
 assert (Bf': forall t, bon (f' t)) by (intro t; apply (So' (t-1) (t+1)); lra).
 assert (A0': arret (mv 1 f') 0). { pose proof (arret_o kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB HR eq_refl S0 S1 ty' Hb' Hc' z' s' HZ' 0%nat) as A. replace (mil TP TF TB ty' s' 0-mil TP TF TB ty' s' 0) with 0 in A by ring. apply A. reflexivity. intro l. apply (tyI_sym (mot e')). apply mot_0. }
 assert (n0': nul (f' 0)) by (apply arret_nul; auto).
 assert (Ar': (exists t, t<>0 /\ arret (mv 1 f') t) -> se_repete e').
 { intros [t [Ht A]]. assert (V: exists u, 0<u /\ arret (mv 1 f') u). { destruct (Rlt_le_dec 0 t) as [q|q]. exists t. split; [exact q|exact A]. exists (-t). split. clear - q Ht. lra. apply nul_arret. pose proof (sym_arret f' 0 So' n0' (-t)) as Sy. replace (0- -t) with t in Sy by ring. rewrite Rplus_0_l in Sy. rewrite Sy. pose proof (arret_nul f' t (Bf' t) A) as K. rewrite nul_trv by exact K. exact K. }
   destruct V as [u [Hu Au]]. destruct (arret_apres kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 KP9 KF9 ty' Hb' Hc' z' s' HZ' u Hu eq_refl Au) as [l [l1 [l2 l3]]]. exact (deux_centres e' l l1 l2 l3). }
 assert (NA: forall t, t<>0 -> ~arret (mv 1 f') t) by (intros t Ht A; apply (brise_np n N); apply Ar'; exists t; split; [exact Ht|exact A]).
 pose proof (Qo_glob kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty' Hb' Hc' z' s' HZ') as Gl'. fold f' in Gl'.
 (* les deux departs sont voisins *)
 set (Q' := Qz cP9 cF9 TP TF TB ty' z' s'). pose proof (QsG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty' Hb' Hc' z' s' HZ') as SQ'. fold Q' in SQ'.
 assert (Q00': Q' 0 = S6 (cF9 nF (z' 0%Z))). { destruct (QokG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty' Hb' Hc' z' s' HZ') as [_ [E _]]. unfold Q'. rewrite E. unfold Wz. rewrite t0'. reflexivity. }
 destruct (proche kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 HP HF HB ty ty' Hb z z' s s' HZ HZ' N (types_egaux n N) N (Nat.le_refl N) 0%Z ltac:(lia)) as [D1 D2].
 assert (xa: x<=e2) by apply Rmin_l. assert (xb: x<=e3/(Rabs b+1)) by apply Rmin_r.
 assert (Dq: forall p c, Rabs (Q 0 p c-Q' 0 p c)<=e1). { intros p c. rewrite Q00,Q00'. apply He2. intro i. pose proof (D1 i). lra. }
 set (mu := mil TP TF TB ty s 0) in *. set (mu' := mil TP TF TB ty' s' 0).
 assert (Dm: Rabs (mu-mu')<e3). { unfold mu,mu'. rewrite !Mil by auto. replace ((a+b*s 0%Z)/2-(a+b*s' 0%Z)/2) with (b*(s 0%Z-s' 0%Z)/2) by field. unfold Rdiv. rewrite !Rabs_mult,(Rabs_right (/2)) by lra. assert (Rabs (s 0%Z-s' 0%Z)<e3/(Rabs b+1)) by lra.
   assert (Rabs b*Rabs (s 0%Z-s' 0%Z)<=(Rabs b+1)*(e3/(Rabs b+1))) by (apply Rmult_le_compat; try apply Rabs_pos; lra). replace ((Rabs b+1)*(e3/(Rabs b+1))) with e3 in H0 by (field; lra). lra. }
 assert (mu0: 0<=mu'<=TM). { pose proof (mil0 kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty' Hb' Hc' z' s' HZ') as q. fold mu' in q. split. lra. assert (2*mu' = TB (s' 0%Z)) by (unfold mu'; rewrite Mil by auto; rewrite AF; field). destruct HZ' as [_ hs _]. pose proof (UB _ (hs 0%Z)). lra. }
 assert (V: forall p c, Rabs (f 0 p c-f' 0 p c)<=eps/2). { intros p c. unfold f,f',Qo. fold mu mu' Q Q'. rewrite !Rplus_0_r. replace (Q mu p c-Q' mu' p c) with ((Q mu p c-Q mu' p c)+(Q mu' p c-Q' mu' p c)) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (He3 mu' Dm p c). pose proof (He1 Q' SQ' Dq mu' mu0 p c). lra. }
 exists (mv 1 f'). split. exact Gl'. split. exact A0'.
 split. { apply ene_energie; [apply Bf'|exact n0'|]. apply (eneQ kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 ty' Hb' Hc' z' s' HZ'). }
 split. exact (borneG kP9 kF9 cP9 cF9 NP NF NB TP TF TB tm9 tm9_0 HP HF HB eq_refl S0 S1 d TM d0 basP basF UP UF UB ty' Hb' Hc' z' s' HZ' n0').
 split. exact NA. split. { intros T HT Me. apply (NA T HT). apply periode_arret; [exact Gl'|exact A0'|exact Me]. }
 assert (L: forall al be:R, Rabs al<=2 -> Rabs be<=2 -> forall c, Rabs ((al*f 0 A3 c+be*f 0 A2 c)/(2+1)-(al*f' 0 A3 c+be*f' 0 A2 c)/(2+1))<=eps).
 { intros al be ha hb c. replace ((al*f 0 A3 c+be*f 0 A2 c)/(2+1)-(al*f' 0 A3 c+be*f' 0 A2 c)/(2+1)) with ((al*(f 0 A3 c-f' 0 A3 c)+be*(f 0 A2 c-f' 0 A2 c))/3) by field. unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/3)) by lra.
   pose proof (Rabs_triang (al*(f 0 A3 c-f' 0 A3 c)) (be*(f 0 A2 c-f' 0 A2 c))) as T. rewrite !Rabs_mult in T. pose proof (V A3 c). pose proof (V A2 c). assert (Rabs al*Rabs (f 0 A3 c-f' 0 A3 c)<=2*(eps/2)) by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs be*Rabs (f 0 A2 c-f' 0 A2 c)<=2*(eps/2)) by (apply Rmult_le_compat; auto using Rabs_pos). lra. }
 assert (r: forall r:R, r = 1 \/ r = -1 \/ r = 1+1 \/ r = -2 -> Rabs r<=2) by (intros r [->|[->|[->| ->]]]; unfold Rabs; destruct (Rcase_abs _); lra).
 unfold departs_voisins; cbn [mv x1 y1 x2 y2 x3 y3]. repeat split; apply L; apply r; auto. Qed.
Print Assumptions voisins.
