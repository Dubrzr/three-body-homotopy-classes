(* Maillons dependant du moment j : contraction, vol avec son angle, dependance continue. Un vol accepte par le calcul en donne un ; on les renverse et on les reflechit. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Sym Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 EtatJ CodeJ DepartJ LienJ AppliJ VolsJ Proche AngleJ TourJ VolJ.
Import ListNotations. Open Scope R_scope.
Record mlJ (tm j0:R) (k:nat) (cL cR:v4->v4) (N:R->v4->v4->R->i5->R) (TT:R->R) (th:R->v4->v4->R->R) (n:Z) := {
 ml_c : forall j, Rabs j<=j0 -> contr (N j);
 ml_v : forall j z z' t, Rabs j<=j0 -> bx z -> bx z' -> Rabs t<=1 -> (forall i, N j z z' t i = own z z' t i) -> volJ tm j k (cL z) (cR z') (TT t) (th j z z' t) n;
 ml_j : forall j z z' t, Rabs j<=j0 -> bx z -> bx z' -> Rabs t<=1 -> forall e, 0<e -> exists d, 0<d /\ forall j', Rabs j'<=j0 -> Rabs (j'-j)<d -> forall i, Rabs (N j' z z' t i-N j z z' t i)<=e;
 ml_t : forall j z z' t, Rabs j<=j0 -> bx z -> bx z' -> Rabs t<=1 -> forall e, 0<e -> exists d, 0<d /\ forall j' u u' s, Rabs j'<=j0 -> bx u -> bx u' -> Rabs s<=1 -> Rabs (j'-j)<d -> (forall i, Rabs (u i-z i)<d) -> (forall i, Rabs (u' i-z' i)<d) -> Rabs (s-t)<d -> Rabs (th j' u u' s-th j z z' t)<e;
 ml_b : forall j z z' t, Rabs (th j z z' t)<=2*PI }.
Lemma contr_rN N : contr N -> contr (rN N).
Proof. intros [L IN]. constructor. - intros z z' t u u' s de Hz Hz' Ht Hu Hu' Hs d0 D1 D2 D3 i. unfold rN. apply L; auto using sw_bx; intros [| | |]; unfold sw; auto. - intros z z' t Hz Hz' Ht i. unfold rN. apply IN; auto using sw_bx. Qed.
Definition rth (th:R->v4->v4->R->R) : R->v4->v4->R->R := fun j z z' t => -th (-j) (sw z') (sw z) t.
Definition mth (th:R->v4->v4->R->R) : R->v4->v4->R->R := fun j z z' t => th j (sw z') (sw z) t.
Definition rNJ (N:R->v4->v4->R->i5->R) : R->v4->v4->R->i5->R := fun j => rN (N (-j)).
Definition mNJ (N:R->v4->v4->R->i5->R) : R->v4->v4->R->i5->R := fun j => rN (N j).
Lemma mlJ_rev tm j0 k cL cR N TT th n : mlJ tm j0 k cL cR N TT th n -> mlJ tm j0 (rk k) (rC cR) (rC cL) (rNJ N) TT (rth th) (-n).
Proof. intros [C V J T B]. assert (oj: forall j, Rabs j<=j0 -> Rabs (-j)<=j0) by (intros; now rewrite Rabs_Ropp). constructor.
 - intros j Hj. apply contr_rN. now apply C,oj.
 - intros j z z' t Hj Hz Hz' Ht H. unfold rC,rth. pose proof (volJ_rev tm (-j) k (cL (sw z')) (cR (sw z)) (TT t) (th (-j) (sw z') (sw z) t) n) as Q. rewrite Ropp_involutive in Q. apply Q. apply V; auto using sw_bx. intro i. replace i with (io (io i)) by (destruct i; reflexivity). rewrite own_sw. apply (H (io i)).
 - intros j z z' t Hj Hz Hz' Ht e He. destruct (J (-j) (sw z') (sw z) t (oj j Hj) (sw_bx _ Hz') (sw_bx _ Hz) Ht e He) as [d [d0 H]]. exists d. split; auto. intros j' Hj' D i. unfold rNJ,rN. apply H; auto. replace (-j'--j) with (-(j'-j)) by ring. now rewrite Rabs_Ropp.
 - intros j z z' t Hj Hz Hz' Ht e He. destruct (T (-j) (sw z') (sw z) t (oj j Hj) (sw_bx _ Hz') (sw_bx _ Hz) Ht e He) as [d [d0 H]]. exists d. split; auto. intros j' u u' s Hj' Hu Hu' Hs D1 D2 D3 D4. unfold rth. match goal with |- Rabs (-?a--?b)<_ => replace (-a--b) with (-(a-b)) by ring end. rewrite Rabs_Ropp. apply H; auto using sw_bx.
   replace (-j'--j) with (-(j'-j)) by ring. now rewrite Rabs_Ropp. intros [| | |]; unfold sw; apply D3. intros [| | |]; unfold sw; apply D2.
 - intros. unfold rth. rewrite Rabs_Ropp. apply B. Qed.
Lemma mlJ_mir tm j0 k cL cR N TT th n : mlJ tm j0 k cL cR N TT th n -> mlJ tm j0 k (mC cR) (mC cL) (mNJ N) TT (mth th) n.
Proof. intros [C V J T B]. constructor.
 - intros j Hj. apply contr_rN. now apply C.
 - intros j z z' t Hj Hz Hz' Ht H. unfold mC,mth. apply volJ_mir. apply V; auto using sw_bx. intro i. replace i with (io (io i)) by (destruct i; reflexivity). rewrite own_sw. apply (H (io i)).
 - intros j z z' t Hj Hz Hz' Ht e He. destruct (J j (sw z') (sw z) t Hj (sw_bx _ Hz') (sw_bx _ Hz) Ht e He) as [d [d0 H]]. exists d. split; auto. intros j' Hj' D i. unfold mNJ,rN. now apply H.
 - intros j z z' t Hj Hz Hz' Ht e He. destruct (T j (sw z') (sw z) t Hj (sw_bx _ Hz') (sw_bx _ Hz) Ht e He) as [d [d0 H]]. exists d. split; auto. intros j' u u' s Hj' Hu Hu' Hs D1 D2 D3 D4. unfold mth. apply H; auto using sw_bx. intros [| | |]; unfold sw; apply D3. intros [| | |]; unfold sw; apply D2.
 - intros. unfold mth. apply B. Qed.
(* les cinq conditions d'arrivee dependent continument de l'etat *)
Lemma mult_proche (a b e:R) : 0<e -> exists d, 0<d /\ forall a' b', Rabs (a'-a)<d -> Rabs (b'-b)<d -> Rabs (a'*b'-a*b)<e.
Proof. intro He. set (M := Rabs a+Rabs b+1). assert (M0: 1<=M) by (unfold M; pose proof (Rabs_pos a); pose proof (Rabs_pos b); lra). assert (q0: 0<e/(2*M)) by (apply Rdiv_lt_0_compat; lra). exists (Rmin 1 (e/(2*M))). split. apply Rmin_pos; lra. intros a' b' Ha Hb. pose proof (Rmin_l 1 (e/(2*M))). pose proof (Rmin_r 1 (e/(2*M))).
 set (d := Rmin 1 (e/(2*M))) in *. replace (a'*b'-a*b) with ((a'-a)*(b'-b)+(a'-a)*b+a*(b'-b)) by ring. eapply Rle_lt_trans; [apply Rabs_triang|]. pose proof (Rabs_triang ((a'-a)*(b'-b)) ((a'-a)*b)) as t. rewrite !Rabs_mult in *.
 assert (0<d) by (unfold d; apply Rmin_pos; lra). pose proof (Rabs_pos (a'-a)). pose proof (Rabs_pos (b'-b)). pose proof (Rabs_pos a). pose proof (Rabs_pos b). assert (Rabs (a'-a)*Rabs (b'-b)<=d*1) by (apply Rmult_le_compat; lra). assert (Rabs (a'-a)*Rabs b<=d*Rabs b) by (apply Rmult_le_compat_r; lra). assert (Rabs a*Rabs (b'-b)<=Rabs a*d) by (apply Rmult_le_compat_l; lra).
 assert (Q: d*1+d*Rabs b+Rabs a*d<=e/2). { replace (d*1+d*Rabs b+Rabs a*d) with (d*M) by (unfold M; ring). apply Rle_trans with (e/(2*M)*M). apply Rmult_le_compat_r; lra. apply Req_le. field. lra. } lra. Qed.
Lemma arr_proche k (y:etat) e : 0<e -> exists d, 0<d /\ forall y':etat, (forall p c, Rabs (y' p c-y p c)<d) -> forall i, Rabs (arr k y' i-arr k y i)<e.
Proof. intro He. assert (P2: forall a b c f:pa*co, exists d, 0<d /\ forall y':etat, (forall p c, Rabs (y' p c-y p c)<d) -> Rabs ((y' (fst a) (snd a)*y' (fst b) (snd b)+y' (fst c) (snd c)*y' (fst f) (snd f))-(y (fst a) (snd a)*y (fst b) (snd b)+y (fst c) (snd c)*y (fst f) (snd f)))<e /\
   Rabs ((y' (fst a) (snd a)*y' (fst b) (snd b)-y' (fst c) (snd c)*y' (fst f) (snd f))-(y (fst a) (snd a)*y (fst b) (snd b)-y (fst c) (snd c)*y (fst f) (snd f)))<e).
 { intros a b c f. destruct (mult_proche (y (fst a) (snd a)) (y (fst b) (snd b)) (e/2) ltac:(lra)) as [d1 [d10 H1]]. destruct (mult_proche (y (fst c) (snd c)) (y (fst f) (snd f)) (e/2) ltac:(lra)) as [d2 [d20 H2]]. exists (Rmin d1 d2). split. now apply Rmin_pos. intros y' Hy. pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2).
   pose proof (H1 (y' (fst a) (snd a)) (y' (fst b) (snd b)) ltac:(eapply Rlt_le_trans; [apply Hy|auto]) ltac:(eapply Rlt_le_trans; [apply Hy|auto])) as q1. pose proof (H2 (y' (fst c) (snd c)) (y' (fst f) (snd f)) ltac:(eapply Rlt_le_trans; [apply Hy|auto]) ltac:(eapply Rlt_le_trans; [apply Hy|auto])) as q2.
   apply Rabs_def2 in q1,q2. split; apply Rabs_def1; lra. }
 set (q3 := cote k K3). set (q4 := cote k K4). destruct (P2 (q3,CX) (q3,CU) (q3,CY) (q3,CV)) as [d1 [d10 H1]]. destruct (P2 (q4,CX) (q4,CU) (q4,CY) (q4,CV)) as [d2 [d20 H2]]. destruct (P2 (A3,CX) (A2,CY) (A3,CY) (A2,CX)) as [d3 [d30 H3]]. cbn [fst snd] in *.
 set (d := Rmin e (Rmin d1 (Rmin d2 d3))). assert (D: 0<d /\ d<=e /\ d<=d1 /\ d<=d2 /\ d<=d3). { unfold d. split. repeat apply Rmin_pos; auto. pose proof (Rmin_l e (Rmin d1 (Rmin d2 d3))). pose proof (Rmin_r e (Rmin d1 (Rmin d2 d3))). pose proof (Rmin_l d1 (Rmin d2 d3)). pose proof (Rmin_r d1 (Rmin d2 d3)). pose proof (Rmin_l d2 d3). pose proof (Rmin_r d2 d3). lra. }
 destruct D as [d0 [e0 [e1 [e2 e3]]]]. exists d. split; auto. intros y' Hy i. destruct i; unfold arr; try (eapply Rlt_le_trans; [apply Hy|auto]; fail); unfold rv,aire.
 - apply H1. intros. eapply Rlt_le_trans; [apply Hy|auto]. - apply H2. intros. eapply Rlt_le_trans; [apply Hy|auto]. - apply H3. intros. eapply Rlt_le_trans; [apply Hy|auto]. Qed.
Section V.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Variable cz:pa->pa->BigZ.t. Hypothesis Hcz : forall p q, IZR (zz (cz p q)) = cr 1 p q.
Variables iM iD : nat.
Variables (N0:nat) (n10 m90 d60:BigZ.t). Hypotheses (Hn0:zz n10 = (3*Z.of_nat (S N0))%Z)(H90:zz m90 = (9^Z.of_nat (S N0))%Z)(H60:zz d60 = (6*Z.of_nat (S N0))%Z).
Variables (N:nat) (n1 m9 d6:BigZ.t). Hypotheses (Hn:zz n1 = (3*Z.of_nat (S N))%Z)(H9:zz m9 = (9^Z.of_nat (S N))%Z)(H6:zz d6 = (6*Z.of_nat (S N))%Z).
Lemma carte_proche (A:pos) (z:v4) i e : 0<e -> exists d, 0<d /\ forall u:v4, (forall k, Rabs (u k-z k)<d) -> Rabs (carte P A u i-carte P A z i)<e.
Proof. intro He. set (c := fun j => IZR (zz (re A i j))/un P*ta (ep A) j). set (S := Rabs (c K1)+Rabs (c K2)+Rabs (c K3)+Rabs (c K4)+1). assert (S0: 1<=S) by (unfold S; pose proof (Rabs_pos (c K1)); pose proof (Rabs_pos (c K2)); pose proof (Rabs_pos (c K3)); pose proof (Rabs_pos (c K4)); lra).
 exists (e/S). split. apply Rdiv_lt_0_compat; lra. intros u Hu. set (d := e/S) in *. rewrite carte_diff. unfold s4. replace (IZR (zz (re A i K1))/un P*(ta (ep A) K1*(u K1-z K1))+IZR (zz (re A i K2))/un P*(ta (ep A) K2*(u K2-z K2))+IZR (zz (re A i K3))/un P*(ta (ep A) K3*(u K3-z K3))+IZR (zz (re A i K4))/un P*(ta (ep A) K4*(u K4-z K4)))
   with (c K1*(u K1-z K1)+c K2*(u K2-z K2)+c K3*(u K3-z K3)+c K4*(u K4-z K4)) by (unfold c; ring).
 assert (K: forall j, Rabs (c j*(u j-z j))<=Rabs (c j)*d) by (intro j; rewrite Rabs_mult; apply Rmult_le_compat_l; [apply Rabs_pos|left; apply Hu]). pose proof (K K1) as k1. pose proof (K K2) as k2. pose proof (K K3) as k3. pose proof (K K4) as k4.
 pose proof (Rabs_triang (c K1*(u K1-z K1)+c K2*(u K2-z K2)+c K3*(u K3-z K3)) (c K4*(u K4-z K4))). pose proof (Rabs_triang (c K1*(u K1-z K1)+c K2*(u K2-z K2)) (c K3*(u K3-z K3))). pose proof (Rabs_triang (c K1*(u K1-z K1)) (c K2*(u K2-z K2))).
 assert (dS: d*S = e) by (unfold d; field; lra). assert (0<d) by (unfold d; apply Rdiv_lt_0_compat; lra). unfold S in dS. nra. Qed.
Theorem vers_maillonj tm j0 jB A A' V sig kc L kb : (forall j, Rabs j<=j0 -> inb P Sc j jB) -> lienj_ok P Sc cz iM iD N0 n10 m90 d60 N n1 m9 d6 jB A A' V sig kc L kb = true -> lt2 (v_k V) -> tm<=hr (fst (v_h0 V)) (snd (v_h0 V)) ->
 exists n:Z, mlJ tm j0 (v_k V) (carte P A) (carte P A') (NJ P A A' V kc) (TJ P V) (fun j z _ t => ang sig (YJ P A V j z t)) n.
Proof. intros HB H Hk Ht0. pose proof (fun jm Hj => lien_thmj P Sc HS HP cz Hcz iM iD N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 A A' V kc L kb jm jB sig (HB jm Hj) H) as T. set (TT := TJ P V) in *. set (E := fun j z t => YJ P A V j z t).
 assert (F_HT: forall t, continuous TT t). { intro t. unfold TT,TJ. apply cadd. apply ccst. apply cmul. apply ccst. apply cadd. apply ccst. apply cmul. apply continuous_id. apply ccst. }
 destruct (Rle_dec 0 j0) as [J0|NJ]. 2:{ exists 0%Z. constructor; try (intros; exfalso; match goal with H: Rabs ?j<=j0 |- _ => pose proof (Rabs_pos j); lra end). intros. apply ang_b. }
 assert (j00: Rabs 0<=j0) by (rewrite Rabs_R0; exact J0).
 assert (F_HT0: forall t, Rabs t<=1 -> 0<TT t) by (intros t Ht; destruct (T 0 j00) as [_ [_ [_ [_ [_ q]]]]]; apply (q o4 t bx0 Ht)).
 assert (F_HC: forall z i x, continuous (fun m => carte P A (fun k => m*z k) i) x). { intros z i x. unfold carte,s4. apply cadd. apply ccst. repeat apply cadd; (apply cmul; [apply ccst|apply cmul; [apply ccst|apply cmul; [apply continuous_id|apply ccst]]]). }
 assert (F_HS: forall z j, bx z -> Rabs j<=j0 -> sainj (carte P A z) j) by (intros z j Hz Hj; destruct (T j Hj) as [_ [_ [_ [_ [_ q]]]]]; apply (q z 0 Hz); rewrite Rabs_R0; lra).
 assert (F_HE: forall j z t, Rabs j<=j0 -> bx z -> Rabs t<=1 -> exists f, volde (carte P A) TT j z t f /\ f (TT t) = E j z t). { intros j z t Hj Hz Ht. destruct (T j Hj) as [_ [_ [_ [q _]]]]. destruct (q z t Hz Ht) as [f [e [e0 [Sf [f0 fT]]]]]. exists f. split; auto. exists e. auto. }
 assert (F_HX: forall j z t p, Rabs j<=j0 -> bx z -> Rabs t<=1 -> E j z t p CX<>0). { intros j z t p Hj Hz Ht. destruct (T j Hj) as [_ [_ [_ [_ [q _]]]]]. pose proof (q z t Hz Ht p) as r. unfold E. destruct (Bool.eqb _ _); lra. }
 assert (F_H5: forall z i e, 0<e -> exists d, 0<d /\ forall u:v4, (forall k, Rabs (u k-z k)<d) -> Rabs (carte P A u i-carte P A z i)<e) by (intros; now apply carte_proche).
 destruct (tour_cst (carte P A) TT j0 E F_HT F_HT0 F_HC F_HS F_HE F_HX) as [m Hm].
 pose proof (E_proche (carte P A) TT j0 E F_HT F_HT0 F_HS F_HE F_H5) as PR.
 exists (m-(if sig then 0 else 3))%Z. constructor.
 - intros j Hj. apply (T j Hj).
 - intros j z z' t Hj Hz Hz' Ht Fx. destruct (T j Hj) as [_ [_ [q1 [_ [q2 _]]]]]. pose proof (q1 z z' t Hz Hz' Ht Fx) as Pa. pose proof (q2 z t Hz Ht) as Sg. destruct (passej_forme _ _ _ _ _ _ _ Hk Pa) as [Sw [Sw' [Tm [T0 [[c [s [cs Ey]]] [f [d [d0 [Sf [F0 [FT NZ]]]]]]]]]]].
   destruct (ang_ok (v_k V) sig (YJ P A V j z t) c s (carte P A' z') j Hk cs Sw' Ey Sg) as [Ec [Es Sa]]. change (E j z t) with (YJ P A V j z t). split; [exact Hk|]. split; [exact Sw|]. split; [exact Sw'|]. split; [exact (Rle_trans _ _ _ Ht0 Tm)|]. split; [exact T0|]. exists f,d. split; [exact d0|]. split; [exact Sf|]. split; [exact F0|]. split. rewrite FT,<- Ec,<- Es. exact Ey. split; [exact NZ|].
   assert (Vf: volde (carte P A) TT j z t f) by (exists d; split; [exact d0|split; [exact Sf|exact F0]]). pose proof (Hm j z t f Hj Hz Ht Vf FT) as Q. change (RInt (fun s => Wt (f s)) 0 (TT t) = satan (YJ P A V j z t)+IZR m*PI) in Q.
   assert (K: satan (YJ P A V j z t)+IZR m*PI = 3*ang sig (YJ P A V j z t)+IZR (m-(if sig then 0 else 3))*PI) by (rewrite Sa,minus_IZR; destruct sig; ring). exact (eq_trans Q K).
 - intros j z z' t Hj Hz Hz' Ht e He. set (C := fun i l => IZR (zz (v_C V i l))/IZR (2^zz kc)). set (S := fun i => s5 (fun l => Rabs (C i l))+1). assert (S0: forall i, 1<=S i). { intro i. unfold S,s5. pose proof (Rabs_pos (C i F1)). pose proof (Rabs_pos (C i F2)). pose proof (Rabs_pos (C i F3)). pose proof (Rabs_pos (C i F4)). pose proof (Rabs_pos (C i F5)). lra. }
   set (St := s5 S). assert (St0: forall i, S i<=St /\ 1<=St). { intro i. unfold St,s5. pose proof (S0 F1). pose proof (S0 F2). pose proof (S0 F3). pose proof (S0 F4). pose proof (S0 F5). destruct i; lra. } assert (e0: 0<e/St) by (apply Rdiv_lt_0_compat; [auto|pose proof (St0 F1); lra]).
   destruct (arr_proche (v_k V) (E j z t) (e/St) e0) as [d1 [d10 H1]]. destruct (PR j z t Hj Hz Ht d1 d10) as [d [d0 HD]]. exists d. split; auto. intros j' Hj' Dj i.
   assert (K: forall l, Rabs (arr (v_k V) (E j' z t) l-arr (v_k V) (E j z t) l)<e/St). { apply H1. intros p c. apply HD; auto. intro k. unfold Rminus. rewrite Rplus_opp_r,Rabs_R0. exact d0. unfold Rminus. rewrite Rplus_opp_r,Rabs_R0. exact d0. }
   unfold NJ,ResJ. fold (E j' z t) (E j z t). set (g' := fun l => arr (v_k V) (E j' z t) l). set (g := fun l => arr (v_k V) (E j z t) l). 
   match goal with |- Rabs ?x<=_ => replace x with (-s5 (fun l => C i l*(g' l-g l))) by (unfold s5,C,g,g'; ring) end. rewrite Rabs_Ropp. eapply Rle_trans; [apply s5_abs|]. apply Rle_trans with (s5 (fun l => Rabs (C i l)*(e/St))).
   { apply s5_le. intro l. rewrite Rabs_mult. apply Rmult_le_compat_l. apply Rabs_pos. left. apply K. } replace (s5 (fun l => Rabs (C i l)*(e/St))) with ((S i-1)*(e/St)) by (unfold S,s5; ring). destruct (St0 i) as [a b]. apply Rle_trans with (St*(e/St)). apply Rmult_le_compat_r; lra. apply Req_le. field. lra.
 - intros j z z' t Hj Hz Hz' Ht e He. destruct (atan_proche (E j z t) A2 (F_HX j z t A2 Hj Hz Ht) e He) as [d1 [d10 H1]]. destruct (PR j z t Hj Hz Ht d1 d10) as [d [d0 HD]]. exists d. split; auto. intros j' u u' s Hj' Hu Hu' Hs Dj Dz _ Dt. unfold ang.
   match goal with |- Rabs (?a+?c-(?b+?c))<_ => replace (a+c-(b+c)) with (a-b) by ring end. apply H1. intros p c. now apply HD.
 - intros. apply ang_b. Qed.
End V.
