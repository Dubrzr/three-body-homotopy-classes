(* TOUTES LES TRESSES, CENTRE COMPRIS. Assemblage : les cinq blocs a petit moment, le tour de manege qui tourne vraiment, l'angle total au choix. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Arith FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Arc Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Vols6 Point6 Real9 Chemin9 Atlas9 Miroir10 Boucle10 Reseau10 Tour10 Reduit10 Infini10 Atlas10 Reduit11 Tour11 Figures11 Mots11 Atlas11 EtatJ ReseauJ MaillonJ ChaineJ BoucleJ LapT LapV FiguresJ MotsJ. Require Import Reduit10 Reduit11.
Import ListNotations. Open Scope R_scope.
Lemma tour_entier k : cos (2*IZR k*PI) = 1 /\ sin (2*IZR k*PI) = 0.
Proof. assert (s0: sin (IZR k*PI) = 0) by (apply sin_eq_0_1; now exists k). replace (2*IZR k*PI) with (2*(IZR k*PI)) by ring. rewrite cos_2a_sin,sin_2a,s0. split; ring. Qed.
Section A.
Variables (NF NY NZ NK:nat->R->v4->v4->R->i5->R) (NB:R->v4->v4->R->i5->R) (TF TY TZ TK:nat->R->R) (TB:R->R) (hF hY hZ hK:nat->R->v4->v4->R->R) (hB:R->v4->v4->R->R) (mP mF mY mZ mK:nat->Z) (mB:Z).
Hypothesis HP : forall i, (i<nP)%nat -> mlJ tm9 j0_ (kP9 i) (cP9 i) (cP9 (S i)) (NPJ i) (TPJ i) (hPJ i) (mP i).
Hypothesis HF : forall i, (i<nF)%nat -> mlJ tm9 j0_ (kF9 i) (cF9 i) (cF9 (S i)) (NF i) (TF i) (hF i) (mF i).
Hypothesis HB : mlJ tm9 j0_ 3 (cF9 nF) (rC (cF9 nF)) NB TB hB mB.
Hypothesis HY : forall i, (i<nY)%nat -> mlJ tm9 j0_ (kY i) (cY i) (cY (S i)) (NY i) (TY i) (hY i) (mY i).
Hypothesis HZ : forall i, (i<nZ)%nat -> mlJ tm9 j0_ (kZ i) (cZ i) (cZ (S i)) (NZ i) (TZ i) (hZ i) (mZ i).
Hypothesis HK : forall i, (i<nK)%nat -> mlJ tm9 j0_ (kK i) (cK i) (cK (S i)) (NK i) (TK i) (hK i) (mK i).
Lemma tour_ferme : chemj tm9 j0_ (cP9 0) (LT mP) (cP9 0).
Proof. exact (lb_ok kP9 kF9 kY kZ kK nP nF nY nZ nK cP9 cF9 cY cZ cK NPJ NF NY NZ NK NB TPJ TF TY TZ TK TB hPJ hF hY hZ hK hB mP mF mY mZ mK mB tm9 j0_ HP HF HB HY HZ HK eq_refl eq_refl eq_refl S0 S1 SY SZ eq_refl SK Tm). Qed.
Theorem tresses_angle : forall (u:list nat) (p:et3), six p -> Nat.even (length u) = paire p -> (forall a, In a u -> a = 1%nat \/ a = 2%nat \/ a = 3%nat) ->
 exists D:Z, forall k:Z, exists (j:R) (q:mouvement) (P:R) (v:list nat) (tau:Z->R) (e:Z->nat), Rabs j<=j0_ /\ mouvj j q /\ 0<P /\ (forall t i, lt2 i -> px q (sg3 p i) (t+P) = px q i t /\ py q (sg3 p i) (t+P) = py q i t) /\ is_RInt (vang q) 0 P (IZR (D+6*k)*PI) /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (length v))%Z = tau l+P) /\ (forall l, type (e l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ e l = k) /\ (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\ (forall t, tau (-1)%Z<t<tau 0%Z -> sens q t<0) /\
 (forall l, e (l+Z.of_nat (length v))%Z = sg3 p (e l)) /\ (forall i, (i<length v)%nat -> e (Z.of_nat i) = nth i v 0%nat) /\ rl v (f_++u++map (sg3 p) (List.rev f_)).
Proof. intros u p Sp E H. pose proof (lap_tourne mP tour_ferme) as [z1 [s1 [LS LN]]].
 destruct (reseau_angle kP9 kF9 kY kZ kK nP nF nY nZ nK cP9 cF9 cY cZ cK NPJ NF NY NZ NK NB TPJ TF TY TZ TK TB hPJ hF hY hZ hK hB mP mF mY mZ mK mB tm9 j0_ tm9_0 HP HF HB HY HZ HK eq_refl eq_refl eq_refl S0 S1 SY SZ eq_refl SK
   bl f_ ex mots_ok (fun a Ha => proj1 (fin_ok a Ha)) (fun a Ha => proj2 (fin_ok a Ha)) ex_ok (fun p Hp => proj1 (ex_noms p Hp)) (fun p Hp => proj2 (ex_noms p Hp)) liaison ltac:(unfold nP; lia)
   (ex_intro _ j0_ (ex_intro _ z1 (ex_intro _ s1 (conj (conj j0p (Rle_refl j0_)) (conj LS LN))))) u p Sp E H) as [D HD].
 exists D. intro k. destruct (HD (2*IZR k*PI)) as [j [q [P [v [tau [e [a1 [a2 [a3 [a4 [a5 a6]]]]]]]]]]]. exists j,q,P,v,tau,e. split; [exact a1|]. split; [exact a2|]. split; [exact a3|]. split; [|split; [|exact a6]].
 - intros t i Hi. destruct (a4 t i Hi) as [b1 b2]. destruct (tour_entier k) as [c1 c2]. rewrite c1,c2 in b1,b2. split; [rewrite b1|rewrite b2]; ring.
 - replace (IZR (D+6*k)*PI) with (3*(2*IZR k*PI)+IZR D*PI) by (rewrite plus_IZR,mult_IZR; ring). exact a5. Qed.
End A.
