(* La boucle fermee, avec en plus le sens du triangle juste avant le premier alignement compte : il est toujours le meme. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 Boucle10 Reseau10 Tour11 EtatJ VolsJ GlobJ ReseauJ AngleJ TourJ VolJ MaillonJ ChaineJ BoucleJ.
Import ListNotations. Open Scope R_scope.
(* une fonction nulle en b, de derivee negative en b, reste negative apres b jusqu'a son prochain zero *)
Lemma apres_neg (f:R->R) b c l : is_derive f b l -> l<0 -> f b = 0 -> (forall t, b<t<c -> continuous f t) -> (forall t, b<t<c -> f t<>0) -> forall t, b<t<c -> f t<0.
Proof. intros D L Z C N t Ht. apply is_derive_Reals in D. destruct (D (-l/2) ltac:(lra)) as [d Hd]. pose proof (cond_pos d) as d0. set (h := Rmin (d/2) ((c-b)/2)). assert (h0: 0<h /\ h<d /\ h<c-b). { unfold h. pose proof (Rmin_l (d/2) ((c-b)/2)). pose proof (Rmin_r (d/2) ((c-b)/2)). split. apply Rmin_glb_lt; lra. lra. }
 destruct h0 as [h0 [h1 h2]]. pose proof (Hd h ltac:(lra) ltac:(rewrite Rabs_right; lra)) as q. rewrite Z,Rminus_0_r in q. apply Rabs_def2 in q. assert (F: f (b+h)<0). { assert (E: f (b+h) = f (b+h)/h*h) by (field; lra). rewrite E. assert (f (b+h)/h<0) by lra. nra. }
 pose proof (meme_signe f b c C N t (b+h) Ht ltac:(lra)) as P. nra. Qed.
Section S.
Variables (tm j0:R)(t0m:0<tm)(L:list lienj)(c:v4->v4)(HL:chemj tm j0 c L c)(L0:L<>[])(j:R)(Hj:Rabs j<=j0)(z:Z->v4)(s:Z->R)(HS:solch Z nx (fun l => jN (at_ L c l) j) z s).
Notation n := (length L). Notation Kz := (BoucleJ.Kz L c). Notation Wz := (BoucleJ.Wz L c z). Notation Tz := (BoucleJ.Tz L c s). Notation Q := (Qj j Wz Tz). Notation tzz := (tz Tz). Notation v := (lets (1,2,3)%nat (map jk L)). Notation Sgp := (BoucleJ.Sg L).
Theorem fini_sens : exists (q:mouvement) (P:R) (tau:Z->R) (e:Z->nat), mouvj j q /\ 0<P /\ releve q P (Theta L c j z s) (sg3 Sgp) /\ is_RInt (vang q) 0 P (3*Theta L c j z s+IZR (Demis L c)*PI) /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat n)%Z = tau l+P) /\ (forall l, type (e l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ e l = k) /\ (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\
 (forall t, tau (-1)%Z<t<tau 0%Z -> sens q t<0) /\ (forall l, e (l+Z.of_nat n)%Z = sg3 Sgp (e l)) /\ (forall i, (i<n)%nat -> e (Z.of_nat i) = nth i v 0%nat).
Proof. pose proof (BoucleJ.HV tm j0 L c HL L0 j Hj z s HS) as HV. pose proof (n0 tm j0 L c HL L0) as n0'. pose proof (tous_k tm j0 L c HL L0 j Hj z s HS) as TK. set (P := Per Tz n) in *. pose proof (Qj_ok tm j Kz Wz Tz t0m HV) as OK. assert (BQ: forall t, bon (Q t)) by (intro t; exact (bonQj tm j Kz Wz Tz t0m HV t)).
 exists (mv 1 Q),P,(fun l => tzz (l+1)%Z),(ee L c). split. exact (Q_globj tm j Kz Wz Tz t0m HV). split. exact (Per0j tm j Kz Wz Tz t0m HV n n0').
 split. { intros t i Hi. assert (E: sg3 Sgp i = im (map jk L) i). { unfold BoucleJ.Sg. rewrite <- im3_fs by exact TK. destruct Hi as [->|[->| ->]]; reflexivity. } rewrite E.
   destruct (act_pos (map jk L) (Q t) i TK (BQ t) Hi) as [p1 p2]. rewrite !(px_mv _ _ (t+P)),!(px_mv _ _ t),!(py_mv _ _ (t+P)),!(py_mv _ _ t). pose proof (Q_tourj tm j0 t0m L c HL L0 j Hj z s HS t) as QT. change (Per Tz (BoucleJ.n L)) with P in QT. rewrite QT. rewrite <- p1,<- p2. split; [apply px_rot|apply py_rot]. }
 split. { apply (is_RInt_ext (fun t => Wt (Q t))). intros t _. symmetry. apply vang_Wt,BQ. exact (proj2 (suivi tm j0 t0m L c HL L0 j Hj z s HS n)). }
 split. intro l. pose proof (tzij tm j Kz Wz Tz HV (l+1)%Z). lra. split. intro l. replace (l+Z.of_nat n+1)%Z with (l+1+Z.of_nat n)%Z by lia. exact (tz_perj Tz n n0' (Tp tm j0 L c HL L0 j Hj z s HS) (l+1)%Z).
 split. intro l. exact (Q_typej tm j Kz Wz Tz t0m HV (l+1)%Z).
 split. intros t k Hk. destruct (Q_tousj tm j Kz Wz Tz t0m HV t k Hk) as [l [E1 E2]]. exists (l-1)%Z. unfold ee. replace (l-1+1)%Z with l by lia. split; auto.
 split. intros l t t' h h'. apply (Q_sensj tm j Kz Wz Tz t0m HV (l+1)%Z). replace (l+1-1)%Z with (l-1+1)%Z by lia. exact h. exact h'.
 split. { intros t Ht. change (-1+1)%Z with 0%Z in Ht. rewrite tz0 in Ht. rewrite sens_aire. destruct (HV 0%Z) as [_ [S0' _]]. apply (apres_neg (fun t => aire (Q t)) 0 (tzz (0+1)%Z) (daire (Q 0))).
   - apply (d_aire_t Q (-1) 1). apply (proj1 OK). lra. - rewrite (proj1 (proj2 OK)). now apply daire_SJ. - rewrite (proj1 (proj2 OK)). unfold aire,SJ. ring.
   - intros u _. apply (ex_derive_continuous (fun t => aire (Q t))). eexists. apply (d_aire_t Q (u-1) (u+1)). apply (proj1 OK). lra.
   - intros u Hu. apply (proj1 (proj2 (proj2 OK)) 0%Z). rewrite tz0. exact Hu. - exact Ht. }
 split. exact (ee_tour tm j0 L c HL L0 j Hj z s HS). exact (ee_v tm j0 L c HL L0 j Hj z s HS). Qed.
End S.
