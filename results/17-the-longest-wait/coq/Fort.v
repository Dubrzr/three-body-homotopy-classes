(* L'horloge est toujours entre 0 et 3 pi/4 : aucun intervalle sans alignement ne dure 3 pi/(4 om^3). Depuis l'arret, moitie moins. *)
From Coq Require Import Reals ZArith Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Champ Flot Bloc4 Gen5 Lien2 Aire Mono Ricc Croit Nouv Dyn1 Dyn2 Dyn3 Dyn4 Dyn6 Colle Bouts Borne Borne2 Attente. Open Scope R_scope.
Lemma gamL_op B r b z : gamL B r (-b) (-z) = -gamL B r b z. Proof. unfold gamL. rewrite xq_op. ring. Qed.
Lemma gamM_op m r b z : gamM m r (-b) (-z) = -gamM m r b z. Proof. unfold gamM. rewrite xq_op. ring. Qed.
Section F.
Variables (y:R->nat->R)(h t0 t1 om:R). Hypotheses (h0:0<h)(o0:0<om)(o2:om*om = h/2)(M:Mv7 y h t0 t1).
Notation r := (rT y). Notation b := (bT y). Notation z := (zT y). Notation B := (BT y h).
Lemma EB8 t : B t = r t*(b t*b t)+r t*(om*om). Proof. unfold BT. rewrite o2. ring. Qed.
Lemma Ps_b t : t0<=t<=t1 -> 0<Ps y h om t<3/4*PI.
Proof. intro Ht. pose proof (rT0 y h t0 t1 M t Ht) as r0. pose proof (EB8 t) as E. unfold Ps,Rec. destruct (Rle_dec (B t-3/2) 0) as [L|L].
 - unfold PL. split. exact (pos_g (r t) om (b t) (B t) r0 o0 E (z t) ltac:(lra)). pose proof (pos_g (r t) om (-b t) (B t) r0 o0 ltac:(rewrite E; ring) (-z t) ltac:(lra)) as Q. rewrite gamL_op in Q. replace ((-z t+-b t)/(1*om)) with (-((z t+b t)/(1*om))) in Q by (field; lra). rewrite Hor_op in Q. replace (--gamL (B t) (r t) (b t) (z t)) with (gamL (B t) (r t) (b t) (z t)) in Q by ring. lra.
 - unfold PD. split. exact (pos_d (r t) om (b t) (B t) r0 o0 E (z t) ltac:(lra)). pose proof (pos_d (r t) om (-b t) (B t) r0 o0 ltac:(rewrite E; ring) (-z t) ltac:(lra)) as Q. rewrite gamM_op in Q. replace ((-z t+-b t)/((2*B t-2)*om)) with (-((z t+b t)/((2*B t-2)*om))) in Q by (field; split; lra). rewrite Hor_op in Q. replace (--gamM (/(2*B t-2)) (r t) (b t) (z t)) with (gamM (/(2*B t-2)) (r t) (b t) (z t)) in Q by ring. lra. Qed.
Theorem avance8 a c : t0<=a -> a<=c -> c<=t1 -> (forall t, a<=t<=c -> Dy (y t)<>0) -> c3 om*(c-a)<=Ps y h om c-Ps y h om a.
Proof. intros A1 A2 A3 Z. pose proof (c3p om o0) as cp. apply (recolle (PL y h om) (PD y h om) (fun t => B t-3/2) a c (c3 om) A2).
 - intros t Ht. eapply cont_der. apply (dsub B (fun _ => 3/2)). exact (DB y h t0 t1 M t ltac:(lra)). apply dcst.
 - intros t Ht N. destruct (dPL y h t0 t1 om o0 o2 M t ltac:(lra) (Z t Ht) ltac:(lra)) as [e [D [E _]]]. exists (om*om*om*(1+e)). split; auto. fold (c3 om). assert (0<=c3 om*e) by (apply Rmult_le_pos; lra). lra.
 - intros t Ht N. destruct (dPD y h t0 t1 om o0 o2 M t ltac:(lra) (Z t Ht) ltac:(lra)) as [e [D [E _]]]. exists (om*om*om*(1+e)). split; auto. fold (c3 om). assert (0<=c3 om*e) by (apply Rmult_le_pos; lra). lra.
 - intros t Ht E. apply egaux. lra. Qed.
Theorem fort a c : t0<=a -> a<=c -> c<=t1 -> (forall t, a<=t<=c -> Dy (y t)<>0) -> c3 om*(c-a)<3/4*PI.
Proof. intros A1 A2 A3 Z. pose proof (avance8 a c A1 A2 A3 Z). pose proof (Ps_b a ltac:(lra)). pose proof (Ps_b c ltac:(lra)). lra. Qed.
(* a l'arret, z = b = 0 et l'horloge marque 3 pi/8 *)
Lemma arret8 t : z t = 0 -> b t = 0 -> Ps y h om t = 3/8*PI.
Proof. intros Z0 B0. unfold Ps,Rec. assert (H: forall g, g = 0 -> forall l, Hor ((z t+b t)/l) g om (r t) = 3/8*PI). { intros g -> l. rewrite Z0,B0. unfold Hor. replace ((0+0)/l) with 0 by (unfold Rdiv; ring). rewrite atan_0. field. }
 destruct (Rle_dec (B t-3/2) 0); [unfold PL|unfold PD]; apply H; rewrite Z0,B0; [unfold gamL|unfold gamM]; ring. Qed.
Theorem fort_arret a c : t0<=a -> a<=c -> c<=t1 -> z a = 0 -> b a = 0 -> (forall t, a<=t<=c -> Dy (y t)<>0) -> c3 om*(c-a)<3/8*PI.
Proof. intros A1 A2 A3 Z0 B0 Z. pose proof (avance8 a c A1 A2 A3 Z) as Q. rewrite (arret8 a Z0 B0) in Q. pose proof (Ps_b c ltac:(lra)). lra. Qed.
Theorem fort_arret' a c : t0<=a -> a<=c -> c<=t1 -> z c = 0 -> b c = 0 -> (forall t, a<=t<=c -> Dy (y t)<>0) -> c3 om*(c-a)<3/8*PI.
Proof. intros A1 A2 A3 Z0 B0 Z. pose proof (avance8 a c A1 A2 A3 Z) as Q. rewrite (arret8 c Z0 B0) in Q. pose proof (Ps_b a ltac:(lra)). lra. Qed.
End F.
