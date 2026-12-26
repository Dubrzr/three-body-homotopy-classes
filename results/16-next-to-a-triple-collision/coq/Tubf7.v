(* Question 7 : du decoupage du tube a l'enonce TUBE7 : assemblage des cases, et echange des corps 1 et 2. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Loc Locok1 Pas Bloc1 Bloc7 Evt Trans Lien1 Tub Tubok Tub7 Tub7ok Pass7. Require Ham. Import ListNotations. Open Scope R_scope.
Definition Cel7 (j:nat) (sg:bool) (v0 v1 g0 g1:Z) : Prop := forall x, InN x -> yy x j = sv sg*s16 nRho -> IZR v0<=(-sv sg*yy x (match j with O => 1 | _ => 0 end)%nat)*65536<=IZR v1 -> IZR g0<=zc x 2*65536<=IZR g1 -> Ev7 x.
Lemma cel_ok j sg v0 v1 g0 g1 a : (Nat.eqb j 0 || Nat.eqb j 2) = true -> tub7 j sg v0 v1 g0 g1 a = true -> Cel7 j sg v0 v1 g0 g1.
Proof. intros Hj E x I Yj Hv Hz. apply (tub7_ok j sg v0 v1 g0 g1 a x); auto. apply orb_prop in Hj. destruct Hj as [H|H]; apply Nat.eqb_eq in H; auto. Qed.
Lemma cel_v j sg v0 w v1 g0 g1 : Cel7 j sg v0 w g0 g1 -> Cel7 j sg w v1 g0 g1 -> Cel7 j sg v0 v1 g0 g1.
Proof. intros H K x I Yj Hv Hz. destruct (Rle_lt_dec ((-sv sg*yy x (match j with O => 1 | _ => 0 end)%nat)*65536) (IZR w)); [apply H|apply K]; auto; lra. Qed.
Lemma cel_g j sg v0 v1 g0 w g1 : Cel7 j sg v0 v1 g0 w -> Cel7 j sg v0 v1 w g1 -> Cel7 j sg v0 v1 g0 g1.
Proof. intros H K x I Yj Hv Hz. destruct (Rle_lt_dec (zc x 2*65536) (IZR w)); [apply H|apply K]; auto; lra. Qed.
(* echange de 1 et 2 *)
Section W.
Variable x : vec.
Lemma Swi i : Sw x i = x (pw i). Proof. unfold Sw,ph. ring. Qed.
Lemma bbS : bb (Sw x) = bb x. Proof. unfold bb. rewrite !Swi. cbn [pw]. field. Qed.
Lemma yyS j : (j<3)%nat -> yy (Sw x) j = yy x (sw j). Proof. intro Hj. unfold yy,ob,uu. rewrite bbS,!Swi. cas j 3%nat; try lia; reflexivity. Qed.
Lemma zcS j : (j<3)%nat -> zc (Sw x) j = zc x (sw j). Proof. intro Hj. unfold zc,ob,uu. rewrite bbS,!Swi. cas j 3%nat; try lia; reflexivity. Qed.
Lemma zrdS : zrd (Sw x) = -zrd x. Proof. unfold zrd,redr,pd,cd_. rewrite !yyS,!zcS,Swi by lia. cbn [sw pw]. ring. Qed.
Lemma InN_Sw : InN x -> InN (Sw x).
Proof. intros [a b c d e f g h k]. constructor; rewrite ?Swi; cbn [pw]; auto. - lra. - intros j Hj. rewrite yyS by auto. apply d. cas j 3%nat; try lia; cbn [sw]; lia. - rewrite zcS by lia. exact e. - rewrite zrdS,Rabs_Ropp. exact f. - now rewrite bbS.
 - rewrite <- k. unfold Kx. rewrite !Swi. cbn [pw]. Ham.hd. ring. Qed.
End W.
Lemma SwSw x : eq9 (Sw (Sw x)) x. Proof. intros i Hi. rewrite !Swi. cas i 9%nat; try lia; reflexivity. Qed.
Lemma par_Sw x : InN x -> Ev7 (Sw x) -> Ev7 x.
Proof. intros I [f [A [B [T [D [HT [M [G1 G2]]]]]]]]. pose proof (N_6 x I) as X6. pose proof (N_7 x I) as X7.
 assert (Dk: depuis (ph (fun _ => 1) pw (Sw x)) (fun t => ph (fun _ => 1) pw (f (t/1))) (1*A) (1*B)).
 { apply (ph_dep (fun _ => 1) pw 1 1 1); auto. lra. intros i Hi. cas i 9%nat; try lia; cbn [pw]; lia. apply FSw. rewrite Swi. exact X6. rewrite Swi. exact X7. }
 assert (E1: forall t, t/1 = t) by (intro; field). exists (fun t => ph (fun _ => 1) pw (f (t/1))),(1*A),(1*B),T. split; [|split; [|split]].
 - destruct Dk as [D1 [D2 [D3 D4]]]. split; [auto|split; [auto|split; [auto|]]]. intros i Hi. rewrite D4 by auto. exact (SwSw x i Hi).
 - lra.
 - intros q u Hq Hu. rewrite E1. unfold ph. rewrite Rmult_1_l. cas q 3%nat; try lia; cbn [Nat.mul Nat.add pw]. apply (M 1%nat u ltac:(lia) Hu). apply (M 0%nat u ltac:(lia) Hu). apply (M 2%nat u ltac:(lia) Hu).
 - rewrite E1. unfold fin7,Ax,I3,R1,R2,R3,ph in *. cbn [pw]. split. lra. eapply Rle_trans; [|eapply Rle_trans; [exact G2|]]; right; ring. Qed.
Theorem tube7 : Cel7 2 true 0 819 (-8) 8 -> Cel7 2 false 0 819 (-8) 8 -> Cel7 0 true 0 1638 (-8) 8 -> Cel7 0 false 0 1638 (-8) 8 -> TUBE7.
Proof. intros c2p c2m c0p c0m N1 I j Hj Ej. assert (Sg: exists sg, yy N1 j = sv sg*s16 nRho). { unfold Rabs in Ej. destruct (Rcase_abs (yy N1 j)); [exists false|exists true]; unfold sv; lra. } destruct Sg as [sg Es].
 assert (G0: forall x, InN x -> yy x 0 = sv sg*s16 nRho -> Ev7 x).
 { intros x Ix Ex. pose proof (sy0 x (N_a x Ix)) as Sy. pose proof (N_y x Ix 1%nat ltac:(lia)) as Y1. pose proof (N_y x Ix 2%nat ltac:(lia)) as Y2. pose proof (N_z x Ix) as Z. apply Rabs_le_between in Y1,Y2,Z. unfold s16,nRho,nZm in *. destruct sg; [apply c0p|apply c0m]; auto; unfold sv in *; lra. }
 assert (G2: forall x, InN x -> yy x 2 = sv sg*s16 nRho -> (-sv sg*yy x 0)*65536<=819 -> Ev7 x).
 { intros x Ix Ex Hl. pose proof (sy0 x (N_a x Ix)) as Sy. pose proof (N_y x Ix 0%nat ltac:(lia)) as Y1. pose proof (N_y x Ix 1%nat ltac:(lia)) as Y2. pose proof (N_z x Ix) as Z. apply Rabs_le_between in Y1,Y2,Z. unfold s16,nRho,nZm in *. destruct sg; [apply c2p|apply c2m]; auto; unfold sv in *; lra. }
 cas j 3%nat; try lia.
 - now apply G0. - apply par_Sw; auto. apply G0. now apply InN_Sw. rewrite yyS by lia. exact Es.
 - destruct (Rle_lt_dec ((-sv sg*yy N1 0)*65536) 819) as [H|H]. now apply G2. apply par_Sw; auto. apply G2. now apply InN_Sw. rewrite yyS by lia. exact Es. rewrite yyS by lia. cbn [sw]. pose proof (sy0 N1 (N_a N1 I)) as Sy. unfold s16,nRho in *. destruct sg; unfold sv in *; lra. Qed.
