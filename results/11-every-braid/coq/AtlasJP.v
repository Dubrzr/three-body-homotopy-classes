(* Atlas a moment j, vols P et FB. Fichier ecrit par mkAtlasJ.py. *)
From Coq Require Import Reals ZArith Lra Lia List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Arc Bouts Sym Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9 Vers9 Don9 Atlas9 EtatJ CodeJ DonJ DonJC LienJ AppliJ VolJ MaillonJ LapJ LapT AtlasJ0.
Require Import VP0 WP0 VP1 WP1 VP2 WP2 VP3 WP3 VP4 WP4 VP5 WP5 VP6 WP6 VP7 WP7 VFB WFB.
Import ListNotations. Open Scope R_scope.
Lemma jP0 : exists n:Z, mlJ tm9 j0_ (v_k vP0) (carte P_ pP0) (carte P_ pP1) (NPJ 0) (TPJ 0) (hPJ 0) n. Proof. refine (versOJ _ _ vP0 _ _ ojP0 _ _); [lt3|exact (assez_ok 18 vP0 ltac:(discriminate) ltac:(vm_compute; reflexivity))]. Qed.
Lemma jP1 : exists n:Z, mlJ tm9 j0_ (v_k vP1) (carte P_ pP1) (carte P_ pP2) (NPJ 1) (TPJ 1) (hPJ 1) n. Proof. refine (versOJ _ _ vP1 _ _ ojP1 _ _); [lt3|exact (assez_ok 18 vP1 ltac:(discriminate) ltac:(vm_compute; reflexivity))]. Qed.
Lemma jP2 : exists n:Z, mlJ tm9 j0_ (v_k vP2) (carte P_ pP2) (carte P_ pP3) (NPJ 2) (TPJ 2) (hPJ 2) n. Proof. refine (versOJ _ _ vP2 _ _ ojP2 _ _); [lt3|exact (assez_ok 18 vP2 ltac:(discriminate) ltac:(vm_compute; reflexivity))]. Qed.
Lemma jP3 : exists n:Z, mlJ tm9 j0_ (v_k vP3) (carte P_ pP3) (carte P_ pP4) (NPJ 3) (TPJ 3) (hPJ 3) n. Proof. refine (versOJ _ _ vP3 _ _ ojP3 _ _); [lt3|exact (assez_ok 18 vP3 ltac:(discriminate) ltac:(vm_compute; reflexivity))]. Qed.
Lemma jP4 : exists n:Z, mlJ tm9 j0_ (v_k vP4) (carte P_ pP4) (carte P_ pP5) (NPJ 4) (TPJ 4) (hPJ 4) n. Proof. refine (versOJ _ _ vP4 _ _ ojP4 _ _); [lt3|exact (assez_ok 18 vP4 ltac:(discriminate) ltac:(vm_compute; reflexivity))]. Qed.
Lemma jP5 : exists n:Z, mlJ tm9 j0_ (v_k vP5) (carte P_ pP5) (carte P_ pP6) (NPJ 5) (TPJ 5) (hPJ 5) n. Proof. refine (versOJ _ _ vP5 _ _ ojP5 _ _); [lt3|exact (assez_ok 18 vP5 ltac:(discriminate) ltac:(vm_compute; reflexivity))]. Qed.
Lemma jP6 : exists n:Z, mlJ tm9 j0_ (v_k vP6) (carte P_ pP6) (carte P_ pP7) (NPJ 6) (TPJ 6) (hPJ 6) n. Proof. refine (versOJ _ _ vP6 _ _ ojP6 _ _); [lt3|exact (assez_ok 18 vP6 ltac:(discriminate) ltac:(vm_compute; reflexivity))]. Qed.
Lemma jP7 : exists n:Z, mlJ tm9 j0_ (v_k vP7) (carte P_ pP7) (carte P_ pP8) (NPJ 7) (TPJ 7) (hPJ 7) n. Proof. refine (versOJ _ _ vP7 _ _ ojP7 _ _); [lt3|exact (assez_ok 18 vP7 ltac:(discriminate) ltac:(vm_compute; reflexivity))]. Qed.
Lemma jP i : (i<nP)%nat -> exists n:Z, mlJ tm9 j0_ (kP9 i) (cP9 i) (cP9 (S i)) (NPJ i) (TPJ i) (hPJ i) n.
Proof. intro H. unfold nP in H. destruct i as [|i]; [exact jP0|]. destruct i as [|i]; [exact jP1|]. destruct i as [|i]; [exact jP2|]. destruct i as [|i]; [exact jP3|]. destruct i as [|i]; [exact jP4|]. destruct i as [|i]; [exact jP5|]. destruct i as [|i]; [exact jP6|]. destruct i as [|i]; [exact jP7|]. exfalso; lia. Qed.
Theorem atlasPJ : exists m:nat->Z, forall i, (i<nP)%nat -> mlJ tm9 j0_ (kP9 i) (cP9 i) (cP9 (S i)) (NPJ i) (TPJ i) (hPJ i) (m i).
Proof. exact (choix_fini _ 0%Z (fun i n => mlJ tm9 j0_ (kP9 i) (cP9 i) (cP9 (S i)) (NPJ i) (TPJ i) (hPJ i) n) nP jP). Qed.
Theorem atlasBJ : exists N T h n, mlJ tm9 j0_ 3 (cF9 nF) (rC (cF9 nF)) N T h n.
Proof. assert (Q: mailJ (v_k vFB) pF132 pFb). { unfold mailJ. rewrite <- (Atlas9.monte_ok pF132),<- (Atlas9.monte_ok pFb). assert (M: exists n:Z, mlJ tm9 j0_ (v_k vFB) (carte PB_ (monte dB_ pF132)) (carte PB_ (monte dB_ pFb)) _ _ _ n) by (refine (versBJ _ _ vFB _ _ ojFB _ _); [lt3|exact (assez_ok 18 vFB ltac:(discriminate) ltac:(vm_compute; reflexivity))]).
  destruct M as [n M]. eexists (Quat _ _ _ n). exact M. } destruct Q as [x Hx]. rewrite SF in Hx. exists (q_N x),(q_T x),(q_h x),(q_n x). exact Hx. Qed.
