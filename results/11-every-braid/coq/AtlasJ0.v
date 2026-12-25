(* Des vols acceptes, a moment |j| <= 2^-100, aux maillons. *)
From Coq Require Import Reals ZArith Lra Lia List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Arc Bouts Sym Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Vers9 Don9 Atlas9 EtatJ CodeJ DonJ DonJC LienJ AppliJ VolJ MaillonJ LapJ LapT.
Import ListNotations. Open Scope R_scope.
Lemma jB_ok j : Rabs j<=j0_ -> inb P_ Sc_ j jB_.
Proof. intro H. unfold jB_. apply (mk_ok P_ Sc_ D1 D2). change (zz 0%bigZ) with 0%Z. rewrite Rminus_0_r. rewrite Rabs_mult,(Rabs_right (un P_)) by (apply Rle_ge,Rlt_le,(un0 P_ D2)). apply Rle_trans with (j0_*un P_). apply Rmult_le_compat_r; [apply Rlt_le,(un0 P_ D2)|exact H].
 replace (j0_*un P_) with (IZR (2^24)). apply IZR_le. vm_compute. discriminate. assert (E: un P_ = IZR (2^100)*IZR (2^24)) by (rewrite un124; exact (e2 100 24 ltac:(lia) ltac:(lia))). rewrite E. pose proof (p20 100 ltac:(lia)) as a. unfold j0_. field. lra. Qed.
Lemma jC_ok j : Rabs j<=j0_ -> inb P_ Sc_ j jC_.
Proof. intro H. unfold jC_. apply (mk_ok P_ Sc_ D1 D2). change (zz 0%bigZ) with 0%Z. rewrite Rminus_0_r. rewrite Rabs_mult,(Rabs_right (un P_)) by (apply Rle_ge,Rlt_le,(un0 P_ D2)). apply Rle_trans with (j0_*un P_). apply Rmult_le_compat_r; [apply Rlt_le,(un0 P_ D2)|exact H].
 replace (j0_*un P_) with (IZR (2^24)). apply IZR_le. vm_compute. discriminate. assert (E: un P_ = IZR (2^100)*IZR (2^24)) by (rewrite un124; exact (e2 100 24 ltac:(lia) ltac:(lia))). rewrite E. pose proof (p20 100 ltac:(lia)) as a. unfold j0_. field. lra. Qed.
Lemma jBB_ok j : Rabs j<=j0_ -> inb PB_ ScB_ j jBB_.
Proof. intro H. unfold jBB_. apply (mk_ok PB_ ScB_ D1B D2B). change (zz 0%bigZ) with 0%Z. rewrite Rminus_0_r. rewrite Rabs_mult,(Rabs_right (un PB_)) by (apply Rle_ge,Rlt_le,(un0 PB_ D2B)). apply Rle_trans with (j0_*un PB_). apply Rmult_le_compat_r; [apply Rlt_le,(un0 PB_ D2B)|exact H].
 replace (j0_*un PB_) with (IZR (2^48)). apply IZR_le. vm_compute. discriminate. assert (E: un PB_ = IZR (2^100)*IZR (2^48)) by (transitivity (IZR (2^148)); [unfold un; do 2 f_equal|]; exact (e2 100 48 ltac:(lia) ltac:(lia))). rewrite E. pose proof (p20 100 ltac:(lia)) as a. unfold j0_. field. lra. Qed.
Definition versOJ A A' V sg L H Hk Ht := vers_maillonj P_ Sc_ D1 D2 czS czS_ok iM_ iD_ N0_ n10_ m90_ d60_ EO1 EO2 EO3 N_ n1_ m9_ d6_ ES1 ES2 ES3 tm9 j0_ jB_ A A' V sg kc_ L kb_ jB_ok H Hk Ht.
Definition versCJ A A' V sg L H Hk Ht := vers_maillonj P_ Sc_ D1 D2 czS czS_ok iM_ iD_ NC_ nC10_ mC90_ dC60_ EC1 EC2 EC3 N_ n1_ m9_ d6_ ES1 ES2 ES3 tm9 j0_ jB_ A A' V sg kc_ L kb_ jB_ok H Hk Ht.
Definition versGJ A A' V sg L H Hk Ht := vers_maillonj P_ Sc_ D1 D2 czS czS_ok iM_ iD_ NC_ nC10_ mC90_ dC60_ EC1 EC2 EC3 NG_ nG1_ mG9_ dG6_ EG1 EG2 EG3 tm9 j0_ jB_ A A' V sg kc_ L kb_ jB_ok H Hk Ht.
Definition versHJ A A' V sg L H Hk Ht := vers_maillonj P_ Sc_ D1 D2 czS czS_ok iM_ iD_ NC_ nC10_ mC90_ dC60_ EC1 EC2 EC3 NG_ nG1_ mG9_ dG6_ EG1 EG2 EG3 tm9 j0_ jC_ A A' V sg kc_ L kb_ jC_ok H Hk Ht.
Definition versBJ A A' V sg L H Hk Ht := vers_maillonj PB_ ScB_ D1B D2B czS czS_ok iM_ iD_ ND_ nD10_ mD90_ dD60_ ED1 ED2 ED3 NG_ nG1_ mG9_ dG6_ EG1 EG2 EG3 tm9 j0_ jBB_ A A' V sg kc_ L kb_ jBB_ok H Hk Ht.
Record quat := Quat { q_N:R->v4->v4->R->i5->R; q_T:R->R; q_h:R->v4->v4->R->R; q_n:Z }.
Definition quat0 : quat := Quat (fun _ _ _ _ _ => 0) (fun _ => 0) (fun _ _ _ _ => 0) 0%Z.
Definition mailJ (k:nat) (A B:pos) := exists x:quat, mlJ tm9 j0_ k (carte P_ A) (carte P_ B) (q_N x) (q_T x) (q_h x) (q_n x).
Lemma mise k A B N T h : (exists n:Z, mlJ tm9 j0_ k (carte P_ A) (carte P_ B) N T h n) -> mailJ k A B.
Proof. intros [n H]. now exists (Quat N T h n). Qed.
Ltac lt3 := first [left; reflexivity|right; left; reflexivity|right; right; reflexivity].
Ltac finJ vers H V := eapply mise; refine (vers _ _ V _ _ H _ _); [lt3|exact (assez_ok 18 V ltac:(discriminate) ltac:(vm_compute; reflexivity))].
