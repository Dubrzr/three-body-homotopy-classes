(* Assemblage des huit calculs, orbite et matrice. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Chaine2 Pasok2 Long2 Geo2 Dep2 Etats2 Inv2 Nomb2 Orb2 Red2 Stab2 Exist2.
Require Import V2_1 V2_2 V2_3 V2_4 V2_5 V2_6 V2_7 V2_8. Import ListNotations. Open Scope R_scope.
Lemma bonne_d K l s t : verif K l s t = true -> bonne s = true /\ bonne t = true. Proof. unfold verif. rewrite !andb_true_iff. tauto. Qed.
Lemma verif_ok' K l s t : l <> [] -> wf s -> verif K l s t = true -> mene s t l. Proof. intros N W H. destruct l as [|a l]; [congruence|]. now apply (verif_ok K). Qed.
Lemma w_0 : wf etat_0. Proof. apply wf_prep. apply (bonne_d _ _ _ _ ver_1). Qed. Lemma w_1 : wf etat_1. Proof. apply wf_prep. apply (bonne_d _ _ _ _ ver_1). Qed. Lemma w_2 : wf etat_2. Proof. apply wf_prep. apply (bonne_d _ _ _ _ ver_2). Qed.
Lemma w_3 : wf etat_3. Proof. apply wf_prep. apply (bonne_d _ _ _ _ ver_3). Qed. Lemma w_4 : wf etat_4. Proof. apply wf_prep. apply (bonne_d _ _ _ _ ver_4). Qed. Lemma w_5 : wf etat_5. Proof. apply wf_prep. apply (bonne_d _ _ _ _ ver_5). Qed.
Lemma w_6 : wf etat_6. Proof. apply wf_prep. apply (bonne_d _ _ _ _ ver_6). Qed. Lemma w_7 : wf etat_7. Proof. apply wf_prep. apply (bonne_d _ _ _ _ ver_7). Qed. Lemma w_8 : wf etat_8. Proof. apply wf_prep. apply (bonne_d _ _ _ _ ver_8). Qed.
Lemma dec : lpas = seg_1++seg_2++seg_3++seg_4++seg_5++seg_6++seg_7++seg_8. Proof. vm_compute. reflexivity. Qed.
Ltac nv := let H := fresh in intro H; apply (f_equal (@length BigZ.t)) in H; vm_compute in H; discriminate.
Theorem tout_ : mene etat_0 etat_8 lpas.
Proof. rewrite dec.
 apply (mene_app etat_0 etat_1); [apply (verif_ok' 8); [nv|exact w_0|exact ver_1]|]. apply (mene_app etat_1 etat_2); [apply (verif_ok' 8); [nv|exact w_1|exact ver_2]|]. apply (mene_app etat_2 etat_3); [apply (verif_ok' 8); [nv|exact w_2|exact ver_3]|]. apply (mene_app etat_3 etat_4); [apply (verif_ok' 8); [nv|exact w_3|exact ver_4]|].
 apply (mene_app etat_4 etat_5); [apply (verif_ok' 8); [nv|exact w_4|exact ver_5]|]. apply (mene_app etat_5 etat_6); [apply (verif_ok' 8); [nv|exact w_5|exact ver_6]|]. apply (mene_app etat_6 etat_7); [apply (verif_ok' 8); [nv|exact w_6|exact ver_7]|]. apply (verif_ok' 8); [nv|exact w_7|exact ver_8]. Qed.
Lemma ex_ok_ : existe_ etat_0 etat_8 J8 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma st_ok_ : stable etat_0 etat_8 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma dep0 : forall k, (3<=k<8)%nat -> vc etat_0 k = 0.
Proof. intros k Hk. unfold vc. replace (cc etat_0) with dep by reflexivity. cas k 8%nat; try lia; unfold q; replace (zz _) with 0%Z by (vm_compute; reflexivity); unfold Rdiv; ring. Qed.
