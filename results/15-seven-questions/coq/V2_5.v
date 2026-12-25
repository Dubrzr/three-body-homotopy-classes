(* Calcul de Coq : pas 249 a 310. *)
From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Pas2 Dep2 Etats2. Import ListNotations.
Definition seg_5 := firstn 62 (skipn 248 lpas).
Lemma ver_5 : verif 8 seg_5 etat_4 etat_5 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
