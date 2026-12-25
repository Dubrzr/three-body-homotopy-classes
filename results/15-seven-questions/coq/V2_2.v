(* Calcul de Coq : pas 63 a 124. *)
From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Pas2 Dep2 Etats2. Import ListNotations.
Definition seg_2 := firstn 62 (skipn 62 lpas).
Lemma ver_2 : verif 8 seg_2 etat_1 etat_2 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
