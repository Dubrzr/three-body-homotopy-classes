(* Calcul de Coq : pas 1 a 62. *)
From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Pas2 Dep2 Etats2. Import ListNotations.
Definition seg_1 := firstn 62 (skipn 0 lpas).
Lemma ver_1 : verif 8 seg_1 etat_0 etat_1 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
