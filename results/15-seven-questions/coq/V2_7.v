(* Calcul de Coq : pas 373 a 434. *)
From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Pas2 Dep2 Etats2. Import ListNotations.
Definition seg_7 := firstn 62 (skipn 372 lpas).
Lemma ver_7 : verif 8 seg_7 etat_6 etat_7 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
