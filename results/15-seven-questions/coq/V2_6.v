(* Calcul de Coq : pas 311 a 372. *)
From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Pas2 Dep2 Etats2. Import ListNotations.
Definition seg_6 := firstn 62 (skipn 310 lpas).
Lemma ver_6 : verif 8 seg_6 etat_5 etat_6 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
