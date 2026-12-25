(* Calcul de Coq : pas 125 a 186. *)
From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Pas2 Dep2 Etats2. Import ListNotations.
Definition seg_3 := firstn 62 (skipn 124 lpas).
Lemma ver_3 : verif 8 seg_3 etat_2 etat_3 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
