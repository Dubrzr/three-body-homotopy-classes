(* Calcul de Coq : pas 187 a 248. *)
From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Pas2 Dep2 Etats2. Import ListNotations.
Definition seg_4 := firstn 62 (skipn 186 lpas).
Lemma ver_4 : verif 8 seg_4 etat_3 etat_4 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
