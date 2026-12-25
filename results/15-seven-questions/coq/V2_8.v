(* Calcul de Coq : pas 435 a 496. *)
From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Pas2 Dep2 Etats2. Import ListNotations.
Definition seg_8 := firstn 62 (skipn 434 lpas).
Lemma ver_8 : verif 8 seg_8 etat_7 etat_8 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
