From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Num Suite Code Bouts Code6 Don9 LapJ DonL.
(* le produit des seize directions n'est pas reel *)
Lemma tourne_vrai : tourne_ok = true. Proof. vm_cast_no_check (eq_refl true). Qed.
