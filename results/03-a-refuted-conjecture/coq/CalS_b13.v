From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Num Suite Code Etat Point Bouts Chaine DonS.
Lemma t_b13 : seg2 P_ Sc_ N_ n1_ cz_ h_13 b_13 k_13 b_14 k_14 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
