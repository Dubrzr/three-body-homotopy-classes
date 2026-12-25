From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Num Suite Code Etat Point Bouts Chaine DonS.
Lemma t_b12 : seg2 P_ Sc_ N_ n1_ cz_ h_12 b_12 k_12 b_13 k_13 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
