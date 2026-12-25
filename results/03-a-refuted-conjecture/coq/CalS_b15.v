From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Num Suite Code Etat Point Bouts Chaine DonS.
Lemma t_b15 : seg2 P_ Sc_ N_ n1_ cz_ h_15 b_15 k_15 b_16 k_16 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
