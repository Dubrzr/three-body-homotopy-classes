From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Num Suite Code Etat Point Bouts Chaine DonS.
Lemma t_b10 : seg2 P_ Sc_ N_ n1_ cz_ h_10 b_10 k_10 b_11 k_11 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
