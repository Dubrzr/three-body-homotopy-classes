From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Num Suite Code Etat Point Bouts Chaine DonS.
Lemma t_b16 : seg2 P_ Sc_ N_ n1_ cz_ h_16 b_16 k_16 b_17 k_17 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
