From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Num Suite Code Etat Point Bouts Chaine DonS.
Lemma t_b3 : seg2 P_ Sc_ N_ n1_ cz_ h_3 b_3 k_3 b_4 k_4 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
