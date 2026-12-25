From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Num Suite Code Etat Point Bouts Chaine DonS.
Lemma t_b17 : seg2 P_ Sc_ N_ n1_ cz_ h_17 b_17 k_17 b_18 k_18 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
