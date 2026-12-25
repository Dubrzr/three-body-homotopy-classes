From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Num Suite Code Etat Point Bouts Chaine DonD.
Lemma t_b1 : seg2 P_ Sc_ N_ n1_ cz_ h_1 b_1 k_1 b_2 k_2 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
