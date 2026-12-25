From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Num Suite Code Etat Point Bouts Chaine DonD.
Lemma t_b4 : seg2 P_ Sc_ N_ n1_ cz_ h_4 b_4 k_4 b_5 k_5 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
