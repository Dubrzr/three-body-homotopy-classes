From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Num Suite Code Etat Point Bouts Chaine DonS.
Lemma t_b5 : seg2 P_ Sc_ N_ n1_ cz_ h_5 b_5 k_5 b_6 k_6 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
