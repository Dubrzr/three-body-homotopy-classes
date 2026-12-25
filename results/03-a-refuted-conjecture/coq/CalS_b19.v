From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Num Suite Code Etat Point Bouts Chaine DonS.
Lemma t_b19 : seg2 P_ Sc_ N_ n1_ cz_ h_19 b_19 k_19 b_20 k_20 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
