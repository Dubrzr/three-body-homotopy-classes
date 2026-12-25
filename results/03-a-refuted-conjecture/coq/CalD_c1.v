From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Num Suite Code Etat Point Bouts Chaine DonD.
Lemma t_c1 : seg1 P0_ Sc0_ N0_ n10_ cz_ h_1 a_1 a_2 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
