From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Num Suite Code Etat Point Bouts Chaine DonS.
Lemma t_c4 : seg1 P0_ Sc0_ N0_ n10_ cz_ h_4 a_4 a_5 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
