From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Num Suite Code Etat Point Bouts Chaine DonS.
Lemma t_c18 : seg1 P0_ Sc0_ N0_ n10_ cz_ h_18 a_18 a_19 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
