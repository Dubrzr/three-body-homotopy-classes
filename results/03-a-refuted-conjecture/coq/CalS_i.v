From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Num Suite Code Etat Point Bouts Chaine DonS.
Lemma t_i : andb (andb (ini1 P0_ Sc0_ X0_ V0_ lx_ m3b_ a_0) (ini2 P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ m3b_ rn_ rb_ la_ cz_ hd_ b_1)) (neg_ok P_ Sc_ P0_ X0_ V0_ lx_ m3b_ rn_ rb_ la_) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
