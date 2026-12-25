From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Num Suite Code Bouts Code6 Don9 CodeJ DonJ VP1.
Local Open Scope bigZ_scope.
Lemma ojP1 : lienj_ok P_ Sc_ czS iM_ iD_ N0_ n10_ m90_ d60_ N_ n1_ m9_ d6_ jB_ pP1 pP2 vP1 false kc_ 34 kb_ = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
