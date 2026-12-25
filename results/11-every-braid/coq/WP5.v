From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Num Suite Code Bouts Code6 Don9 CodeJ DonJ VP5.
Local Open Scope bigZ_scope.
Lemma ojP5 : lienj_ok P_ Sc_ czS iM_ iD_ N0_ n10_ m90_ d60_ N_ n1_ m9_ d6_ jB_ pP5 pP6 vP5 true kc_ 33 kb_ = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
