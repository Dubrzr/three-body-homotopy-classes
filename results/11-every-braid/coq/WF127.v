From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Num Suite Code Bouts Code6 Don9 CodeJ DonJ VF127.
Local Open Scope bigZ_scope.
Lemma ojF127 : lienj_ok P_ Sc_ czS iM_ iD_ NC_ nC10_ mC90_ dC60_ N_ n1_ m9_ d6_ jB_ pF127 pF128 vF127 false kc_ 52 kb_ = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
