From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Num Suite Code Bouts Code6 Don9 CodeJ DonJ DonJC VF130.
Local Open Scope bigZ_scope.
Lemma ojF130 : lienj_ok P_ Sc_ czS iM_ iD_ NC_ nC10_ mC90_ dC60_ NG_ nG1_ mG9_ dG6_ jC_ pF130 pF131 vF130 false kc_ 49 kb_ = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
