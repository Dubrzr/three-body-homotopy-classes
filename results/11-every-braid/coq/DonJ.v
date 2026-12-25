From Coq Require Import ZArith. From Bignums Require Import BigZ. Require Import Num Suite Code Bouts Code6 Don9 CodeJ.
Local Open Scope bigZ_scope.
(* moments |j| <= 2^-90, dans les deux precisions utilisees *)
Definition jB_ : bo := mk Sc_ 0 (BigZ.shiftl 1 (P_-90)).
Definition jBB_ : bo := mk ScB_ 0 (BigZ.shiftl 1 (PB_-90)).
