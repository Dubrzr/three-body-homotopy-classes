From Coq Require Import ZArith. From Bignums Require Import BigZ. Require Import Num Suite Code Bouts Code6 Don9 CodeJ.
Local Open Scope bigZ_scope.
(* moments |j| <= 2^-100, pour les vols les plus sensibles *)
Definition jC_ : bo := mk Sc_ 0 (BigZ.shiftl 1 (P_-100)).
