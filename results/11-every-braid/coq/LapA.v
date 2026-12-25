From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Num Suite Code Bouts Code6 Don9 LapJ DonL.
(* les seize raccords du tour approche *)
Lemma verif_tous : forallb (fun si => verif1 (fst si) (snd si)) ordL = true. Proof. vm_cast_no_check (eq_refl true). Qed.
