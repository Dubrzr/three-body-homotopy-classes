(* Les quatre calculs *)
From Coq Require Import Reals ZArith Lra Lia Psatz Bool List. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot. Require Import Aff Form Reel Crit Sound Sg Sl Sd.
Definition I1 : box := (0%bigZ,4194304%bigZ). Definition IA : box := ((-5138023)%bigZ,5138023%bigZ). Definition IZ : box := (0%bigZ,67108864%bigZ). Definition IW : box := (0%bigZ,262144%bigZ).
Lemma calc_gl : go 60 tgl I1 IA IW = true. Proof. Time vm_cast_no_check (eq_refl true). Time Qed.
Lemma calc_dl : go 60 tdl I1 IA IW = true. Proof. Time vm_cast_no_check (eq_refl true). Time Qed.
Lemma calc_g : go 60 tg I1 IA IZ = true. Proof. Time vm_cast_no_check (eq_refl true). Time Qed.
Lemma calc_d : go 60 td I1 IA IZ = true. Proof. Time vm_cast_no_check (eq_refl true). Time Qed.
