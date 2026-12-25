(* Pieges : un certificat truque d'une seule unite doit etre refuse. *)
From Coq Require Import ZArith List Bool Ring_polynom. Require Import Moteur Psi Donnees Grand. Import ListNotations.
Definition un := Pc 1%Z.
(* un coefficient de l'elimination augmente de 1 *)
Goal st u1 b0_00 b0_11 b0_01 b0_01 (padd b1_11 un) = false. Proof. vm_cast_no_check (eq_refl false). Qed.
Goal st b0_00 b1_11 b1_22 b1_12 b1_12 (padd b2_22 un) = false. Proof. vm_cast_no_check (eq_refl false). Qed.
(* un coefficient de la matrice augmente de 1 : l'identite avec la derivee de F ne passe plus *)
Goal zero (psub pHH (pmul (co v6 (Mu (Mu (C 2) s) DD)) (padd gramP (pmul (mp 0) (mp 0))))) = false. Proof. vm_cast_no_check (eq_refl false). Qed.
(* sans decoupage en cones, le deuxieme pivot a des coefficients negatifs : le decoupage est necessaire *)
Goal strict f1 (comp [li 1 1 0; li 0 1 0; li 0 0 1] b1_11) = false /\ strict f2 (comp [li 1 1 0; li 0 1 0; li 0 0 1] b1_11) = false /\ strict f3 (comp [li 1 1 0; li 0 1 0; li 0 0 1] b1_11) = false.
Proof. repeat split; vm_cast_no_check (eq_refl false). Qed.
