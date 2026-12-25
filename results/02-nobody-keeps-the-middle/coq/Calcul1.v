(* Determinant reduit, cone m1<=m2<=m3 : tous les coefficients sont positifs. *)
Require Import Moteur Certificat Cle Quotients Red.
Lemma rC1 : nonneg (redD (zP uC1) qC1_00 qC1_11 qC1_22 qC1_01 qC1_02 qC1_12) = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
