(* Determinant reduit, cone m1<=m3<=m2 : les coefficients negatifs sont compenses par des moyennes. *)
Require Import Moteur Certificat Cle Quotients Red.
Lemma rC2 : amgm_test cert_red_d cert_red_n cert_red (redD (zP uC2) qC2_00 qC2_11 qC2_22 qC2_01 qC2_02 qC2_12) = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
