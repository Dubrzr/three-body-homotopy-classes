Require Import Moteur Certificat Cle. From Coq Require Import List ZArith Bool.
(* certificats truques : le test doit repondre false, et la fausse preuve doit etre refusee *)
Compute (forallb cbon cert_b, cbon (match cert_b with k::_ => K (ce k) (ce1 k) (ce2 k) (cp k) (cq k) (cc1 k) (cc2 k) (cw k * 3) | _ => K nil nil nil 0 0 0%Z 0%Z 0%Z end)).
Lemma faux : amgm_test cert_b_d cert_b_n (tl cert_b) (co (env uC2 gen 0 0 0) BB) = true.
Proof. vm_cast_no_check (eq_refl true). Fail Qed. Abort.
