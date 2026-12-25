(* Determinant reduit, cone m1<=m2<=m3 : tous les coefficients sont positifs. *)
From Coq Require Import Reals.
Require Import Moteur Certificat Cle Quotients Red Calcul1.
Open Scope R_scope.
Theorem dC1 l : ok bl l -> 0 <= ev l (X 1) -> 0 <= ev l (X 2) -> 0 <= ev l (X 3) -> 0 <= ev l (det mC1).
Proof. intros H H1 H2 H3. refine (red_ok _ _ _ _ _ _ _ _ _ en1 H1 H2 H3 _). exact (nonneg_ok _ _ _ H rC1). Qed.
