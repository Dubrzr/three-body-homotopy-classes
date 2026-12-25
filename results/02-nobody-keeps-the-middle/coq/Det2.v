(* Determinant reduit, cone m1<=m3<=m2 : les coefficients negatifs sont compenses par des moyennes. *)
From Coq Require Import Reals.
Require Import Moteur Certificat Cle Quotients Red Calcul2.
Open Scope R_scope.
Theorem dC2 l : ok bl l -> 0 <= ev l (X 1) -> 0 <= ev l (X 2) -> 0 <= ev l (X 3) -> 0 <= ev l (det mC2).
Proof. intros H H1 H2 H3. refine (red_ok _ _ _ _ _ _ _ _ _ en2 H1 H2 H3 _). exact (amgm_ok _ _ _ _ _ _ H rC2). Qed.
