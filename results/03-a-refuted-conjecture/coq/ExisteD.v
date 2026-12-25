(* Assemblage des tranches de calcul : existence de l'arc symetrique, masses 1, 1, (1/2). *)
From Coq Require Import Reals ZArith Lra Lia List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Certif Chaine DonD.
Require Import CalD_i CalD_c0 CalD_c1 CalD_b1 CalD_c2 CalD_b2 CalD_c3 CalD_b3 CalD_c4 CalD_b4 CalD_f.
Import ListNotations. Open Scope R_scope.
Ltac chf := match goal with |- context [zz ?x] => let v := eval vm_compute in (zz x) in change (zz x) with v end.
Lemma A1_ : (zz Sc_ = zz P_-24)%Z. Proof. vm_compute. reflexivity. Qed.
Lemma A2_ : (40<=zz P_)%Z. Proof. vm_compute. discriminate. Qed.
Lemma A3_ : (zz Sc0_ = zz P0_-24)%Z. Proof. vm_compute. reflexivity. Qed.
Lemma A4_ : (40<=zz P0_)%Z. Proof. vm_compute. discriminate. Qed.
Lemma A5_ : (zz P_<=zz P0_)%Z. Proof. vm_compute. discriminate. Qed.
Lemma B1_ : zz n1_ = (3*Z.of_nat (S N_))%Z. Proof. vm_compute. reflexivity. Qed.
Lemma B2_ : zz m9_ = (9^Z.of_nat (S N_))%Z. Proof. vm_compute. reflexivity. Qed.
Lemma B3_ : zz d6_ = (6*Z.of_nat (S N_))%Z. Proof. vm_compute. reflexivity. Qed.
Lemma B4_ : zz n10_ = (3*Z.of_nat (S N0_))%Z. Proof. vm_compute. reflexivity. Qed.
Lemma B5_ : zz m90_ = (9^Z.of_nat (S N0_))%Z. Proof. vm_compute. reflexivity. Qed.
Lemma B6_ : zz d60_ = (6*Z.of_nat (S N0_))%Z. Proof. vm_compute. reflexivity. Qed.
Lemma C1_ : (0<=zz lx_)%Z. Proof. vm_compute. discriminate. Qed.
Lemma C2_ : (0<=zz rn_)%Z. Proof. vm_compute. discriminate. Qed.
Lemma C3_ : (0<=zz rb_)%Z. Proof. vm_compute. discriminate. Qed.
Lemma C4_ : (0<=zz kc_)%Z. Proof. vm_compute. discriminate. Qed.
Lemma C5_ i : (0<=zz (la_ i)<=zz P_)%Z. Proof. destruct i; vm_compute; split; discriminate. Qed.
Lemma C6_ : (zz (detz c_)<>0)%Z. Proof. vm_compute. discriminate. Qed.
Lemma D1_ : 0<(1/2). Proof. lra. Qed.
Lemma D2_ : IZR (zz m3b_) = 2*(1/2). Proof. chf. lra. Qed.
Lemma D3_ p q : IZR (zz (cz_ p q)) = cr (1/2) p q. Proof. destruct p,q; unfold cr; chf; lra. Qed.
Notation O1 := (Ok1 P0_ Sc0_ X0_ V0_ lx_ rn_ rb_ (1/2)).
Notation O2 := (Ok2 P_ Sc_ P0_ X0_ V0_ lx_ rn_ rb_ la_ (1/2)).
Lemma t_i1 : ini1 P0_ Sc0_ X0_ V0_ lx_ m3b_ a_0 = true. Proof. exact (proj1 (proj1 (andb_true_iff _ _) (proj1 (proj1 (andb_true_iff _ _) t_i)))). Qed.
Lemma t_i2 : ini2 P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ m3b_ rn_ rb_ la_ cz_ hd_ b_1 = true. Proof. exact (proj2 (proj1 (andb_true_iff _ _) (proj1 (proj1 (andb_true_iff _ _) t_i)))). Qed.
Lemma t_i3 : neg_ok P_ Sc_ P0_ X0_ V0_ lx_ m3b_ rn_ rb_ la_ = true. Proof. exact (proj2 (proj1 (andb_true_iff _ _) t_i)). Qed.
Lemma c_0 : O1 a_0 []. Proof. exact (ini1_ok P0_ Sc0_ X0_ V0_ lx_ m3b_ rn_ rb_ (1/2) A3_ A4_ C1_ D1_ D2_ a_0 t_i1). Qed.
Lemma c_1 : O1 a_1 ([]++h_0). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ (1/2) A3_ A4_ B4_ D3_ h_0 a_0 a_1 _ t_c0 c_0). Qed.
Lemma c_2 : O1 a_2 (([]++h_0)++h_1). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ (1/2) A3_ A4_ B4_ D3_ h_1 a_1 a_2 _ t_c1 c_1). Qed.
Lemma c_3 : O1 a_3 ((([]++h_0)++h_1)++h_2). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ (1/2) A3_ A4_ B4_ D3_ h_2 a_2 a_3 _ t_c2 c_2). Qed.
Lemma c_4 : O1 a_4 (((([]++h_0)++h_1)++h_2)++h_3). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ (1/2) A3_ A4_ B4_ D3_ h_3 a_3 a_4 _ t_c3 c_3). Qed.
Lemma c_5 : O1 a_5 ((((([]++h_0)++h_1)++h_2)++h_3)++h_4). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ (1/2) A3_ A4_ B4_ D3_ h_4 a_4 a_5 _ t_c4 c_4). Qed.
Lemma d_1 : O2 b_1 k_1 ([]++h_0). Proof. exact (ini2_ok P_ Sc_ P0_ N_ N0_ n1_ m9_ d6_ n10_ m90_ d60_ X0_ V0_ lx_ m3b_ rn_ rb_ la_ cz_ (1/2) A1_ A2_ A5_ B1_ B2_ B3_ B4_ B5_ B6_ C1_ C2_ C3_ C5_ D1_ D2_ D3_ hd_ b_1 t_i2). Qed.
Lemma d_2 : O2 b_2 k_2 (([]++h_0)++h_1). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ (1/2) A1_ A2_ B1_ D3_ h_1 b_1 k_1 b_2 k_2 _ t_b1 d_1). Qed.
Lemma d_3 : O2 b_3 k_3 ((([]++h_0)++h_1)++h_2). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ (1/2) A1_ A2_ B1_ D3_ h_2 b_2 k_2 b_3 k_3 _ t_b2 d_2). Qed.
Lemma d_4 : O2 b_4 k_4 (((([]++h_0)++h_1)++h_2)++h_3). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ (1/2) A1_ A2_ B1_ D3_ h_3 b_3 k_3 b_4 k_4 _ t_b3 d_3). Qed.
Lemma d_5 : O2 b_5 k_5 ((((([]++h_0)++h_1)++h_2)++h_3)++h_4). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ (1/2) A1_ A2_ B1_ D3_ h_4 b_4 k_4 b_5 k_5 _ t_b4 d_4). Qed.
Theorem existe : exists x v T yT, -1<x<1 /\ enR (1/2) (dep (lam lx_) (1/2) x v)<0 /\ arc (1/2) T (dep (lam lx_) (1/2) x v) yT (k_5++[1%nat]) /\ forall i, phi yT i = 0.
Proof. exact (existence P_ Sc_ P0_ Sc0_ N_ N0_ n1_ m9_ d6_ n10_ m90_ d60_ X0_ V0_ S0_ lx_ m3b_ rn_ rb_ kc_ c_ la_ cz_ (1/2) A1_ A2_ A3_ A4_ A5_ B1_ B2_ B3_ B4_ B5_ B6_ C1_ C2_ C3_ C4_ C5_ C6_ D1_ D2_ D3_ _ hf_ a_5 b_5 k_5 1 c_5 d_5 t_f t_i3). Qed.
