(* Assemblage des tranches de calcul : existence de l'arc symetrique, masses 1, 1, 1. *)
From Coq Require Import Reals ZArith Lra Lia List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Certif Chaine DonS.
Require Import CalS_i CalS_c0 CalS_c1 CalS_b1 CalS_c2 CalS_b2 CalS_c3 CalS_b3 CalS_c4 CalS_b4 CalS_c5 CalS_b5 CalS_c6 CalS_b6 CalS_c7 CalS_b7 CalS_c8 CalS_b8 CalS_c9 CalS_b9 CalS_c10 CalS_b10 CalS_c11 CalS_b11 CalS_c12 CalS_b12 CalS_c13 CalS_b13 CalS_c14 CalS_b14 CalS_c15 CalS_b15 CalS_c16 CalS_b16 CalS_c17 CalS_b17 CalS_c18 CalS_b18 CalS_c19 CalS_b19 CalS_c20 CalS_b20 CalS_f.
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
Lemma D1_ : 0<1. Proof. lra. Qed.
Lemma D2_ : IZR (zz m3b_) = 2*1. Proof. chf. lra. Qed.
Lemma D3_ p q : IZR (zz (cz_ p q)) = cr 1 p q. Proof. destruct p,q; unfold cr; chf; lra. Qed.
Notation O1 := (Ok1 P0_ Sc0_ X0_ V0_ lx_ rn_ rb_ 1).
Notation O2 := (Ok2 P_ Sc_ P0_ X0_ V0_ lx_ rn_ rb_ la_ 1).
Lemma t_i1 : ini1 P0_ Sc0_ X0_ V0_ lx_ m3b_ a_0 = true. Proof. exact (proj1 (proj1 (andb_true_iff _ _) (proj1 (proj1 (andb_true_iff _ _) t_i)))). Qed.
Lemma t_i2 : ini2 P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ m3b_ rn_ rb_ la_ cz_ hd_ b_1 = true. Proof. exact (proj2 (proj1 (andb_true_iff _ _) (proj1 (proj1 (andb_true_iff _ _) t_i)))). Qed.
Lemma t_i3 : neg_ok P_ Sc_ P0_ X0_ V0_ lx_ m3b_ rn_ rb_ la_ = true. Proof. exact (proj2 (proj1 (andb_true_iff _ _) t_i)). Qed.
Lemma c_0 : O1 a_0 []. Proof. exact (ini1_ok P0_ Sc0_ X0_ V0_ lx_ m3b_ rn_ rb_ 1 A3_ A4_ C1_ D1_ D2_ a_0 t_i1). Qed.
Lemma c_1 : O1 a_1 ([]++h_0). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_0 a_0 a_1 _ t_c0 c_0). Qed.
Lemma c_2 : O1 a_2 (([]++h_0)++h_1). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_1 a_1 a_2 _ t_c1 c_1). Qed.
Lemma c_3 : O1 a_3 ((([]++h_0)++h_1)++h_2). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_2 a_2 a_3 _ t_c2 c_2). Qed.
Lemma c_4 : O1 a_4 (((([]++h_0)++h_1)++h_2)++h_3). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_3 a_3 a_4 _ t_c3 c_3). Qed.
Lemma c_5 : O1 a_5 ((((([]++h_0)++h_1)++h_2)++h_3)++h_4). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_4 a_4 a_5 _ t_c4 c_4). Qed.
Lemma c_6 : O1 a_6 (((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_5 a_5 a_6 _ t_c5 c_5). Qed.
Lemma c_7 : O1 a_7 ((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_6 a_6 a_7 _ t_c6 c_6). Qed.
Lemma c_8 : O1 a_8 (((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_7 a_7 a_8 _ t_c7 c_7). Qed.
Lemma c_9 : O1 a_9 ((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_8 a_8 a_9 _ t_c8 c_8). Qed.
Lemma c_10 : O1 a_10 (((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_9 a_9 a_10 _ t_c9 c_9). Qed.
Lemma c_11 : O1 a_11 ((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_10 a_10 a_11 _ t_c10 c_10). Qed.
Lemma c_12 : O1 a_12 (((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_11 a_11 a_12 _ t_c11 c_11). Qed.
Lemma c_13 : O1 a_13 ((((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11)++h_12). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_12 a_12 a_13 _ t_c12 c_12). Qed.
Lemma c_14 : O1 a_14 (((((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11)++h_12)++h_13). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_13 a_13 a_14 _ t_c13 c_13). Qed.
Lemma c_15 : O1 a_15 ((((((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11)++h_12)++h_13)++h_14). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_14 a_14 a_15 _ t_c14 c_14). Qed.
Lemma c_16 : O1 a_16 (((((((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11)++h_12)++h_13)++h_14)++h_15). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_15 a_15 a_16 _ t_c15 c_15). Qed.
Lemma c_17 : O1 a_17 ((((((((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11)++h_12)++h_13)++h_14)++h_15)++h_16). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_16 a_16 a_17 _ t_c16 c_16). Qed.
Lemma c_18 : O1 a_18 (((((((((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11)++h_12)++h_13)++h_14)++h_15)++h_16)++h_17). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_17 a_17 a_18 _ t_c17 c_17). Qed.
Lemma c_19 : O1 a_19 ((((((((((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11)++h_12)++h_13)++h_14)++h_15)++h_16)++h_17)++h_18). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_18 a_18 a_19 _ t_c18 c_18). Qed.
Lemma c_20 : O1 a_20 (((((((((((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11)++h_12)++h_13)++h_14)++h_15)++h_16)++h_17)++h_18)++h_19). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_19 a_19 a_20 _ t_c19 c_19). Qed.
Lemma c_21 : O1 a_21 ((((((((((((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11)++h_12)++h_13)++h_14)++h_15)++h_16)++h_17)++h_18)++h_19)++h_20). Proof. exact (seg1_ok P0_ Sc0_ N0_ n10_ X0_ V0_ lx_ rn_ rb_ cz_ 1 A3_ A4_ B4_ D3_ h_20 a_20 a_21 _ t_c20 c_20). Qed.
Lemma d_1 : O2 b_1 k_1 ([]++h_0). Proof. exact (ini2_ok P_ Sc_ P0_ N_ N0_ n1_ m9_ d6_ n10_ m90_ d60_ X0_ V0_ lx_ m3b_ rn_ rb_ la_ cz_ 1 A1_ A2_ A5_ B1_ B2_ B3_ B4_ B5_ B6_ C1_ C2_ C3_ C5_ D1_ D2_ D3_ hd_ b_1 t_i2). Qed.
Lemma d_2 : O2 b_2 k_2 (([]++h_0)++h_1). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_1 b_1 k_1 b_2 k_2 _ t_b1 d_1). Qed.
Lemma d_3 : O2 b_3 k_3 ((([]++h_0)++h_1)++h_2). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_2 b_2 k_2 b_3 k_3 _ t_b2 d_2). Qed.
Lemma d_4 : O2 b_4 k_4 (((([]++h_0)++h_1)++h_2)++h_3). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_3 b_3 k_3 b_4 k_4 _ t_b3 d_3). Qed.
Lemma d_5 : O2 b_5 k_5 ((((([]++h_0)++h_1)++h_2)++h_3)++h_4). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_4 b_4 k_4 b_5 k_5 _ t_b4 d_4). Qed.
Lemma d_6 : O2 b_6 k_6 (((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_5 b_5 k_5 b_6 k_6 _ t_b5 d_5). Qed.
Lemma d_7 : O2 b_7 k_7 ((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_6 b_6 k_6 b_7 k_7 _ t_b6 d_6). Qed.
Lemma d_8 : O2 b_8 k_8 (((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_7 b_7 k_7 b_8 k_8 _ t_b7 d_7). Qed.
Lemma d_9 : O2 b_9 k_9 ((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_8 b_8 k_8 b_9 k_9 _ t_b8 d_8). Qed.
Lemma d_10 : O2 b_10 k_10 (((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_9 b_9 k_9 b_10 k_10 _ t_b9 d_9). Qed.
Lemma d_11 : O2 b_11 k_11 ((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_10 b_10 k_10 b_11 k_11 _ t_b10 d_10). Qed.
Lemma d_12 : O2 b_12 k_12 (((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_11 b_11 k_11 b_12 k_12 _ t_b11 d_11). Qed.
Lemma d_13 : O2 b_13 k_13 ((((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11)++h_12). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_12 b_12 k_12 b_13 k_13 _ t_b12 d_12). Qed.
Lemma d_14 : O2 b_14 k_14 (((((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11)++h_12)++h_13). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_13 b_13 k_13 b_14 k_14 _ t_b13 d_13). Qed.
Lemma d_15 : O2 b_15 k_15 ((((((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11)++h_12)++h_13)++h_14). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_14 b_14 k_14 b_15 k_15 _ t_b14 d_14). Qed.
Lemma d_16 : O2 b_16 k_16 (((((((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11)++h_12)++h_13)++h_14)++h_15). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_15 b_15 k_15 b_16 k_16 _ t_b15 d_15). Qed.
Lemma d_17 : O2 b_17 k_17 ((((((((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11)++h_12)++h_13)++h_14)++h_15)++h_16). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_16 b_16 k_16 b_17 k_17 _ t_b16 d_16). Qed.
Lemma d_18 : O2 b_18 k_18 (((((((((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11)++h_12)++h_13)++h_14)++h_15)++h_16)++h_17). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_17 b_17 k_17 b_18 k_18 _ t_b17 d_17). Qed.
Lemma d_19 : O2 b_19 k_19 ((((((((((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11)++h_12)++h_13)++h_14)++h_15)++h_16)++h_17)++h_18). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_18 b_18 k_18 b_19 k_19 _ t_b18 d_18). Qed.
Lemma d_20 : O2 b_20 k_20 (((((((((((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11)++h_12)++h_13)++h_14)++h_15)++h_16)++h_17)++h_18)++h_19). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_19 b_19 k_19 b_20 k_20 _ t_b19 d_19). Qed.
Lemma d_21 : O2 b_21 k_21 ((((((((((((((((((((([]++h_0)++h_1)++h_2)++h_3)++h_4)++h_5)++h_6)++h_7)++h_8)++h_9)++h_10)++h_11)++h_12)++h_13)++h_14)++h_15)++h_16)++h_17)++h_18)++h_19)++h_20). Proof. exact (seg2_ok P_ Sc_ P0_ N_ n1_ X0_ V0_ lx_ rn_ rb_ la_ cz_ 1 A1_ A2_ B1_ D3_ h_20 b_20 k_20 b_21 k_21 _ t_b20 d_20). Qed.
Theorem existe : exists x v T yT, -1<x<1 /\ enR 1 (dep (lam lx_) 1 x v)<0 /\ arc 1 T (dep (lam lx_) 1 x v) yT (k_21++[2%nat]) /\ forall i, phi yT i = 0.
Proof. exact (existence P_ Sc_ P0_ Sc0_ N_ N0_ n1_ m9_ d6_ n10_ m90_ d60_ X0_ V0_ S0_ lx_ m3b_ rn_ rb_ kc_ c_ la_ cz_ 1 A1_ A2_ A3_ A4_ A5_ B1_ B2_ B3_ B4_ B5_ B6_ C1_ C2_ C3_ C4_ C5_ C6_ D1_ D2_ D3_ _ hf_ a_21 b_21 k_21 2 c_21 d_21 t_f t_i3). Qed.
