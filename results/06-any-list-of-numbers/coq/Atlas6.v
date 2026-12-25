(* Resultat VI : les 101 vols acceptes par le noyau donnent l'atlas de maillons dont partent les theoremes A et B. *)
From Coq Require Import Reals ZArith Lra Lia List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Bouts Sym Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin6 Real6 Vers6 Mots6 Blocs6 Blc6 Don6.
Require Import VP0 VP1 VP2 VP3 VP4 VP5 VP6 VP7 VQ0 VQ1 VQ2 VQ3 VQ4 VQ5 VQ6 VQ7 VQ8 VQ9 VQ10 VQ11 VQ12 VQ13 VQ14 VQ15 VQ16 VQ17 VQ18 VQ19 VQ20 VQ21 VQ22 VQ23 VQ24 VQ25 VQ26 VQ27 VQ28 VQ29 VQ30 VQ31 VQ32 VQ33 VQ34 VQ35 VQ36 VQ37 VQ38 VQ39 VQ40 VQ41 VQ42 VQ43 VQ44 VQ45 VQ46 VQ47 VQ48 VQ49 VQ50 VQ51 VQ52 VQ53 VQ54 VQ55 VQ56 VQ57 VQ58 VQ59 VQ60 VQ61 VQ62 VQ63 VQ64 VQ65 VQ66 VQ67 VQ68 VQ69 VQ70 VQ71 VQ72 VQ73 VQ74 VQ75 VQ76 VQ77 VQ78 VQ79 VQ80 VQ81 VQ82 VQ83 VQ84 VQ85 VQ86 VQ87 VQ88 VQ89 VQ90 VQ91 VQ92.
Import ListNotations. Open Scope R_scope.
Definition posP (i:nat) : pos := nth i [pP0;pP1;pP2;pP3;pP4;pP5;pP6;pP7;pP8] pP0.
Definition posQ (i:nat) : pos := nth i [pP0;pQ1;pQ2;pQ3;pQ4;pQ5;pQ6;pQ7;pQ8;pQ9;pQ10;pQ11;pQ12;pQ13;pQ14;pQ15;pQ16;pQ17;pQ18;pQ19;pQ20;pQ21;pQ22;pQ23;pQ24;pQ25;pQ26;pQ27;pQ28;pQ29;pQ30;pQ31;pQ32;pQ33;pQ34;pQ35;pQ36;pQ37;pQ38;pQ39;pQ40;pQ41;pQ42;pQ43;pQ44;pQ45;pQ46;pQ47;pQ48;pQ49;pQ50;pQ51;pQ52;pQ53;pQ54;pQ55;pQ56;pQ57;pQ58;pQ59;pQ60;pQ61;pQ62;pQ63;pQ64;pQ65;pQ66;pQ67;pQ68;pQ69;pQ70;pQ71;pQ72;pQ73;pQ74;pQ75;pQ76;pQ77;pQ78;pQ79;pQ80;pQ81;pQ82;pQ83;pQ84;pQ85;pQ86;pQ87;pQ88;pQ89;pQ90;pQ91;pQ92;pQ93] pP0.
Definition tm6 : R := /IZR (2^12).
Lemma tm6_0 : 0<tm6. Proof. unfold tm6. apply Rinv_0_lt_compat,IZR_lt. reflexivity. Qed.
Lemma D1 : (zz Sc_ = zz P_-24)%Z. Proof. vm_compute. reflexivity. Qed.
Lemma D2 : (40<=zz P_)%Z. Proof. vm_compute. discriminate. Qed.
Lemma D3 : zz n10_ = (3*Z.of_nat (S N0_))%Z. Proof. vm_compute. reflexivity. Qed.
Lemma D4 : zz m90_ = (9^Z.of_nat (S N0_))%Z. Proof. vm_compute. reflexivity. Qed.
Lemma D5 : zz d60_ = (6*Z.of_nat (S N0_))%Z. Proof. vm_compute. reflexivity. Qed.
Lemma D6 : zz n1_ = (3*Z.of_nat (S N_))%Z. Proof. vm_compute. reflexivity. Qed.
Lemma D7 : zz m9_ = (9^Z.of_nat (S N_))%Z. Proof. vm_compute. reflexivity. Qed.
Lemma D8 : zz d6_ = (6*Z.of_nat (S N_))%Z. Proof. vm_compute. reflexivity. Qed.
Definition vers := vers_maillon P_ Sc_ D1 D2 iM_ iD_ N0_ n10_ m90_ d60_ D3 D4 D5 N_ n1_ m9_ d6_ D6 D7 D8 tm6.
Ltac fini H V := refine (vers _ _ V _ _ _ H _ _); [first [left; reflexivity|right; reflexivity]|exact (assez_ok 12 V ltac:(discriminate) ltac:(vm_compute; reflexivity))].
Definition mail (k:nat) (A B:pos) := exists x:(v4->v4->R->i5->R)*(R->R), maillon tm6 k (carte P_ A) (carte P_ B) (fst x) (snd x).
Lemma mP0 : mail (v_k vP0) pP0 pP1. Proof. fini okP0 vP0. Qed.
Lemma mP1 : mail (v_k vP1) pP1 pP2. Proof. fini okP1 vP1. Qed.
Lemma mP2 : mail (v_k vP2) pP2 pP3. Proof. fini okP2 vP2. Qed.
Lemma mP3 : mail (v_k vP3) pP3 pP4. Proof. fini okP3 vP3. Qed.
Lemma mP4 : mail (v_k vP4) pP4 pP5. Proof. fini okP4 vP4. Qed.
Lemma mP5 : mail (v_k vP5) pP5 pP6. Proof. fini okP5 vP5. Qed.
Lemma mP6 : mail (v_k vP6) pP6 pP7. Proof. fini okP6 vP6. Qed.
Lemma mP7 : mail (v_k vP7) pP7 pP8. Proof. fini okP7 vP7. Qed.
Lemma mQ0 : mail (v_k vQ0) pP0 pQ1. Proof. fini okQ0 vQ0. Qed.
Lemma mQ1 : mail (v_k vQ1) pQ1 pQ2. Proof. fini okQ1 vQ1. Qed.
Lemma mQ2 : mail (v_k vQ2) pQ2 pQ3. Proof. fini okQ2 vQ2. Qed.
Lemma mQ3 : mail (v_k vQ3) pQ3 pQ4. Proof. fini okQ3 vQ3. Qed.
Lemma mQ4 : mail (v_k vQ4) pQ4 pQ5. Proof. fini okQ4 vQ4. Qed.
Lemma mQ5 : mail (v_k vQ5) pQ5 pQ6. Proof. fini okQ5 vQ5. Qed.
Lemma mQ6 : mail (v_k vQ6) pQ6 pQ7. Proof. fini okQ6 vQ6. Qed.
Lemma mQ7 : mail (v_k vQ7) pQ7 pQ8. Proof. fini okQ7 vQ7. Qed.
Lemma mQ8 : mail (v_k vQ8) pQ8 pQ9. Proof. fini okQ8 vQ8. Qed.
Lemma mQ9 : mail (v_k vQ9) pQ9 pQ10. Proof. fini okQ9 vQ9. Qed.
Lemma mQ10 : mail (v_k vQ10) pQ10 pQ11. Proof. fini okQ10 vQ10. Qed.
Lemma mQ11 : mail (v_k vQ11) pQ11 pQ12. Proof. fini okQ11 vQ11. Qed.
Lemma mQ12 : mail (v_k vQ12) pQ12 pQ13. Proof. fini okQ12 vQ12. Qed.
Lemma mQ13 : mail (v_k vQ13) pQ13 pQ14. Proof. fini okQ13 vQ13. Qed.
Lemma mQ14 : mail (v_k vQ14) pQ14 pQ15. Proof. fini okQ14 vQ14. Qed.
Lemma mQ15 : mail (v_k vQ15) pQ15 pQ16. Proof. fini okQ15 vQ15. Qed.
Lemma mQ16 : mail (v_k vQ16) pQ16 pQ17. Proof. fini okQ16 vQ16. Qed.
Lemma mQ17 : mail (v_k vQ17) pQ17 pQ18. Proof. fini okQ17 vQ17. Qed.
Lemma mQ18 : mail (v_k vQ18) pQ18 pQ19. Proof. fini okQ18 vQ18. Qed.
Lemma mQ19 : mail (v_k vQ19) pQ19 pQ20. Proof. fini okQ19 vQ19. Qed.
Lemma mQ20 : mail (v_k vQ20) pQ20 pQ21. Proof. fini okQ20 vQ20. Qed.
Lemma mQ21 : mail (v_k vQ21) pQ21 pQ22. Proof. fini okQ21 vQ21. Qed.
Lemma mQ22 : mail (v_k vQ22) pQ22 pQ23. Proof. fini okQ22 vQ22. Qed.
Lemma mQ23 : mail (v_k vQ23) pQ23 pQ24. Proof. fini okQ23 vQ23. Qed.
Lemma mQ24 : mail (v_k vQ24) pQ24 pQ25. Proof. fini okQ24 vQ24. Qed.
Lemma mQ25 : mail (v_k vQ25) pQ25 pQ26. Proof. fini okQ25 vQ25. Qed.
Lemma mQ26 : mail (v_k vQ26) pQ26 pQ27. Proof. fini okQ26 vQ26. Qed.
Lemma mQ27 : mail (v_k vQ27) pQ27 pQ28. Proof. fini okQ27 vQ27. Qed.
Lemma mQ28 : mail (v_k vQ28) pQ28 pQ29. Proof. fini okQ28 vQ28. Qed.
Lemma mQ29 : mail (v_k vQ29) pQ29 pQ30. Proof. fini okQ29 vQ29. Qed.
Lemma mQ30 : mail (v_k vQ30) pQ30 pQ31. Proof. fini okQ30 vQ30. Qed.
Lemma mQ31 : mail (v_k vQ31) pQ31 pQ32. Proof. fini okQ31 vQ31. Qed.
Lemma mQ32 : mail (v_k vQ32) pQ32 pQ33. Proof. fini okQ32 vQ32. Qed.
Lemma mQ33 : mail (v_k vQ33) pQ33 pQ34. Proof. fini okQ33 vQ33. Qed.
Lemma mQ34 : mail (v_k vQ34) pQ34 pQ35. Proof. fini okQ34 vQ34. Qed.
Lemma mQ35 : mail (v_k vQ35) pQ35 pQ36. Proof. fini okQ35 vQ35. Qed.
Lemma mQ36 : mail (v_k vQ36) pQ36 pQ37. Proof. fini okQ36 vQ36. Qed.
Lemma mQ37 : mail (v_k vQ37) pQ37 pQ38. Proof. fini okQ37 vQ37. Qed.
Lemma mQ38 : mail (v_k vQ38) pQ38 pQ39. Proof. fini okQ38 vQ38. Qed.
Lemma mQ39 : mail (v_k vQ39) pQ39 pQ40. Proof. fini okQ39 vQ39. Qed.
Lemma mQ40 : mail (v_k vQ40) pQ40 pQ41. Proof. fini okQ40 vQ40. Qed.
Lemma mQ41 : mail (v_k vQ41) pQ41 pQ42. Proof. fini okQ41 vQ41. Qed.
Lemma mQ42 : mail (v_k vQ42) pQ42 pQ43. Proof. fini okQ42 vQ42. Qed.
Lemma mQ43 : mail (v_k vQ43) pQ43 pQ44. Proof. fini okQ43 vQ43. Qed.
Lemma mQ44 : mail (v_k vQ44) pQ44 pQ45. Proof. fini okQ44 vQ44. Qed.
Lemma mQ45 : mail (v_k vQ45) pQ45 pQ46. Proof. fini okQ45 vQ45. Qed.
Lemma mQ46 : mail (v_k vQ46) pQ46 pQ47. Proof. fini okQ46 vQ46. Qed.
Lemma mQ47 : mail (v_k vQ47) pQ47 pQ48. Proof. fini okQ47 vQ47. Qed.
Lemma mQ48 : mail (v_k vQ48) pQ48 pQ49. Proof. fini okQ48 vQ48. Qed.
Lemma mQ49 : mail (v_k vQ49) pQ49 pQ50. Proof. fini okQ49 vQ49. Qed.
Lemma mQ50 : mail (v_k vQ50) pQ50 pQ51. Proof. fini okQ50 vQ50. Qed.
Lemma mQ51 : mail (v_k vQ51) pQ51 pQ52. Proof. fini okQ51 vQ51. Qed.
Lemma mQ52 : mail (v_k vQ52) pQ52 pQ53. Proof. fini okQ52 vQ52. Qed.
Lemma mQ53 : mail (v_k vQ53) pQ53 pQ54. Proof. fini okQ53 vQ53. Qed.
Lemma mQ54 : mail (v_k vQ54) pQ54 pQ55. Proof. fini okQ54 vQ54. Qed.
Lemma mQ55 : mail (v_k vQ55) pQ55 pQ56. Proof. fini okQ55 vQ55. Qed.
Lemma mQ56 : mail (v_k vQ56) pQ56 pQ57. Proof. fini okQ56 vQ56. Qed.
Lemma mQ57 : mail (v_k vQ57) pQ57 pQ58. Proof. fini okQ57 vQ57. Qed.
Lemma mQ58 : mail (v_k vQ58) pQ58 pQ59. Proof. fini okQ58 vQ58. Qed.
Lemma mQ59 : mail (v_k vQ59) pQ59 pQ60. Proof. fini okQ59 vQ59. Qed.
Lemma mQ60 : mail (v_k vQ60) pQ60 pQ61. Proof. fini okQ60 vQ60. Qed.
Lemma mQ61 : mail (v_k vQ61) pQ61 pQ62. Proof. fini okQ61 vQ61. Qed.
Lemma mQ62 : mail (v_k vQ62) pQ62 pQ63. Proof. fini okQ62 vQ62. Qed.
Lemma mQ63 : mail (v_k vQ63) pQ63 pQ64. Proof. fini okQ63 vQ63. Qed.
Lemma mQ64 : mail (v_k vQ64) pQ64 pQ65. Proof. fini okQ64 vQ64. Qed.
Lemma mQ65 : mail (v_k vQ65) pQ65 pQ66. Proof. fini okQ65 vQ65. Qed.
Lemma mQ66 : mail (v_k vQ66) pQ66 pQ67. Proof. fini okQ66 vQ66. Qed.
Lemma mQ67 : mail (v_k vQ67) pQ67 pQ68. Proof. fini okQ67 vQ67. Qed.
Lemma mQ68 : mail (v_k vQ68) pQ68 pQ69. Proof. fini okQ68 vQ68. Qed.
Lemma mQ69 : mail (v_k vQ69) pQ69 pQ70. Proof. fini okQ69 vQ69. Qed.
Lemma mQ70 : mail (v_k vQ70) pQ70 pQ71. Proof. fini okQ70 vQ70. Qed.
Lemma mQ71 : mail (v_k vQ71) pQ71 pQ72. Proof. fini okQ71 vQ71. Qed.
Lemma mQ72 : mail (v_k vQ72) pQ72 pQ73. Proof. fini okQ72 vQ72. Qed.
Lemma mQ73 : mail (v_k vQ73) pQ73 pQ74. Proof. fini okQ73 vQ73. Qed.
Lemma mQ74 : mail (v_k vQ74) pQ74 pQ75. Proof. fini okQ74 vQ74. Qed.
Lemma mQ75 : mail (v_k vQ75) pQ75 pQ76. Proof. fini okQ75 vQ75. Qed.
Lemma mQ76 : mail (v_k vQ76) pQ76 pQ77. Proof. fini okQ76 vQ76. Qed.
Lemma mQ77 : mail (v_k vQ77) pQ77 pQ78. Proof. fini okQ77 vQ77. Qed.
Lemma mQ78 : mail (v_k vQ78) pQ78 pQ79. Proof. fini okQ78 vQ78. Qed.
Lemma mQ79 : mail (v_k vQ79) pQ79 pQ80. Proof. fini okQ79 vQ79. Qed.
Lemma mQ80 : mail (v_k vQ80) pQ80 pQ81. Proof. fini okQ80 vQ80. Qed.
Lemma mQ81 : mail (v_k vQ81) pQ81 pQ82. Proof. fini okQ81 vQ81. Qed.
Lemma mQ82 : mail (v_k vQ82) pQ82 pQ83. Proof. fini okQ82 vQ82. Qed.
Lemma mQ83 : mail (v_k vQ83) pQ83 pQ84. Proof. fini okQ83 vQ83. Qed.
Lemma mQ84 : mail (v_k vQ84) pQ84 pQ85. Proof. fini okQ84 vQ84. Qed.
Lemma mQ85 : mail (v_k vQ85) pQ85 pQ86. Proof. fini okQ85 vQ85. Qed.
Lemma mQ86 : mail (v_k vQ86) pQ86 pQ87. Proof. fini okQ86 vQ86. Qed.
Lemma mQ87 : mail (v_k vQ87) pQ87 pQ88. Proof. fini okQ87 vQ87. Qed.
Lemma mQ88 : mail (v_k vQ88) pQ88 pQ89. Proof. fini okQ88 vQ88. Qed.
Lemma mQ89 : mail (v_k vQ89) pQ89 pQ90. Proof. fini okQ89 vQ89. Qed.
Lemma mQ90 : mail (v_k vQ90) pQ90 pQ91. Proof. fini okQ90 vQ90. Qed.
Lemma mQ91 : mail (v_k vQ91) pQ91 pQ92. Proof. fini okQ91 vQ91. Qed.
Lemma mQ92 : mail (v_k vQ92) pQ92 pQ93. Proof. fini okQ92 vQ92. Qed.
Lemma mP i : (i<nP)%nat -> mail (kP i) (posP i) (posP (S i)).
Proof. intro H. unfold nP in H. destruct i as [|i]; [exact mP0|]. destruct i as [|i]; [exact mP1|]. destruct i as [|i]; [exact mP2|]. destruct i as [|i]; [exact mP3|]. destruct i as [|i]; [exact mP4|]. destruct i as [|i]; [exact mP5|]. destruct i as [|i]; [exact mP6|]. destruct i as [|i]; [exact mP7|]. exfalso; lia. Qed.
Lemma mQ i : (i<nQ)%nat -> mail (kQ i) (posQ i) (posQ (S i)).
Proof. intro H. unfold nQ in H. destruct i as [|i]; [exact mQ0|]. destruct i as [|i]; [exact mQ1|]. destruct i as [|i]; [exact mQ2|]. destruct i as [|i]; [exact mQ3|]. destruct i as [|i]; [exact mQ4|]. destruct i as [|i]; [exact mQ5|]. destruct i as [|i]; [exact mQ6|]. destruct i as [|i]; [exact mQ7|]. destruct i as [|i]; [exact mQ8|]. destruct i as [|i]; [exact mQ9|]. destruct i as [|i]; [exact mQ10|]. destruct i as [|i]; [exact mQ11|]. destruct i as [|i]; [exact mQ12|]. destruct i as [|i]; [exact mQ13|]. destruct i as [|i]; [exact mQ14|]. destruct i as [|i]; [exact mQ15|]. destruct i as [|i]; [exact mQ16|]. destruct i as [|i]; [exact mQ17|]. destruct i as [|i]; [exact mQ18|]. destruct i as [|i]; [exact mQ19|]. destruct i as [|i]; [exact mQ20|]. destruct i as [|i]; [exact mQ21|]. destruct i as [|i]; [exact mQ22|]. destruct i as [|i]; [exact mQ23|]. destruct i as [|i]; [exact mQ24|]. destruct i as [|i]; [exact mQ25|]. destruct i as [|i]; [exact mQ26|]. destruct i as [|i]; [exact mQ27|]. destruct i as [|i]; [exact mQ28|]. destruct i as [|i]; [exact mQ29|]. destruct i as [|i]; [exact mQ30|]. destruct i as [|i]; [exact mQ31|]. destruct i as [|i]; [exact mQ32|]. destruct i as [|i]; [exact mQ33|]. destruct i as [|i]; [exact mQ34|]. destruct i as [|i]; [exact mQ35|]. destruct i as [|i]; [exact mQ36|]. destruct i as [|i]; [exact mQ37|]. destruct i as [|i]; [exact mQ38|]. destruct i as [|i]; [exact mQ39|]. destruct i as [|i]; [exact mQ40|]. destruct i as [|i]; [exact mQ41|]. destruct i as [|i]; [exact mQ42|]. destruct i as [|i]; [exact mQ43|]. destruct i as [|i]; [exact mQ44|]. destruct i as [|i]; [exact mQ45|]. destruct i as [|i]; [exact mQ46|]. destruct i as [|i]; [exact mQ47|]. destruct i as [|i]; [exact mQ48|]. destruct i as [|i]; [exact mQ49|]. destruct i as [|i]; [exact mQ50|]. destruct i as [|i]; [exact mQ51|]. destruct i as [|i]; [exact mQ52|]. destruct i as [|i]; [exact mQ53|]. destruct i as [|i]; [exact mQ54|]. destruct i as [|i]; [exact mQ55|]. destruct i as [|i]; [exact mQ56|]. destruct i as [|i]; [exact mQ57|]. destruct i as [|i]; [exact mQ58|]. destruct i as [|i]; [exact mQ59|]. destruct i as [|i]; [exact mQ60|]. destruct i as [|i]; [exact mQ61|]. destruct i as [|i]; [exact mQ62|]. destruct i as [|i]; [exact mQ63|]. destruct i as [|i]; [exact mQ64|]. destruct i as [|i]; [exact mQ65|]. destruct i as [|i]; [exact mQ66|]. destruct i as [|i]; [exact mQ67|]. destruct i as [|i]; [exact mQ68|]. destruct i as [|i]; [exact mQ69|]. destruct i as [|i]; [exact mQ70|]. destruct i as [|i]; [exact mQ71|]. destruct i as [|i]; [exact mQ72|]. destruct i as [|i]; [exact mQ73|]. destruct i as [|i]; [exact mQ74|]. destruct i as [|i]; [exact mQ75|]. destruct i as [|i]; [exact mQ76|]. destruct i as [|i]; [exact mQ77|]. destruct i as [|i]; [exact mQ78|]. destruct i as [|i]; [exact mQ79|]. destruct i as [|i]; [exact mQ80|]. destruct i as [|i]; [exact mQ81|]. destruct i as [|i]; [exact mQ82|]. destruct i as [|i]; [exact mQ83|]. destruct i as [|i]; [exact mQ84|]. destruct i as [|i]; [exact mQ85|]. destruct i as [|i]; [exact mQ86|]. destruct i as [|i]; [exact mQ87|]. destruct i as [|i]; [exact mQ88|]. destruct i as [|i]; [exact mQ89|]. destruct i as [|i]; [exact mQ90|]. destruct i as [|i]; [exact mQ91|]. destruct i as [|i]; [exact mQ92|]. exfalso; lia. Qed.
Definition cP (i:nat) := carte P_ (posP i). Definition cQ (i:nat) := carte P_ (posQ i).
Lemma S0 : rC (cP O) = cP O. Proof. exact (sym6_ok P_ pP0 ltac:(vm_compute; reflexivity)). Qed.
Lemma S1 : rC (cP nP) = cP nP. Proof. exact (sym6_ok P_ pP8 ltac:(vm_compute; reflexivity)). Qed.
Lemma S2 : rC (cQ nQ) = cQ nQ. Proof. exact (sym6_ok P_ pQ93 ltac:(vm_compute; reflexivity)). Qed.
Theorem atlas : exists (NP NQ:nat->v4->v4->R->i5->R) (TP TQ:nat->R->R),
 (forall i, (i<nP)%nat -> maillon tm6 (kP i) (cP i) (cP (S i)) (NP i) (TP i)) /\ (forall i, (i<nQ)%nat -> maillon tm6 (kQ i) (cQ i) (cQ (S i)) (NQ i) (TQ i)).
Proof. pose (x0 := ((fun _ _ _ _ => 0),(fun _ => 0)) : (v4->v4->R->i5->R)*(R->R)). destruct (choix_fini _ x0 (fun i x => maillon tm6 (kP i) (cP i) (cP (S i)) (fst x) (snd x)) nP mP) as [f F]. destruct (choix_fini _ x0 (fun i x => maillon tm6 (kQ i) (cQ i) (cQ (S i)) (fst x) (snd x)) nQ mQ) as [g G].
 exists (fun i => fst (f i)),(fun i => fst (g i)),(fun i => snd (f i)),(fun i => snd (g i)). split; assumption. Qed.
