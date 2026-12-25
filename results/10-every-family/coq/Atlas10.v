(* Les vols acceptes des deux figures en miroir donnent leurs maillons. Les autres (manege, arret) viennent de Atlas9. *)
From Coq Require Import Reals ZArith Lra Lia List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Bouts Sym Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9 Vers9 Don9 Atlas9 Miroir10.
Require Import DonY DonZ.
Require Import VY0 VY1 VY2 VY3 VY4 VY5 VY6 VY7 VY8 VY9 VY10 VY11 VY12 VY13 VY14 VY15 VY16 VY17 VY18 VY19 VY20 VY21 VY22 VY23 VY24 VY25 VY26 VY27 VY28 VY29 VY30 VY31 VY32 VY33 VY34 VY35 VY36 VY37 VY38 VY39 VY40 VY41 VY42 VY43 VY44 VY45 VY46 VY47 VY48 VY49 VY50 VY51 VY52 VY53 VY54 VY55 VY56 VY57 VY58 VY59 VY60 VY61 VY62 VY63 VY64 VY65 VY66 VY67 VY68 VY69 VY70 VY71 VY72 VY73 VY74 VY75 VY76 VY77 VY78 VY79 VY80 VY81 VY82 VY83 VY84 VY85 VY86 VY87 VY88 VY89 VY90 VY91 VY92 VY93 VY94 VY95 VY96 VY97 VY98 VY99 VY100 VY101 VY102 VY103 VY104 VY105 VY106 VY107 VY108 VY109 VY110 VY111 VY112 VY113 VY114 VY115 VY116 VY117 VY118 VY119 VY120 VY121 VY122 VY123 VY124 VY125 VY126 VY127 VY128 VY129 VY130 VY131 VY132 VY133 VY134 VY135.
Require Import VZ0 VZ1 VZ2 VZ3 VZ4 VZ5 VZ6 VZ7 VZ8 VZ9 VZ10 VZ11 VZ12 VZ13 VZ14 VZ15 VZ16 VZ17 VZ18 VZ19 VZ20 VZ21 VZ22 VZ23 VZ24 VZ25 VZ26 VZ27 VZ28 VZ29 VZ30 VZ31 VZ32 VZ33 VZ34 VZ35 VZ36 VZ37 VZ38 VZ39 VZ40 VZ41 VZ42 VZ43 VZ44 VZ45 VZ46 VZ47 VZ48 VZ49 VZ50 VZ51 VZ52 VZ53 VZ54 VZ55 VZ56 VZ57 VZ58 VZ59 VZ60 VZ61 VZ62 VZ63 VZ64 VZ65 VZ66 VZ67 VZ68 VZ69 VZ70 VZ71 VZ72 VZ73 VZ74 VZ75 VZ76 VZ77 VZ78 VZ79 VZ80 VZ81 VZ82 VZ83 VZ84 VZ85 VZ86 VZ87 VZ88 VZ89 VZ90 VZ91 VZ92 VZ93 VZ94 VZ95 VZ96 VZ97 VZ98 VZ99 VZ100 VZ101 VZ102 VZ103 VZ104 VZ105 VZ106 VZ107 VZ108 VZ109 VZ110 VZ111 VZ112 VZ113 VZ114 VZ115 VZ116 VZ117 VZ118 VZ119 VZ120 VZ121 VZ122 VZ123 VZ124 VZ125 VZ126 VZ127 VZ128 VZ129 VZ130 VZ131 VZ132 VZ133 VZ134 VZ135 VZ136.
Import ListNotations. Open Scope R_scope.
(* une position dont la carte commute avec le miroir : vitesses radiales nulles au centre *)
Definition symE (A:pos) : bool := let c := fun i => zz (ce A i) in let r := fun i j => zz (re A i j) in let e := fun i => zz (ep A i) in
 (c K3=?0)%Z && (c K4=?0)%Z && (e K1=?e K3)%Z && (e K2=?e K4)%Z &&
 (r K1 K1=?r K1 K3)%Z && (r K2 K1=?r K2 K3)%Z && (r K3 K1=?-r K3 K3)%Z && (r K4 K1=?-r K4 K3)%Z &&
 (r K1 K2=?r K1 K4)%Z && (r K2 K2=?r K2 K4)%Z && (r K3 K2=?-r K3 K4)%Z && (r K4 K2=?-r K4 K4)%Z.
Lemma symE_ok P A : symE A = true -> mC (carte P A) = carte P A.
Proof. unfold symE. rewrite !andb_true_iff,!Z.eqb_eq. intros [[[[[[[[[[[c1 c2] e1] e2] r1] r2] r3] r4] r5] r6] r7] r8].
 assert (t1: ta (ep A) K1 = ta (ep A) K3) by (unfold ta; now rewrite e1). assert (t2: ta (ep A) K2 = ta (ep A) K4) by (unfold ta; now rewrite e2).
 apply functional_extensionality; intro z. apply functional_extensionality. unfold mC,carte,s4. intros [| | |]; unfold EE,sw; rewrite ?t1,?t2,?c1,?c2,?r1,?r2,?r3,?r4,?r5,?r6,?r7,?r8,?opp_IZR; unfold Rdiv; ring. Qed.
Definition nY : nat := 136%nat.
Definition lY : list nat := [1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1]%nat.
Definition kY (i:nat) : nat := nth i lY 1%nat.
Definition posY (i:nat) : pos := nth i [pP0;pY1;pY2;pY3;pY4;pY5;pY6;pY7;pY8;pY9;pY10;pY11;pY12;pY13;pY14;pY15;pY16;pY17;pY18;pY19;pY20;pY21;pY22;pY23;pY24;pY25;pY26;pY27;pY28;pY29;pY30;pY31;pY32;pY33;pY34;pY35;pY36;pY37;pY38;pY39;pY40;pY41;pY42;pY43;pY44;pY45;pY46;pY47;pY48;pY49;pY50;pY51;pY52;pY53;pY54;pY55;pY56;pY57;pY58;pY59;pY60;pY61;pY62;pY63;pY64;pY65;pY66;pY67;pY68;pY69;pY70;pY71;pY72;pY73;pY74;pY75;pY76;pY77;pY78;pY79;pY80;pY81;pY82;pY83;pY84;pY85;pY86;pY87;pY88;pY89;pY90;pY91;pY92;pY93;pY94;pY95;pY96;pY97;pY98;pY99;pY100;pY101;pY102;pY103;pY104;pY105;pY106;pY107;pY108;pY109;pY110;pY111;pY112;pY113;pY114;pY115;pY116;pY117;pY118;pY119;pY120;pY121;pY122;pY123;pY124;pY125;pY126;pY127;pY128;pY129;pY130;pY131;pY132;pY133;pY134;pY135;pY136] pP0.
Lemma mY0 : mail (v_k vY0) pP0 pY1. Proof. fini versO okY0 vY0. Qed.
Lemma mY1 : mail (v_k vY1) pY1 pY2. Proof. fini versC okY1 vY1. Qed.
Lemma mY2 : mail (v_k vY2) pY2 pY3. Proof. fini versC okY2 vY2. Qed.
Lemma mY3 : mail (v_k vY3) pY3 pY4. Proof. fini versC okY3 vY3. Qed.
Lemma mY4 : mail (v_k vY4) pY4 pY5. Proof. fini versC okY4 vY4. Qed.
Lemma mY5 : mail (v_k vY5) pY5 pY6. Proof. fini versC okY5 vY5. Qed.
Lemma mY6 : mail (v_k vY6) pY6 pY7. Proof. fini versC okY6 vY6. Qed.
Lemma mY7 : mail (v_k vY7) pY7 pY8. Proof. fini versC okY7 vY7. Qed.
Lemma mY8 : mail (v_k vY8) pY8 pY9. Proof. fini versC okY8 vY8. Qed.
Lemma mY9 : mail (v_k vY9) pY9 pY10. Proof. fini versC okY9 vY9. Qed.
Lemma mY10 : mail (v_k vY10) pY10 pY11. Proof. fini versC okY10 vY10. Qed.
Lemma mY11 : mail (v_k vY11) pY11 pY12. Proof. fini versC okY11 vY11. Qed.
Lemma mY12 : mail (v_k vY12) pY12 pY13. Proof. fini versC okY12 vY12. Qed.
Lemma mY13 : mail (v_k vY13) pY13 pY14. Proof. fini versC okY13 vY13. Qed.
Lemma mY14 : mail (v_k vY14) pY14 pY15. Proof. fini versC okY14 vY14. Qed.
Lemma mY15 : mail (v_k vY15) pY15 pY16. Proof. fini versC okY15 vY15. Qed.
Lemma mY16 : mail (v_k vY16) pY16 pY17. Proof. fini versC okY16 vY16. Qed.
Lemma mY17 : mail (v_k vY17) pY17 pY18. Proof. fini versC okY17 vY17. Qed.
Lemma mY18 : mail (v_k vY18) pY18 pY19. Proof. fini versC okY18 vY18. Qed.
Lemma mY19 : mail (v_k vY19) pY19 pY20. Proof. fini versC okY19 vY19. Qed.
Lemma mY20 : mail (v_k vY20) pY20 pY21. Proof. fini versC okY20 vY20. Qed.
Lemma mY21 : mail (v_k vY21) pY21 pY22. Proof. fini versC okY21 vY21. Qed.
Lemma mY22 : mail (v_k vY22) pY22 pY23. Proof. fini versC okY22 vY22. Qed.
Lemma mY23 : mail (v_k vY23) pY23 pY24. Proof. fini versC okY23 vY23. Qed.
Lemma mY24 : mail (v_k vY24) pY24 pY25. Proof. fini versC okY24 vY24. Qed.
Lemma mY25 : mail (v_k vY25) pY25 pY26. Proof. fini versC okY25 vY25. Qed.
Lemma mY26 : mail (v_k vY26) pY26 pY27. Proof. fini versC okY26 vY26. Qed.
Lemma mY27 : mail (v_k vY27) pY27 pY28. Proof. fini versC okY27 vY27. Qed.
Lemma mY28 : mail (v_k vY28) pY28 pY29. Proof. fini versC okY28 vY28. Qed.
Lemma mY29 : mail (v_k vY29) pY29 pY30. Proof. fini versC okY29 vY29. Qed.
Lemma mY30 : mail (v_k vY30) pY30 pY31. Proof. fini versC okY30 vY30. Qed.
Lemma mY31 : mail (v_k vY31) pY31 pY32. Proof. fini versC okY31 vY31. Qed.
Lemma mY32 : mail (v_k vY32) pY32 pY33. Proof. fini versC okY32 vY32. Qed.
Lemma mY33 : mail (v_k vY33) pY33 pY34. Proof. fini versC okY33 vY33. Qed.
Lemma mY34 : mail (v_k vY34) pY34 pY35. Proof. fini versC okY34 vY34. Qed.
Lemma mY35 : mail (v_k vY35) pY35 pY36. Proof. fini versC okY35 vY35. Qed.
Lemma mY36 : mail (v_k vY36) pY36 pY37. Proof. fini versC okY36 vY36. Qed.
Lemma mY37 : mail (v_k vY37) pY37 pY38. Proof. fini versC okY37 vY37. Qed.
Lemma mY38 : mail (v_k vY38) pY38 pY39. Proof. fini versC okY38 vY38. Qed.
Lemma mY39 : mail (v_k vY39) pY39 pY40. Proof. fini versC okY39 vY39. Qed.
Lemma mY40 : mail (v_k vY40) pY40 pY41. Proof. fini versC okY40 vY40. Qed.
Lemma mY41 : mail (v_k vY41) pY41 pY42. Proof. fini versC okY41 vY41. Qed.
Lemma mY42 : mail (v_k vY42) pY42 pY43. Proof. fini versC okY42 vY42. Qed.
Lemma mY43 : mail (v_k vY43) pY43 pY44. Proof. fini versC okY43 vY43. Qed.
Lemma mY44 : mail (v_k vY44) pY44 pY45. Proof. fini versC okY44 vY44. Qed.
Lemma mY45 : mail (v_k vY45) pY45 pY46. Proof. fini versC okY45 vY45. Qed.
Lemma mY46 : mail (v_k vY46) pY46 pY47. Proof. fini versC okY46 vY46. Qed.
Lemma mY47 : mail (v_k vY47) pY47 pY48. Proof. fini versC okY47 vY47. Qed.
Lemma mY48 : mail (v_k vY48) pY48 pY49. Proof. fini versC okY48 vY48. Qed.
Lemma mY49 : mail (v_k vY49) pY49 pY50. Proof. fini versC okY49 vY49. Qed.
Lemma mY50 : mail (v_k vY50) pY50 pY51. Proof. fini versC okY50 vY50. Qed.
Lemma mY51 : mail (v_k vY51) pY51 pY52. Proof. fini versC okY51 vY51. Qed.
Lemma mY52 : mail (v_k vY52) pY52 pY53. Proof. fini versC okY52 vY52. Qed.
Lemma mY53 : mail (v_k vY53) pY53 pY54. Proof. fini versC okY53 vY53. Qed.
Lemma mY54 : mail (v_k vY54) pY54 pY55. Proof. fini versC okY54 vY54. Qed.
Lemma mY55 : mail (v_k vY55) pY55 pY56. Proof. fini versC okY55 vY55. Qed.
Lemma mY56 : mail (v_k vY56) pY56 pY57. Proof. fini versC okY56 vY56. Qed.
Lemma mY57 : mail (v_k vY57) pY57 pY58. Proof. fini versC okY57 vY57. Qed.
Lemma mY58 : mail (v_k vY58) pY58 pY59. Proof. fini versC okY58 vY58. Qed.
Lemma mY59 : mail (v_k vY59) pY59 pY60. Proof. fini versC okY59 vY59. Qed.
Lemma mY60 : mail (v_k vY60) pY60 pY61. Proof. fini versC okY60 vY60. Qed.
Lemma mY61 : mail (v_k vY61) pY61 pY62. Proof. fini versC okY61 vY61. Qed.
Lemma mY62 : mail (v_k vY62) pY62 pY63. Proof. fini versC okY62 vY62. Qed.
Lemma mY63 : mail (v_k vY63) pY63 pY64. Proof. fini versC okY63 vY63. Qed.
Lemma mY64 : mail (v_k vY64) pY64 pY65. Proof. fini versC okY64 vY64. Qed.
Lemma mY65 : mail (v_k vY65) pY65 pY66. Proof. fini versC okY65 vY65. Qed.
Lemma mY66 : mail (v_k vY66) pY66 pY67. Proof. fini versC okY66 vY66. Qed.
Lemma mY67 : mail (v_k vY67) pY67 pY68. Proof. fini versC okY67 vY67. Qed.
Lemma mY68 : mail (v_k vY68) pY68 pY69. Proof. fini versC okY68 vY68. Qed.
Lemma mY69 : mail (v_k vY69) pY69 pY70. Proof. fini versC okY69 vY69. Qed.
Lemma mY70 : mail (v_k vY70) pY70 pY71. Proof. fini versC okY70 vY70. Qed.
Lemma mY71 : mail (v_k vY71) pY71 pY72. Proof. fini versC okY71 vY71. Qed.
Lemma mY72 : mail (v_k vY72) pY72 pY73. Proof. fini versC okY72 vY72. Qed.
Lemma mY73 : mail (v_k vY73) pY73 pY74. Proof. fini versC okY73 vY73. Qed.
Lemma mY74 : mail (v_k vY74) pY74 pY75. Proof. fini versC okY74 vY74. Qed.
Lemma mY75 : mail (v_k vY75) pY75 pY76. Proof. fini versC okY75 vY75. Qed.
Lemma mY76 : mail (v_k vY76) pY76 pY77. Proof. fini versC okY76 vY76. Qed.
Lemma mY77 : mail (v_k vY77) pY77 pY78. Proof. fini versC okY77 vY77. Qed.
Lemma mY78 : mail (v_k vY78) pY78 pY79. Proof. fini versC okY78 vY78. Qed.
Lemma mY79 : mail (v_k vY79) pY79 pY80. Proof. fini versC okY79 vY79. Qed.
Lemma mY80 : mail (v_k vY80) pY80 pY81. Proof. fini versC okY80 vY80. Qed.
Lemma mY81 : mail (v_k vY81) pY81 pY82. Proof. fini versC okY81 vY81. Qed.
Lemma mY82 : mail (v_k vY82) pY82 pY83. Proof. fini versC okY82 vY82. Qed.
Lemma mY83 : mail (v_k vY83) pY83 pY84. Proof. fini versC okY83 vY83. Qed.
Lemma mY84 : mail (v_k vY84) pY84 pY85. Proof. fini versC okY84 vY84. Qed.
Lemma mY85 : mail (v_k vY85) pY85 pY86. Proof. fini versC okY85 vY85. Qed.
Lemma mY86 : mail (v_k vY86) pY86 pY87. Proof. fini versC okY86 vY86. Qed.
Lemma mY87 : mail (v_k vY87) pY87 pY88. Proof. fini versC okY87 vY87. Qed.
Lemma mY88 : mail (v_k vY88) pY88 pY89. Proof. fini versC okY88 vY88. Qed.
Lemma mY89 : mail (v_k vY89) pY89 pY90. Proof. fini versC okY89 vY89. Qed.
Lemma mY90 : mail (v_k vY90) pY90 pY91. Proof. fini versC okY90 vY90. Qed.
Lemma mY91 : mail (v_k vY91) pY91 pY92. Proof. fini versC okY91 vY91. Qed.
Lemma mY92 : mail (v_k vY92) pY92 pY93. Proof. fini versC okY92 vY92. Qed.
Lemma mY93 : mail (v_k vY93) pY93 pY94. Proof. fini versC okY93 vY93. Qed.
Lemma mY94 : mail (v_k vY94) pY94 pY95. Proof. fini versC okY94 vY94. Qed.
Lemma mY95 : mail (v_k vY95) pY95 pY96. Proof. fini versC okY95 vY95. Qed.
Lemma mY96 : mail (v_k vY96) pY96 pY97. Proof. fini versC okY96 vY96. Qed.
Lemma mY97 : mail (v_k vY97) pY97 pY98. Proof. fini versC okY97 vY97. Qed.
Lemma mY98 : mail (v_k vY98) pY98 pY99. Proof. fini versC okY98 vY98. Qed.
Lemma mY99 : mail (v_k vY99) pY99 pY100. Proof. fini versC okY99 vY99. Qed.
Lemma mY100 : mail (v_k vY100) pY100 pY101. Proof. fini versC okY100 vY100. Qed.
Lemma mY101 : mail (v_k vY101) pY101 pY102. Proof. fini versC okY101 vY101. Qed.
Lemma mY102 : mail (v_k vY102) pY102 pY103. Proof. fini versC okY102 vY102. Qed.
Lemma mY103 : mail (v_k vY103) pY103 pY104. Proof. fini versC okY103 vY103. Qed.
Lemma mY104 : mail (v_k vY104) pY104 pY105. Proof. fini versC okY104 vY104. Qed.
Lemma mY105 : mail (v_k vY105) pY105 pY106. Proof. fini versC okY105 vY105. Qed.
Lemma mY106 : mail (v_k vY106) pY106 pY107. Proof. fini versC okY106 vY106. Qed.
Lemma mY107 : mail (v_k vY107) pY107 pY108. Proof. fini versC okY107 vY107. Qed.
Lemma mY108 : mail (v_k vY108) pY108 pY109. Proof. fini versC okY108 vY108. Qed.
Lemma mY109 : mail (v_k vY109) pY109 pY110. Proof. fini versC okY109 vY109. Qed.
Lemma mY110 : mail (v_k vY110) pY110 pY111. Proof. fini versC okY110 vY110. Qed.
Lemma mY111 : mail (v_k vY111) pY111 pY112. Proof. fini versC okY111 vY111. Qed.
Lemma mY112 : mail (v_k vY112) pY112 pY113. Proof. fini versC okY112 vY112. Qed.
Lemma mY113 : mail (v_k vY113) pY113 pY114. Proof. fini versC okY113 vY113. Qed.
Lemma mY114 : mail (v_k vY114) pY114 pY115. Proof. fini versC okY114 vY114. Qed.
Lemma mY115 : mail (v_k vY115) pY115 pY116. Proof. fini versC okY115 vY115. Qed.
Lemma mY116 : mail (v_k vY116) pY116 pY117. Proof. fini versC okY116 vY116. Qed.
Lemma mY117 : mail (v_k vY117) pY117 pY118. Proof. fini versC okY117 vY117. Qed.
Lemma mY118 : mail (v_k vY118) pY118 pY119. Proof. fini versC okY118 vY118. Qed.
Lemma mY119 : mail (v_k vY119) pY119 pY120. Proof. fini versC okY119 vY119. Qed.
Lemma mY120 : mail (v_k vY120) pY120 pY121. Proof. fini versC okY120 vY120. Qed.
Lemma mY121 : mail (v_k vY121) pY121 pY122. Proof. fini versC okY121 vY121. Qed.
Lemma mY122 : mail (v_k vY122) pY122 pY123. Proof. fini versC okY122 vY122. Qed.
Lemma mY123 : mail (v_k vY123) pY123 pY124. Proof. fini versC okY123 vY123. Qed.
Lemma mY124 : mail (v_k vY124) pY124 pY125. Proof. fini versC okY124 vY124. Qed.
Lemma mY125 : mail (v_k vY125) pY125 pY126. Proof. fini versC okY125 vY125. Qed.
Lemma mY126 : mail (v_k vY126) pY126 pY127. Proof. fini versC okY126 vY126. Qed.
Lemma mY127 : mail (v_k vY127) pY127 pY128. Proof. fini versC okY127 vY127. Qed.
Lemma mY128 : mail (v_k vY128) pY128 pY129. Proof. fini versC okY128 vY128. Qed.
Lemma mY129 : mail (v_k vY129) pY129 pY130. Proof. fini versC okY129 vY129. Qed.
Lemma mY130 : mail (v_k vY130) pY130 pY131. Proof. fini versC okY130 vY130. Qed.
Lemma mY131 : mail (v_k vY131) pY131 pY132. Proof. fini versC okY131 vY131. Qed.
Lemma mY132 : mail (v_k vY132) pY132 pY133. Proof. fini versC okY132 vY132. Qed.
Lemma mY133 : mail (v_k vY133) pY133 pY134. Proof. fini versC okY133 vY133. Qed.
Lemma mY134 : mail (v_k vY134) pY134 pY135. Proof. fini versG okY134 vY134. Qed.
Lemma mY135 : mail (v_k vY135) pY135 pY136. Proof. fini versG okY135 vY135. Qed.
Lemma mY i : (i<nY)%nat -> mail (kY i) (posY i) (posY (S i)).
Proof. intro H. unfold nY in H. destruct i as [|i]; [exact mY0|]. destruct i as [|i]; [exact mY1|]. destruct i as [|i]; [exact mY2|]. destruct i as [|i]; [exact mY3|]. destruct i as [|i]; [exact mY4|]. destruct i as [|i]; [exact mY5|]. destruct i as [|i]; [exact mY6|]. destruct i as [|i]; [exact mY7|]. destruct i as [|i]; [exact mY8|]. destruct i as [|i]; [exact mY9|]. destruct i as [|i]; [exact mY10|]. destruct i as [|i]; [exact mY11|]. destruct i as [|i]; [exact mY12|]. destruct i as [|i]; [exact mY13|]. destruct i as [|i]; [exact mY14|]. destruct i as [|i]; [exact mY15|]. destruct i as [|i]; [exact mY16|]. destruct i as [|i]; [exact mY17|]. destruct i as [|i]; [exact mY18|]. destruct i as [|i]; [exact mY19|]. destruct i as [|i]; [exact mY20|]. destruct i as [|i]; [exact mY21|]. destruct i as [|i]; [exact mY22|]. destruct i as [|i]; [exact mY23|]. destruct i as [|i]; [exact mY24|]. destruct i as [|i]; [exact mY25|]. destruct i as [|i]; [exact mY26|]. destruct i as [|i]; [exact mY27|]. destruct i as [|i]; [exact mY28|]. destruct i as [|i]; [exact mY29|]. destruct i as [|i]; [exact mY30|]. destruct i as [|i]; [exact mY31|]. destruct i as [|i]; [exact mY32|]. destruct i as [|i]; [exact mY33|]. destruct i as [|i]; [exact mY34|]. destruct i as [|i]; [exact mY35|]. destruct i as [|i]; [exact mY36|]. destruct i as [|i]; [exact mY37|]. destruct i as [|i]; [exact mY38|]. destruct i as [|i]; [exact mY39|]. destruct i as [|i]; [exact mY40|]. destruct i as [|i]; [exact mY41|]. destruct i as [|i]; [exact mY42|]. destruct i as [|i]; [exact mY43|]. destruct i as [|i]; [exact mY44|]. destruct i as [|i]; [exact mY45|]. destruct i as [|i]; [exact mY46|]. destruct i as [|i]; [exact mY47|]. destruct i as [|i]; [exact mY48|]. destruct i as [|i]; [exact mY49|]. destruct i as [|i]; [exact mY50|]. destruct i as [|i]; [exact mY51|]. destruct i as [|i]; [exact mY52|]. destruct i as [|i]; [exact mY53|]. destruct i as [|i]; [exact mY54|]. destruct i as [|i]; [exact mY55|]. destruct i as [|i]; [exact mY56|]. destruct i as [|i]; [exact mY57|]. destruct i as [|i]; [exact mY58|]. destruct i as [|i]; [exact mY59|]. destruct i as [|i]; [exact mY60|]. destruct i as [|i]; [exact mY61|]. destruct i as [|i]; [exact mY62|]. destruct i as [|i]; [exact mY63|]. destruct i as [|i]; [exact mY64|]. destruct i as [|i]; [exact mY65|]. destruct i as [|i]; [exact mY66|]. destruct i as [|i]; [exact mY67|]. destruct i as [|i]; [exact mY68|]. destruct i as [|i]; [exact mY69|]. destruct i as [|i]; [exact mY70|]. destruct i as [|i]; [exact mY71|]. destruct i as [|i]; [exact mY72|]. destruct i as [|i]; [exact mY73|]. destruct i as [|i]; [exact mY74|]. destruct i as [|i]; [exact mY75|]. destruct i as [|i]; [exact mY76|]. destruct i as [|i]; [exact mY77|]. destruct i as [|i]; [exact mY78|]. destruct i as [|i]; [exact mY79|]. destruct i as [|i]; [exact mY80|]. destruct i as [|i]; [exact mY81|]. destruct i as [|i]; [exact mY82|]. destruct i as [|i]; [exact mY83|]. destruct i as [|i]; [exact mY84|]. destruct i as [|i]; [exact mY85|]. destruct i as [|i]; [exact mY86|]. destruct i as [|i]; [exact mY87|]. destruct i as [|i]; [exact mY88|]. destruct i as [|i]; [exact mY89|]. destruct i as [|i]; [exact mY90|]. destruct i as [|i]; [exact mY91|]. destruct i as [|i]; [exact mY92|]. destruct i as [|i]; [exact mY93|]. destruct i as [|i]; [exact mY94|]. destruct i as [|i]; [exact mY95|]. destruct i as [|i]; [exact mY96|]. destruct i as [|i]; [exact mY97|]. destruct i as [|i]; [exact mY98|]. destruct i as [|i]; [exact mY99|]. destruct i as [|i]; [exact mY100|]. destruct i as [|i]; [exact mY101|]. destruct i as [|i]; [exact mY102|]. destruct i as [|i]; [exact mY103|]. destruct i as [|i]; [exact mY104|]. destruct i as [|i]; [exact mY105|]. destruct i as [|i]; [exact mY106|]. destruct i as [|i]; [exact mY107|]. destruct i as [|i]; [exact mY108|]. destruct i as [|i]; [exact mY109|]. destruct i as [|i]; [exact mY110|]. destruct i as [|i]; [exact mY111|]. destruct i as [|i]; [exact mY112|]. destruct i as [|i]; [exact mY113|]. destruct i as [|i]; [exact mY114|]. destruct i as [|i]; [exact mY115|]. destruct i as [|i]; [exact mY116|]. destruct i as [|i]; [exact mY117|]. destruct i as [|i]; [exact mY118|]. destruct i as [|i]; [exact mY119|]. destruct i as [|i]; [exact mY120|]. destruct i as [|i]; [exact mY121|]. destruct i as [|i]; [exact mY122|]. destruct i as [|i]; [exact mY123|]. destruct i as [|i]; [exact mY124|]. destruct i as [|i]; [exact mY125|]. destruct i as [|i]; [exact mY126|]. destruct i as [|i]; [exact mY127|]. destruct i as [|i]; [exact mY128|]. destruct i as [|i]; [exact mY129|]. destruct i as [|i]; [exact mY130|]. destruct i as [|i]; [exact mY131|]. destruct i as [|i]; [exact mY132|]. destruct i as [|i]; [exact mY133|]. destruct i as [|i]; [exact mY134|]. destruct i as [|i]; [exact mY135|]. exfalso; lia. Qed.
Definition cY (i:nat) := carte P_ (posY i).
Lemma SY : mC (cY nY) = cY nY. Proof. exact (symE_ok P_ pY136 ltac:(vm_compute; reflexivity)). Qed.
Theorem atlasY : exists (N:nat->v4->v4->R->i5->R) (T:nat->R->R), forall i, (i<nY)%nat -> maillon tm9 (kY i) (cY i) (cY (S i)) (N i) (T i).
Proof. pose (x0 := ((fun _ _ _ _ => 0),(fun _ => 0)) : (v4->v4->R->i5->R)*(R->R)). destruct (choix_fini _ x0 (fun i x => maillon tm9 (kY i) (cY i) (cY (S i)) (fst x) (snd x)) nY) as [f F]. { intros i Hi. destruct (mY i Hi) as [x [Hx _]]. exists x. exact Hx. } exists (fun i => fst (f i)),(fun i => snd (f i)). exact F. Qed.
Definition nZ : nat := 137%nat.
Definition lZ : list nat := [1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;1]%nat.
Definition kZ (i:nat) : nat := nth i lZ 1%nat.
Definition posZ (i:nat) : pos := nth i [pP0;pZ1;pZ2;pZ3;pZ4;pZ5;pZ6;pZ7;pZ8;pZ9;pZ10;pZ11;pZ12;pZ13;pZ14;pZ15;pZ16;pZ17;pZ18;pZ19;pZ20;pZ21;pZ22;pZ23;pZ24;pZ25;pZ26;pZ27;pZ28;pZ29;pZ30;pZ31;pZ32;pZ33;pZ34;pZ35;pZ36;pZ37;pZ38;pZ39;pZ40;pZ41;pZ42;pZ43;pZ44;pZ45;pZ46;pZ47;pZ48;pZ49;pZ50;pZ51;pZ52;pZ53;pZ54;pZ55;pZ56;pZ57;pZ58;pZ59;pZ60;pZ61;pZ62;pZ63;pZ64;pZ65;pZ66;pZ67;pZ68;pZ69;pZ70;pZ71;pZ72;pZ73;pZ74;pZ75;pZ76;pZ77;pZ78;pZ79;pZ80;pZ81;pZ82;pZ83;pZ84;pZ85;pZ86;pZ87;pZ88;pZ89;pZ90;pZ91;pZ92;pZ93;pZ94;pZ95;pZ96;pZ97;pZ98;pZ99;pZ100;pZ101;pZ102;pZ103;pZ104;pZ105;pZ106;pZ107;pZ108;pZ109;pZ110;pZ111;pZ112;pZ113;pZ114;pZ115;pZ116;pZ117;pZ118;pZ119;pZ120;pZ121;pZ122;pZ123;pZ124;pZ125;pZ126;pZ127;pZ128;pZ129;pZ130;pZ131;pZ132;pZ133;pZ134;pZ135;pZ136;pZ137] pP0.
Lemma mZ0 : mail (v_k vZ0) pP0 pZ1. Proof. fini versO okZ0 vZ0. Qed.
Lemma mZ1 : mail (v_k vZ1) pZ1 pZ2. Proof. fini versC okZ1 vZ1. Qed.
Lemma mZ2 : mail (v_k vZ2) pZ2 pZ3. Proof. fini versC okZ2 vZ2. Qed.
Lemma mZ3 : mail (v_k vZ3) pZ3 pZ4. Proof. fini versC okZ3 vZ3. Qed.
Lemma mZ4 : mail (v_k vZ4) pZ4 pZ5. Proof. fini versC okZ4 vZ4. Qed.
Lemma mZ5 : mail (v_k vZ5) pZ5 pZ6. Proof. fini versC okZ5 vZ5. Qed.
Lemma mZ6 : mail (v_k vZ6) pZ6 pZ7. Proof. fini versC okZ6 vZ6. Qed.
Lemma mZ7 : mail (v_k vZ7) pZ7 pZ8. Proof. fini versC okZ7 vZ7. Qed.
Lemma mZ8 : mail (v_k vZ8) pZ8 pZ9. Proof. fini versC okZ8 vZ8. Qed.
Lemma mZ9 : mail (v_k vZ9) pZ9 pZ10. Proof. fini versC okZ9 vZ9. Qed.
Lemma mZ10 : mail (v_k vZ10) pZ10 pZ11. Proof. fini versC okZ10 vZ10. Qed.
Lemma mZ11 : mail (v_k vZ11) pZ11 pZ12. Proof. fini versC okZ11 vZ11. Qed.
Lemma mZ12 : mail (v_k vZ12) pZ12 pZ13. Proof. fini versC okZ12 vZ12. Qed.
Lemma mZ13 : mail (v_k vZ13) pZ13 pZ14. Proof. fini versC okZ13 vZ13. Qed.
Lemma mZ14 : mail (v_k vZ14) pZ14 pZ15. Proof. fini versC okZ14 vZ14. Qed.
Lemma mZ15 : mail (v_k vZ15) pZ15 pZ16. Proof. fini versC okZ15 vZ15. Qed.
Lemma mZ16 : mail (v_k vZ16) pZ16 pZ17. Proof. fini versC okZ16 vZ16. Qed.
Lemma mZ17 : mail (v_k vZ17) pZ17 pZ18. Proof. fini versC okZ17 vZ17. Qed.
Lemma mZ18 : mail (v_k vZ18) pZ18 pZ19. Proof. fini versC okZ18 vZ18. Qed.
Lemma mZ19 : mail (v_k vZ19) pZ19 pZ20. Proof. fini versC okZ19 vZ19. Qed.
Lemma mZ20 : mail (v_k vZ20) pZ20 pZ21. Proof. fini versC okZ20 vZ20. Qed.
Lemma mZ21 : mail (v_k vZ21) pZ21 pZ22. Proof. fini versC okZ21 vZ21. Qed.
Lemma mZ22 : mail (v_k vZ22) pZ22 pZ23. Proof. fini versC okZ22 vZ22. Qed.
Lemma mZ23 : mail (v_k vZ23) pZ23 pZ24. Proof. fini versC okZ23 vZ23. Qed.
Lemma mZ24 : mail (v_k vZ24) pZ24 pZ25. Proof. fini versC okZ24 vZ24. Qed.
Lemma mZ25 : mail (v_k vZ25) pZ25 pZ26. Proof. fini versC okZ25 vZ25. Qed.
Lemma mZ26 : mail (v_k vZ26) pZ26 pZ27. Proof. fini versC okZ26 vZ26. Qed.
Lemma mZ27 : mail (v_k vZ27) pZ27 pZ28. Proof. fini versC okZ27 vZ27. Qed.
Lemma mZ28 : mail (v_k vZ28) pZ28 pZ29. Proof. fini versC okZ28 vZ28. Qed.
Lemma mZ29 : mail (v_k vZ29) pZ29 pZ30. Proof. fini versC okZ29 vZ29. Qed.
Lemma mZ30 : mail (v_k vZ30) pZ30 pZ31. Proof. fini versC okZ30 vZ30. Qed.
Lemma mZ31 : mail (v_k vZ31) pZ31 pZ32. Proof. fini versC okZ31 vZ31. Qed.
Lemma mZ32 : mail (v_k vZ32) pZ32 pZ33. Proof. fini versC okZ32 vZ32. Qed.
Lemma mZ33 : mail (v_k vZ33) pZ33 pZ34. Proof. fini versC okZ33 vZ33. Qed.
Lemma mZ34 : mail (v_k vZ34) pZ34 pZ35. Proof. fini versC okZ34 vZ34. Qed.
Lemma mZ35 : mail (v_k vZ35) pZ35 pZ36. Proof. fini versC okZ35 vZ35. Qed.
Lemma mZ36 : mail (v_k vZ36) pZ36 pZ37. Proof. fini versC okZ36 vZ36. Qed.
Lemma mZ37 : mail (v_k vZ37) pZ37 pZ38. Proof. fini versC okZ37 vZ37. Qed.
Lemma mZ38 : mail (v_k vZ38) pZ38 pZ39. Proof. fini versC okZ38 vZ38. Qed.
Lemma mZ39 : mail (v_k vZ39) pZ39 pZ40. Proof. fini versC okZ39 vZ39. Qed.
Lemma mZ40 : mail (v_k vZ40) pZ40 pZ41. Proof. fini versC okZ40 vZ40. Qed.
Lemma mZ41 : mail (v_k vZ41) pZ41 pZ42. Proof. fini versC okZ41 vZ41. Qed.
Lemma mZ42 : mail (v_k vZ42) pZ42 pZ43. Proof. fini versC okZ42 vZ42. Qed.
Lemma mZ43 : mail (v_k vZ43) pZ43 pZ44. Proof. fini versC okZ43 vZ43. Qed.
Lemma mZ44 : mail (v_k vZ44) pZ44 pZ45. Proof. fini versC okZ44 vZ44. Qed.
Lemma mZ45 : mail (v_k vZ45) pZ45 pZ46. Proof. fini versC okZ45 vZ45. Qed.
Lemma mZ46 : mail (v_k vZ46) pZ46 pZ47. Proof. fini versC okZ46 vZ46. Qed.
Lemma mZ47 : mail (v_k vZ47) pZ47 pZ48. Proof. fini versC okZ47 vZ47. Qed.
Lemma mZ48 : mail (v_k vZ48) pZ48 pZ49. Proof. fini versC okZ48 vZ48. Qed.
Lemma mZ49 : mail (v_k vZ49) pZ49 pZ50. Proof. fini versC okZ49 vZ49. Qed.
Lemma mZ50 : mail (v_k vZ50) pZ50 pZ51. Proof. fini versC okZ50 vZ50. Qed.
Lemma mZ51 : mail (v_k vZ51) pZ51 pZ52. Proof. fini versC okZ51 vZ51. Qed.
Lemma mZ52 : mail (v_k vZ52) pZ52 pZ53. Proof. fini versC okZ52 vZ52. Qed.
Lemma mZ53 : mail (v_k vZ53) pZ53 pZ54. Proof. fini versC okZ53 vZ53. Qed.
Lemma mZ54 : mail (v_k vZ54) pZ54 pZ55. Proof. fini versC okZ54 vZ54. Qed.
Lemma mZ55 : mail (v_k vZ55) pZ55 pZ56. Proof. fini versC okZ55 vZ55. Qed.
Lemma mZ56 : mail (v_k vZ56) pZ56 pZ57. Proof. fini versC okZ56 vZ56. Qed.
Lemma mZ57 : mail (v_k vZ57) pZ57 pZ58. Proof. fini versC okZ57 vZ57. Qed.
Lemma mZ58 : mail (v_k vZ58) pZ58 pZ59. Proof. fini versC okZ58 vZ58. Qed.
Lemma mZ59 : mail (v_k vZ59) pZ59 pZ60. Proof. fini versC okZ59 vZ59. Qed.
Lemma mZ60 : mail (v_k vZ60) pZ60 pZ61. Proof. fini versC okZ60 vZ60. Qed.
Lemma mZ61 : mail (v_k vZ61) pZ61 pZ62. Proof. fini versC okZ61 vZ61. Qed.
Lemma mZ62 : mail (v_k vZ62) pZ62 pZ63. Proof. fini versC okZ62 vZ62. Qed.
Lemma mZ63 : mail (v_k vZ63) pZ63 pZ64. Proof. fini versC okZ63 vZ63. Qed.
Lemma mZ64 : mail (v_k vZ64) pZ64 pZ65. Proof. fini versC okZ64 vZ64. Qed.
Lemma mZ65 : mail (v_k vZ65) pZ65 pZ66. Proof. fini versC okZ65 vZ65. Qed.
Lemma mZ66 : mail (v_k vZ66) pZ66 pZ67. Proof. fini versC okZ66 vZ66. Qed.
Lemma mZ67 : mail (v_k vZ67) pZ67 pZ68. Proof. fini versC okZ67 vZ67. Qed.
Lemma mZ68 : mail (v_k vZ68) pZ68 pZ69. Proof. fini versC okZ68 vZ68. Qed.
Lemma mZ69 : mail (v_k vZ69) pZ69 pZ70. Proof. fini versC okZ69 vZ69. Qed.
Lemma mZ70 : mail (v_k vZ70) pZ70 pZ71. Proof. fini versC okZ70 vZ70. Qed.
Lemma mZ71 : mail (v_k vZ71) pZ71 pZ72. Proof. fini versC okZ71 vZ71. Qed.
Lemma mZ72 : mail (v_k vZ72) pZ72 pZ73. Proof. fini versC okZ72 vZ72. Qed.
Lemma mZ73 : mail (v_k vZ73) pZ73 pZ74. Proof. fini versC okZ73 vZ73. Qed.
Lemma mZ74 : mail (v_k vZ74) pZ74 pZ75. Proof. fini versC okZ74 vZ74. Qed.
Lemma mZ75 : mail (v_k vZ75) pZ75 pZ76. Proof. fini versC okZ75 vZ75. Qed.
Lemma mZ76 : mail (v_k vZ76) pZ76 pZ77. Proof. fini versC okZ76 vZ76. Qed.
Lemma mZ77 : mail (v_k vZ77) pZ77 pZ78. Proof. fini versC okZ77 vZ77. Qed.
Lemma mZ78 : mail (v_k vZ78) pZ78 pZ79. Proof. fini versC okZ78 vZ78. Qed.
Lemma mZ79 : mail (v_k vZ79) pZ79 pZ80. Proof. fini versC okZ79 vZ79. Qed.
Lemma mZ80 : mail (v_k vZ80) pZ80 pZ81. Proof. fini versC okZ80 vZ80. Qed.
Lemma mZ81 : mail (v_k vZ81) pZ81 pZ82. Proof. fini versC okZ81 vZ81. Qed.
Lemma mZ82 : mail (v_k vZ82) pZ82 pZ83. Proof. fini versC okZ82 vZ82. Qed.
Lemma mZ83 : mail (v_k vZ83) pZ83 pZ84. Proof. fini versC okZ83 vZ83. Qed.
Lemma mZ84 : mail (v_k vZ84) pZ84 pZ85. Proof. fini versC okZ84 vZ84. Qed.
Lemma mZ85 : mail (v_k vZ85) pZ85 pZ86. Proof. fini versC okZ85 vZ85. Qed.
Lemma mZ86 : mail (v_k vZ86) pZ86 pZ87. Proof. fini versC okZ86 vZ86. Qed.
Lemma mZ87 : mail (v_k vZ87) pZ87 pZ88. Proof. fini versC okZ87 vZ87. Qed.
Lemma mZ88 : mail (v_k vZ88) pZ88 pZ89. Proof. fini versC okZ88 vZ88. Qed.
Lemma mZ89 : mail (v_k vZ89) pZ89 pZ90. Proof. fini versC okZ89 vZ89. Qed.
Lemma mZ90 : mail (v_k vZ90) pZ90 pZ91. Proof. fini versC okZ90 vZ90. Qed.
Lemma mZ91 : mail (v_k vZ91) pZ91 pZ92. Proof. fini versC okZ91 vZ91. Qed.
Lemma mZ92 : mail (v_k vZ92) pZ92 pZ93. Proof. fini versC okZ92 vZ92. Qed.
Lemma mZ93 : mail (v_k vZ93) pZ93 pZ94. Proof. fini versC okZ93 vZ93. Qed.
Lemma mZ94 : mail (v_k vZ94) pZ94 pZ95. Proof. fini versC okZ94 vZ94. Qed.
Lemma mZ95 : mail (v_k vZ95) pZ95 pZ96. Proof. fini versC okZ95 vZ95. Qed.
Lemma mZ96 : mail (v_k vZ96) pZ96 pZ97. Proof. fini versC okZ96 vZ96. Qed.
Lemma mZ97 : mail (v_k vZ97) pZ97 pZ98. Proof. fini versC okZ97 vZ97. Qed.
Lemma mZ98 : mail (v_k vZ98) pZ98 pZ99. Proof. fini versC okZ98 vZ98. Qed.
Lemma mZ99 : mail (v_k vZ99) pZ99 pZ100. Proof. fini versC okZ99 vZ99. Qed.
Lemma mZ100 : mail (v_k vZ100) pZ100 pZ101. Proof. fini versC okZ100 vZ100. Qed.
Lemma mZ101 : mail (v_k vZ101) pZ101 pZ102. Proof. fini versC okZ101 vZ101. Qed.
Lemma mZ102 : mail (v_k vZ102) pZ102 pZ103. Proof. fini versC okZ102 vZ102. Qed.
Lemma mZ103 : mail (v_k vZ103) pZ103 pZ104. Proof. fini versC okZ103 vZ103. Qed.
Lemma mZ104 : mail (v_k vZ104) pZ104 pZ105. Proof. fini versC okZ104 vZ104. Qed.
Lemma mZ105 : mail (v_k vZ105) pZ105 pZ106. Proof. fini versC okZ105 vZ105. Qed.
Lemma mZ106 : mail (v_k vZ106) pZ106 pZ107. Proof. fini versC okZ106 vZ106. Qed.
Lemma mZ107 : mail (v_k vZ107) pZ107 pZ108. Proof. fini versC okZ107 vZ107. Qed.
Lemma mZ108 : mail (v_k vZ108) pZ108 pZ109. Proof. fini versC okZ108 vZ108. Qed.
Lemma mZ109 : mail (v_k vZ109) pZ109 pZ110. Proof. fini versC okZ109 vZ109. Qed.
Lemma mZ110 : mail (v_k vZ110) pZ110 pZ111. Proof. fini versC okZ110 vZ110. Qed.
Lemma mZ111 : mail (v_k vZ111) pZ111 pZ112. Proof. fini versC okZ111 vZ111. Qed.
Lemma mZ112 : mail (v_k vZ112) pZ112 pZ113. Proof. fini versC okZ112 vZ112. Qed.
Lemma mZ113 : mail (v_k vZ113) pZ113 pZ114. Proof. fini versC okZ113 vZ113. Qed.
Lemma mZ114 : mail (v_k vZ114) pZ114 pZ115. Proof. fini versC okZ114 vZ114. Qed.
Lemma mZ115 : mail (v_k vZ115) pZ115 pZ116. Proof. fini versC okZ115 vZ115. Qed.
Lemma mZ116 : mail (v_k vZ116) pZ116 pZ117. Proof. fini versC okZ116 vZ116. Qed.
Lemma mZ117 : mail (v_k vZ117) pZ117 pZ118. Proof. fini versC okZ117 vZ117. Qed.
Lemma mZ118 : mail (v_k vZ118) pZ118 pZ119. Proof. fini versC okZ118 vZ118. Qed.
Lemma mZ119 : mail (v_k vZ119) pZ119 pZ120. Proof. fini versC okZ119 vZ119. Qed.
Lemma mZ120 : mail (v_k vZ120) pZ120 pZ121. Proof. fini versC okZ120 vZ120. Qed.
Lemma mZ121 : mail (v_k vZ121) pZ121 pZ122. Proof. fini versC okZ121 vZ121. Qed.
Lemma mZ122 : mail (v_k vZ122) pZ122 pZ123. Proof. fini versC okZ122 vZ122. Qed.
Lemma mZ123 : mail (v_k vZ123) pZ123 pZ124. Proof. fini versC okZ123 vZ123. Qed.
Lemma mZ124 : mail (v_k vZ124) pZ124 pZ125. Proof. fini versC okZ124 vZ124. Qed.
Lemma mZ125 : mail (v_k vZ125) pZ125 pZ126. Proof. fini versC okZ125 vZ125. Qed.
Lemma mZ126 : mail (v_k vZ126) pZ126 pZ127. Proof. fini versC okZ126 vZ126. Qed.
Lemma mZ127 : mail (v_k vZ127) pZ127 pZ128. Proof. fini versC okZ127 vZ127. Qed.
Lemma mZ128 : mail (v_k vZ128) pZ128 pZ129. Proof. fini versC okZ128 vZ128. Qed.
Lemma mZ129 : mail (v_k vZ129) pZ129 pZ130. Proof. fini versC okZ129 vZ129. Qed.
Lemma mZ130 : mail (v_k vZ130) pZ130 pZ131. Proof. fini versC okZ130 vZ130. Qed.
Lemma mZ131 : mail (v_k vZ131) pZ131 pZ132. Proof. fini versC okZ131 vZ131. Qed.
Lemma mZ132 : mail (v_k vZ132) pZ132 pZ133. Proof. fini versC okZ132 vZ132. Qed.
Lemma mZ133 : mail (v_k vZ133) pZ133 pZ134. Proof. fini versC okZ133 vZ133. Qed.
Lemma mZ134 : mail (v_k vZ134) pZ134 pZ135. Proof. fini versC okZ134 vZ134. Qed.
Lemma mZ135 : mail (v_k vZ135) pZ135 pZ136. Proof. fini versG okZ135 vZ135. Qed.
Lemma mZ136 : mail (v_k vZ136) pZ136 pZ137. Proof. fini versG okZ136 vZ136. Qed.
Lemma mZ i : (i<nZ)%nat -> mail (kZ i) (posZ i) (posZ (S i)).
Proof. intro H. unfold nZ in H. destruct i as [|i]; [exact mZ0|]. destruct i as [|i]; [exact mZ1|]. destruct i as [|i]; [exact mZ2|]. destruct i as [|i]; [exact mZ3|]. destruct i as [|i]; [exact mZ4|]. destruct i as [|i]; [exact mZ5|]. destruct i as [|i]; [exact mZ6|]. destruct i as [|i]; [exact mZ7|]. destruct i as [|i]; [exact mZ8|]. destruct i as [|i]; [exact mZ9|]. destruct i as [|i]; [exact mZ10|]. destruct i as [|i]; [exact mZ11|]. destruct i as [|i]; [exact mZ12|]. destruct i as [|i]; [exact mZ13|]. destruct i as [|i]; [exact mZ14|]. destruct i as [|i]; [exact mZ15|]. destruct i as [|i]; [exact mZ16|]. destruct i as [|i]; [exact mZ17|]. destruct i as [|i]; [exact mZ18|]. destruct i as [|i]; [exact mZ19|]. destruct i as [|i]; [exact mZ20|]. destruct i as [|i]; [exact mZ21|]. destruct i as [|i]; [exact mZ22|]. destruct i as [|i]; [exact mZ23|]. destruct i as [|i]; [exact mZ24|]. destruct i as [|i]; [exact mZ25|]. destruct i as [|i]; [exact mZ26|]. destruct i as [|i]; [exact mZ27|]. destruct i as [|i]; [exact mZ28|]. destruct i as [|i]; [exact mZ29|]. destruct i as [|i]; [exact mZ30|]. destruct i as [|i]; [exact mZ31|]. destruct i as [|i]; [exact mZ32|]. destruct i as [|i]; [exact mZ33|]. destruct i as [|i]; [exact mZ34|]. destruct i as [|i]; [exact mZ35|]. destruct i as [|i]; [exact mZ36|]. destruct i as [|i]; [exact mZ37|]. destruct i as [|i]; [exact mZ38|]. destruct i as [|i]; [exact mZ39|]. destruct i as [|i]; [exact mZ40|]. destruct i as [|i]; [exact mZ41|]. destruct i as [|i]; [exact mZ42|]. destruct i as [|i]; [exact mZ43|]. destruct i as [|i]; [exact mZ44|]. destruct i as [|i]; [exact mZ45|]. destruct i as [|i]; [exact mZ46|]. destruct i as [|i]; [exact mZ47|]. destruct i as [|i]; [exact mZ48|]. destruct i as [|i]; [exact mZ49|]. destruct i as [|i]; [exact mZ50|]. destruct i as [|i]; [exact mZ51|]. destruct i as [|i]; [exact mZ52|]. destruct i as [|i]; [exact mZ53|]. destruct i as [|i]; [exact mZ54|]. destruct i as [|i]; [exact mZ55|]. destruct i as [|i]; [exact mZ56|]. destruct i as [|i]; [exact mZ57|]. destruct i as [|i]; [exact mZ58|]. destruct i as [|i]; [exact mZ59|]. destruct i as [|i]; [exact mZ60|]. destruct i as [|i]; [exact mZ61|]. destruct i as [|i]; [exact mZ62|]. destruct i as [|i]; [exact mZ63|]. destruct i as [|i]; [exact mZ64|]. destruct i as [|i]; [exact mZ65|]. destruct i as [|i]; [exact mZ66|]. destruct i as [|i]; [exact mZ67|]. destruct i as [|i]; [exact mZ68|]. destruct i as [|i]; [exact mZ69|]. destruct i as [|i]; [exact mZ70|]. destruct i as [|i]; [exact mZ71|]. destruct i as [|i]; [exact mZ72|]. destruct i as [|i]; [exact mZ73|]. destruct i as [|i]; [exact mZ74|]. destruct i as [|i]; [exact mZ75|]. destruct i as [|i]; [exact mZ76|]. destruct i as [|i]; [exact mZ77|]. destruct i as [|i]; [exact mZ78|]. destruct i as [|i]; [exact mZ79|]. destruct i as [|i]; [exact mZ80|]. destruct i as [|i]; [exact mZ81|]. destruct i as [|i]; [exact mZ82|]. destruct i as [|i]; [exact mZ83|]. destruct i as [|i]; [exact mZ84|]. destruct i as [|i]; [exact mZ85|]. destruct i as [|i]; [exact mZ86|]. destruct i as [|i]; [exact mZ87|]. destruct i as [|i]; [exact mZ88|]. destruct i as [|i]; [exact mZ89|]. destruct i as [|i]; [exact mZ90|]. destruct i as [|i]; [exact mZ91|]. destruct i as [|i]; [exact mZ92|]. destruct i as [|i]; [exact mZ93|]. destruct i as [|i]; [exact mZ94|]. destruct i as [|i]; [exact mZ95|]. destruct i as [|i]; [exact mZ96|]. destruct i as [|i]; [exact mZ97|]. destruct i as [|i]; [exact mZ98|]. destruct i as [|i]; [exact mZ99|]. destruct i as [|i]; [exact mZ100|]. destruct i as [|i]; [exact mZ101|]. destruct i as [|i]; [exact mZ102|]. destruct i as [|i]; [exact mZ103|]. destruct i as [|i]; [exact mZ104|]. destruct i as [|i]; [exact mZ105|]. destruct i as [|i]; [exact mZ106|]. destruct i as [|i]; [exact mZ107|]. destruct i as [|i]; [exact mZ108|]. destruct i as [|i]; [exact mZ109|]. destruct i as [|i]; [exact mZ110|]. destruct i as [|i]; [exact mZ111|]. destruct i as [|i]; [exact mZ112|]. destruct i as [|i]; [exact mZ113|]. destruct i as [|i]; [exact mZ114|]. destruct i as [|i]; [exact mZ115|]. destruct i as [|i]; [exact mZ116|]. destruct i as [|i]; [exact mZ117|]. destruct i as [|i]; [exact mZ118|]. destruct i as [|i]; [exact mZ119|]. destruct i as [|i]; [exact mZ120|]. destruct i as [|i]; [exact mZ121|]. destruct i as [|i]; [exact mZ122|]. destruct i as [|i]; [exact mZ123|]. destruct i as [|i]; [exact mZ124|]. destruct i as [|i]; [exact mZ125|]. destruct i as [|i]; [exact mZ126|]. destruct i as [|i]; [exact mZ127|]. destruct i as [|i]; [exact mZ128|]. destruct i as [|i]; [exact mZ129|]. destruct i as [|i]; [exact mZ130|]. destruct i as [|i]; [exact mZ131|]. destruct i as [|i]; [exact mZ132|]. destruct i as [|i]; [exact mZ133|]. destruct i as [|i]; [exact mZ134|]. destruct i as [|i]; [exact mZ135|]. destruct i as [|i]; [exact mZ136|]. exfalso; lia. Qed.
Definition cZ (i:nat) := carte P_ (posZ i).
Lemma SZ : mC (cZ nZ) = cZ nZ. Proof. exact (symE_ok P_ pZ137 ltac:(vm_compute; reflexivity)). Qed.
Theorem atlasZ : exists (N:nat->v4->v4->R->i5->R) (T:nat->R->R), forall i, (i<nZ)%nat -> maillon tm9 (kZ i) (cZ i) (cZ (S i)) (N i) (T i).
Proof. pose (x0 := ((fun _ _ _ _ => 0),(fun _ => 0)) : (v4->v4->R->i5->R)*(R->R)). destruct (choix_fini _ x0 (fun i x => maillon tm9 (kZ i) (cZ i) (cZ (S i)) (fst x) (snd x)) nZ) as [f F]. { intros i Hi. destruct (mZ i Hi) as [x [Hx _]]. exists x. exact Hx. } exists (fun i => fst (f i)),(fun i => snd (f i)). exact F. Qed.
