(* Resultat IX : les 141 vols acceptes par le noyau donnent l'atlas de maillons dont part le theoreme sur les chutes libres. *)
From Coq Require Import Reals ZArith Lra Lia List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Bouts Sym Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9 Vers9 Don9.
Require Import VP0 VP1 VP2 VP3 VP4 VP5 VP6 VP7 VF0 VF1 VF2 VF3 VF4 VF5 VF6 VF7 VF8 VF9 VF10 VF11 VF12 VF13 VF14 VF15 VF16 VF17 VF18 VF19 VF20 VF21 VF22 VF23 VF24 VF25 VF26 VF27 VF28 VF29 VF30 VF31 VF32 VF33 VF34 VF35 VF36 VF37 VF38 VF39 VF40 VF41 VF42 VF43 VF44 VF45 VF46 VF47 VF48 VF49 VF50 VF51 VF52 VF53 VF54 VF55 VF56 VF57 VF58 VF59 VF60 VF61 VF62 VF63 VF64 VF65 VF66 VF67 VF68 VF69 VF70 VF71 VF72 VF73 VF74 VF75 VF76 VF77 VF78 VF79 VF80 VF81 VF82 VF83 VF84 VF85 VF86 VF87 VF88 VF89 VF90 VF91 VF92 VF93 VF94 VF95 VF96 VF97 VF98 VF99 VF100 VF101 VF102 VF103 VF104 VF105 VF106 VF107 VF108 VF109 VF110 VF111 VF112 VF113 VF114 VF115 VF116 VF117 VF118 VF119 VF120 VF121 VF122 VF123 VF124 VF125 VF126 VF127 VF128 VF129 VF130 VF131 VFB.
Import ListNotations. Open Scope R_scope.
Definition kP9 (i:nat) : nat := nth i [1;2;1;2;2;1;2;1]%nat 1%nat.
Definition kF9 (i:nat) : nat := nth i [1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;1;2;1;2;2;1;2;1;2;2;2;1;2;1;2;1]%nat 1%nat.
Definition posP9 (i:nat) : pos := nth i [pP0;pP1;pP2;pP3;pP4;pP5;pP6;pP7;pP8] pP0.
Definition posF9 (i:nat) : pos := nth i [pP0;pF1;pF2;pF3;pF4;pF5;pF6;pF7;pF8;pF9;pF10;pF11;pF12;pF13;pF14;pF15;pF16;pF17;pF18;pF19;pF20;pF21;pF22;pF23;pF24;pF25;pF26;pF27;pF28;pF29;pF30;pF31;pF32;pF33;pF34;pF35;pF36;pF37;pF38;pF39;pF40;pF41;pF42;pF43;pF44;pF45;pF46;pF47;pF48;pF49;pF50;pF51;pF52;pF53;pF54;pF55;pF56;pF57;pF58;pF59;pF60;pF61;pF62;pF63;pF64;pF65;pF66;pF67;pF68;pF69;pF70;pF71;pF72;pF73;pF74;pF75;pF76;pF77;pF78;pF79;pF80;pF81;pF82;pF83;pF84;pF85;pF86;pF87;pF88;pF89;pF90;pF91;pF92;pF93;pF94;pF95;pF96;pF97;pF98;pF99;pF100;pF101;pF102;pF103;pF104;pF105;pF106;pF107;pF108;pF109;pF110;pF111;pF112;pF113;pF114;pF115;pF116;pF117;pF118;pF119;pF120;pF121;pF122;pF123;pF124;pF125;pF126;pF127;pF128;pF129;pF130;pF131;pF132] pP0.
Definition tm9 : R := /IZR (2^18).
Lemma tm9_0 : 0<tm9. Proof. unfold tm9. apply Rinv_0_lt_compat,IZR_lt. reflexivity. Qed.
Ltac cal := vm_compute; reflexivity.
Lemma D1 : (zz Sc_ = zz P_-24)%Z. Proof. cal. Qed.
Lemma D1B : (zz ScB_ = zz PB_-24)%Z. Proof. cal. Qed.
Lemma D2 : (40<=zz P_)%Z. Proof. vm_compute. discriminate. Qed.
Lemma D2B : (40<=zz PB_)%Z. Proof. vm_compute. discriminate. Qed.
Lemma EO1 : zz n10_ = (3*Z.of_nat (S N0_))%Z. Proof. cal. Qed. Lemma EO2 : zz m90_ = (9^Z.of_nat (S N0_))%Z. Proof. cal. Qed. Lemma EO3 : zz d60_ = (6*Z.of_nat (S N0_))%Z. Proof. cal. Qed.
Lemma EC1 : zz nC10_ = (3*Z.of_nat (S NC_))%Z. Proof. cal. Qed. Lemma EC2 : zz mC90_ = (9^Z.of_nat (S NC_))%Z. Proof. cal. Qed. Lemma EC3 : zz dC60_ = (6*Z.of_nat (S NC_))%Z. Proof. cal. Qed.
Lemma ED1 : zz nD10_ = (3*Z.of_nat (S ND_))%Z. Proof. cal. Qed. Lemma ED2 : zz mD90_ = (9^Z.of_nat (S ND_))%Z. Proof. cal. Qed. Lemma ED3 : zz dD60_ = (6*Z.of_nat (S ND_))%Z. Proof. cal. Qed.
Lemma ES1 : zz n1_ = (3*Z.of_nat (S N_))%Z. Proof. cal. Qed. Lemma ES2 : zz m9_ = (9^Z.of_nat (S N_))%Z. Proof. cal. Qed. Lemma ES3 : zz d6_ = (6*Z.of_nat (S N_))%Z. Proof. cal. Qed.
Lemma EG1 : zz nG1_ = (3*Z.of_nat (S NG_))%Z. Proof. cal. Qed. Lemma EG2 : zz mG9_ = (9^Z.of_nat (S NG_))%Z. Proof. cal. Qed. Lemma EG3 : zz dG6_ = (6*Z.of_nat (S NG_))%Z. Proof. cal. Qed.
Definition versO := vers_maillon P_ Sc_ D1 D2 iM_ iD_ N0_ n10_ m90_ d60_ EO1 EO2 EO3 N_ n1_ m9_ d6_ ES1 ES2 ES3 tm9.
Definition versC := vers_maillon P_ Sc_ D1 D2 iM_ iD_ NC_ nC10_ mC90_ dC60_ EC1 EC2 EC3 N_ n1_ m9_ d6_ ES1 ES2 ES3 tm9.
Definition versG := vers_maillon P_ Sc_ D1 D2 iM_ iD_ NC_ nC10_ mC90_ dC60_ EC1 EC2 EC3 NG_ nG1_ mG9_ dG6_ EG1 EG2 EG3 tm9.
Definition versB := vers_maillon PB_ ScB_ D1B D2B iM_ iD_ ND_ nD10_ mD90_ dD60_ ED1 ED2 ED3 NG_ nG1_ mG9_ dG6_ EG1 EG2 EG3 tm9.
(* la meme position, ecrite avec 24 chiffres binaires de plus *)
Lemma monte_ok A : carte PB_ (monte dB_ A) = carte P_ A.
Proof. assert (H: forall x, IZR (zz (BigZ.shiftl x dB_))/IZR (2^zz PB_) = IZR (zz x)/IZR (2^zz P_)).
 { intro x. assert (E: zz (BigZ.shiftl x dB_) = (zz x*2^24)%Z). { transitivity (Z.shiftl (zz x) (zz dB_)). exact (BigZ.spec_shiftl x dB_). change (zz dB_) with 24%Z. apply Z.shiftl_mul_pow2. discriminate. } rewrite E,mult_IZR.
   replace (2^zz PB_)%Z with (2^124*2^24)%Z by (vm_compute; reflexivity). replace (2^zz P_)%Z with (2^124)%Z by (vm_compute; reflexivity). rewrite mult_IZR. field. split; apply not_0_IZR; discriminate. }
 apply functional_extensionality; intro z. apply functional_extensionality; intro i. unfold carte,s4. cbn [ce re ep monte]. rewrite !H. reflexivity. Qed.
Ltac fini vers H V := refine (vers _ _ V _ _ _ H _ _); [first [left; reflexivity|right; left; reflexivity|right; right; reflexivity]|exact (assez_ok 18 V ltac:(discriminate) ltac:(vm_compute; reflexivity))].
Definition mail (k:nat) (A B:pos) := exists x:(v4->v4->R->i5->R)*(R->R), maillon tm9 k (carte P_ A) (carte P_ B) (fst x) (snd x) /\ retourne tm9 k (carte P_ A) (carte P_ B) (fst x) (snd x).
Lemma mP0 : mail (v_k vP0) pP0 pP1. Proof. fini versO okP0 vP0. Qed.
Lemma mP1 : mail (v_k vP1) pP1 pP2. Proof. fini versO okP1 vP1. Qed.
Lemma mP2 : mail (v_k vP2) pP2 pP3. Proof. fini versO okP2 vP2. Qed.
Lemma mP3 : mail (v_k vP3) pP3 pP4. Proof. fini versO okP3 vP3. Qed.
Lemma mP4 : mail (v_k vP4) pP4 pP5. Proof. fini versO okP4 vP4. Qed.
Lemma mP5 : mail (v_k vP5) pP5 pP6. Proof. fini versO okP5 vP5. Qed.
Lemma mP6 : mail (v_k vP6) pP6 pP7. Proof. fini versO okP6 vP6. Qed.
Lemma mP7 : mail (v_k vP7) pP7 pP8. Proof. fini versO okP7 vP7. Qed.
Lemma mF0 : mail (v_k vF0) pP0 pF1. Proof. fini versO okF0 vF0. Qed.
Lemma mF1 : mail (v_k vF1) pF1 pF2. Proof. fini versC okF1 vF1. Qed.
Lemma mF2 : mail (v_k vF2) pF2 pF3. Proof. fini versC okF2 vF2. Qed.
Lemma mF3 : mail (v_k vF3) pF3 pF4. Proof. fini versC okF3 vF3. Qed.
Lemma mF4 : mail (v_k vF4) pF4 pF5. Proof. fini versC okF4 vF4. Qed.
Lemma mF5 : mail (v_k vF5) pF5 pF6. Proof. fini versC okF5 vF5. Qed.
Lemma mF6 : mail (v_k vF6) pF6 pF7. Proof. fini versC okF6 vF6. Qed.
Lemma mF7 : mail (v_k vF7) pF7 pF8. Proof. fini versC okF7 vF7. Qed.
Lemma mF8 : mail (v_k vF8) pF8 pF9. Proof. fini versC okF8 vF8. Qed.
Lemma mF9 : mail (v_k vF9) pF9 pF10. Proof. fini versC okF9 vF9. Qed.
Lemma mF10 : mail (v_k vF10) pF10 pF11. Proof. fini versC okF10 vF10. Qed.
Lemma mF11 : mail (v_k vF11) pF11 pF12. Proof. fini versC okF11 vF11. Qed.
Lemma mF12 : mail (v_k vF12) pF12 pF13. Proof. fini versC okF12 vF12. Qed.
Lemma mF13 : mail (v_k vF13) pF13 pF14. Proof. fini versC okF13 vF13. Qed.
Lemma mF14 : mail (v_k vF14) pF14 pF15. Proof. fini versC okF14 vF14. Qed.
Lemma mF15 : mail (v_k vF15) pF15 pF16. Proof. fini versC okF15 vF15. Qed.
Lemma mF16 : mail (v_k vF16) pF16 pF17. Proof. fini versC okF16 vF16. Qed.
Lemma mF17 : mail (v_k vF17) pF17 pF18. Proof. fini versC okF17 vF17. Qed.
Lemma mF18 : mail (v_k vF18) pF18 pF19. Proof. fini versC okF18 vF18. Qed.
Lemma mF19 : mail (v_k vF19) pF19 pF20. Proof. fini versC okF19 vF19. Qed.
Lemma mF20 : mail (v_k vF20) pF20 pF21. Proof. fini versC okF20 vF20. Qed.
Lemma mF21 : mail (v_k vF21) pF21 pF22. Proof. fini versC okF21 vF21. Qed.
Lemma mF22 : mail (v_k vF22) pF22 pF23. Proof. fini versC okF22 vF22. Qed.
Lemma mF23 : mail (v_k vF23) pF23 pF24. Proof. fini versC okF23 vF23. Qed.
Lemma mF24 : mail (v_k vF24) pF24 pF25. Proof. fini versC okF24 vF24. Qed.
Lemma mF25 : mail (v_k vF25) pF25 pF26. Proof. fini versC okF25 vF25. Qed.
Lemma mF26 : mail (v_k vF26) pF26 pF27. Proof. fini versC okF26 vF26. Qed.
Lemma mF27 : mail (v_k vF27) pF27 pF28. Proof. fini versC okF27 vF27. Qed.
Lemma mF28 : mail (v_k vF28) pF28 pF29. Proof. fini versC okF28 vF28. Qed.
Lemma mF29 : mail (v_k vF29) pF29 pF30. Proof. fini versC okF29 vF29. Qed.
Lemma mF30 : mail (v_k vF30) pF30 pF31. Proof. fini versC okF30 vF30. Qed.
Lemma mF31 : mail (v_k vF31) pF31 pF32. Proof. fini versC okF31 vF31. Qed.
Lemma mF32 : mail (v_k vF32) pF32 pF33. Proof. fini versC okF32 vF32. Qed.
Lemma mF33 : mail (v_k vF33) pF33 pF34. Proof. fini versC okF33 vF33. Qed.
Lemma mF34 : mail (v_k vF34) pF34 pF35. Proof. fini versC okF34 vF34. Qed.
Lemma mF35 : mail (v_k vF35) pF35 pF36. Proof. fini versC okF35 vF35. Qed.
Lemma mF36 : mail (v_k vF36) pF36 pF37. Proof. fini versC okF36 vF36. Qed.
Lemma mF37 : mail (v_k vF37) pF37 pF38. Proof. fini versC okF37 vF37. Qed.
Lemma mF38 : mail (v_k vF38) pF38 pF39. Proof. fini versC okF38 vF38. Qed.
Lemma mF39 : mail (v_k vF39) pF39 pF40. Proof. fini versC okF39 vF39. Qed.
Lemma mF40 : mail (v_k vF40) pF40 pF41. Proof. fini versC okF40 vF40. Qed.
Lemma mF41 : mail (v_k vF41) pF41 pF42. Proof. fini versC okF41 vF41. Qed.
Lemma mF42 : mail (v_k vF42) pF42 pF43. Proof. fini versC okF42 vF42. Qed.
Lemma mF43 : mail (v_k vF43) pF43 pF44. Proof. fini versC okF43 vF43. Qed.
Lemma mF44 : mail (v_k vF44) pF44 pF45. Proof. fini versC okF44 vF44. Qed.
Lemma mF45 : mail (v_k vF45) pF45 pF46. Proof. fini versC okF45 vF45. Qed.
Lemma mF46 : mail (v_k vF46) pF46 pF47. Proof. fini versC okF46 vF46. Qed.
Lemma mF47 : mail (v_k vF47) pF47 pF48. Proof. fini versC okF47 vF47. Qed.
Lemma mF48 : mail (v_k vF48) pF48 pF49. Proof. fini versC okF48 vF48. Qed.
Lemma mF49 : mail (v_k vF49) pF49 pF50. Proof. fini versC okF49 vF49. Qed.
Lemma mF50 : mail (v_k vF50) pF50 pF51. Proof. fini versC okF50 vF50. Qed.
Lemma mF51 : mail (v_k vF51) pF51 pF52. Proof. fini versC okF51 vF51. Qed.
Lemma mF52 : mail (v_k vF52) pF52 pF53. Proof. fini versC okF52 vF52. Qed.
Lemma mF53 : mail (v_k vF53) pF53 pF54. Proof. fini versC okF53 vF53. Qed.
Lemma mF54 : mail (v_k vF54) pF54 pF55. Proof. fini versC okF54 vF54. Qed.
Lemma mF55 : mail (v_k vF55) pF55 pF56. Proof. fini versC okF55 vF55. Qed.
Lemma mF56 : mail (v_k vF56) pF56 pF57. Proof. fini versC okF56 vF56. Qed.
Lemma mF57 : mail (v_k vF57) pF57 pF58. Proof. fini versC okF57 vF57. Qed.
Lemma mF58 : mail (v_k vF58) pF58 pF59. Proof. fini versC okF58 vF58. Qed.
Lemma mF59 : mail (v_k vF59) pF59 pF60. Proof. fini versC okF59 vF59. Qed.
Lemma mF60 : mail (v_k vF60) pF60 pF61. Proof. fini versC okF60 vF60. Qed.
Lemma mF61 : mail (v_k vF61) pF61 pF62. Proof. fini versC okF61 vF61. Qed.
Lemma mF62 : mail (v_k vF62) pF62 pF63. Proof. fini versC okF62 vF62. Qed.
Lemma mF63 : mail (v_k vF63) pF63 pF64. Proof. fini versC okF63 vF63. Qed.
Lemma mF64 : mail (v_k vF64) pF64 pF65. Proof. fini versC okF64 vF64. Qed.
Lemma mF65 : mail (v_k vF65) pF65 pF66. Proof. fini versC okF65 vF65. Qed.
Lemma mF66 : mail (v_k vF66) pF66 pF67. Proof. fini versC okF66 vF66. Qed.
Lemma mF67 : mail (v_k vF67) pF67 pF68. Proof. fini versC okF67 vF67. Qed.
Lemma mF68 : mail (v_k vF68) pF68 pF69. Proof. fini versC okF68 vF68. Qed.
Lemma mF69 : mail (v_k vF69) pF69 pF70. Proof. fini versC okF69 vF69. Qed.
Lemma mF70 : mail (v_k vF70) pF70 pF71. Proof. fini versC okF70 vF70. Qed.
Lemma mF71 : mail (v_k vF71) pF71 pF72. Proof. fini versC okF71 vF71. Qed.
Lemma mF72 : mail (v_k vF72) pF72 pF73. Proof. fini versC okF72 vF72. Qed.
Lemma mF73 : mail (v_k vF73) pF73 pF74. Proof. fini versC okF73 vF73. Qed.
Lemma mF74 : mail (v_k vF74) pF74 pF75. Proof. fini versC okF74 vF74. Qed.
Lemma mF75 : mail (v_k vF75) pF75 pF76. Proof. fini versC okF75 vF75. Qed.
Lemma mF76 : mail (v_k vF76) pF76 pF77. Proof. fini versC okF76 vF76. Qed.
Lemma mF77 : mail (v_k vF77) pF77 pF78. Proof. fini versC okF77 vF77. Qed.
Lemma mF78 : mail (v_k vF78) pF78 pF79. Proof. fini versC okF78 vF78. Qed.
Lemma mF79 : mail (v_k vF79) pF79 pF80. Proof. fini versC okF79 vF79. Qed.
Lemma mF80 : mail (v_k vF80) pF80 pF81. Proof. fini versC okF80 vF80. Qed.
Lemma mF81 : mail (v_k vF81) pF81 pF82. Proof. fini versC okF81 vF81. Qed.
Lemma mF82 : mail (v_k vF82) pF82 pF83. Proof. fini versC okF82 vF82. Qed.
Lemma mF83 : mail (v_k vF83) pF83 pF84. Proof. fini versC okF83 vF83. Qed.
Lemma mF84 : mail (v_k vF84) pF84 pF85. Proof. fini versC okF84 vF84. Qed.
Lemma mF85 : mail (v_k vF85) pF85 pF86. Proof. fini versC okF85 vF85. Qed.
Lemma mF86 : mail (v_k vF86) pF86 pF87. Proof. fini versC okF86 vF86. Qed.
Lemma mF87 : mail (v_k vF87) pF87 pF88. Proof. fini versC okF87 vF87. Qed.
Lemma mF88 : mail (v_k vF88) pF88 pF89. Proof. fini versC okF88 vF88. Qed.
Lemma mF89 : mail (v_k vF89) pF89 pF90. Proof. fini versC okF89 vF89. Qed.
Lemma mF90 : mail (v_k vF90) pF90 pF91. Proof. fini versC okF90 vF90. Qed.
Lemma mF91 : mail (v_k vF91) pF91 pF92. Proof. fini versC okF91 vF91. Qed.
Lemma mF92 : mail (v_k vF92) pF92 pF93. Proof. fini versC okF92 vF92. Qed.
Lemma mF93 : mail (v_k vF93) pF93 pF94. Proof. fini versC okF93 vF93. Qed.
Lemma mF94 : mail (v_k vF94) pF94 pF95. Proof. fini versC okF94 vF94. Qed.
Lemma mF95 : mail (v_k vF95) pF95 pF96. Proof. fini versC okF95 vF95. Qed.
Lemma mF96 : mail (v_k vF96) pF96 pF97. Proof. fini versC okF96 vF96. Qed.
Lemma mF97 : mail (v_k vF97) pF97 pF98. Proof. fini versC okF97 vF97. Qed.
Lemma mF98 : mail (v_k vF98) pF98 pF99. Proof. fini versC okF98 vF98. Qed.
Lemma mF99 : mail (v_k vF99) pF99 pF100. Proof. fini versC okF99 vF99. Qed.
Lemma mF100 : mail (v_k vF100) pF100 pF101. Proof. fini versC okF100 vF100. Qed.
Lemma mF101 : mail (v_k vF101) pF101 pF102. Proof. fini versC okF101 vF101. Qed.
Lemma mF102 : mail (v_k vF102) pF102 pF103. Proof. fini versC okF102 vF102. Qed.
Lemma mF103 : mail (v_k vF103) pF103 pF104. Proof. fini versC okF103 vF103. Qed.
Lemma mF104 : mail (v_k vF104) pF104 pF105. Proof. fini versC okF104 vF104. Qed.
Lemma mF105 : mail (v_k vF105) pF105 pF106. Proof. fini versC okF105 vF105. Qed.
Lemma mF106 : mail (v_k vF106) pF106 pF107. Proof. fini versC okF106 vF106. Qed.
Lemma mF107 : mail (v_k vF107) pF107 pF108. Proof. fini versC okF107 vF107. Qed.
Lemma mF108 : mail (v_k vF108) pF108 pF109. Proof. fini versC okF108 vF108. Qed.
Lemma mF109 : mail (v_k vF109) pF109 pF110. Proof. fini versC okF109 vF109. Qed.
Lemma mF110 : mail (v_k vF110) pF110 pF111. Proof. fini versC okF110 vF110. Qed.
Lemma mF111 : mail (v_k vF111) pF111 pF112. Proof. fini versC okF111 vF111. Qed.
Lemma mF112 : mail (v_k vF112) pF112 pF113. Proof. fini versC okF112 vF112. Qed.
Lemma mF113 : mail (v_k vF113) pF113 pF114. Proof. fini versC okF113 vF113. Qed.
Lemma mF114 : mail (v_k vF114) pF114 pF115. Proof. fini versC okF114 vF114. Qed.
Lemma mF115 : mail (v_k vF115) pF115 pF116. Proof. fini versC okF115 vF115. Qed.
Lemma mF116 : mail (v_k vF116) pF116 pF117. Proof. fini versC okF116 vF116. Qed.
Lemma mF117 : mail (v_k vF117) pF117 pF118. Proof. fini versC okF117 vF117. Qed.
Lemma mF118 : mail (v_k vF118) pF118 pF119. Proof. fini versC okF118 vF118. Qed.
Lemma mF119 : mail (v_k vF119) pF119 pF120. Proof. fini versC okF119 vF119. Qed.
Lemma mF120 : mail (v_k vF120) pF120 pF121. Proof. fini versC okF120 vF120. Qed.
Lemma mF121 : mail (v_k vF121) pF121 pF122. Proof. fini versC okF121 vF121. Qed.
Lemma mF122 : mail (v_k vF122) pF122 pF123. Proof. fini versC okF122 vF122. Qed.
Lemma mF123 : mail (v_k vF123) pF123 pF124. Proof. fini versC okF123 vF123. Qed.
Lemma mF124 : mail (v_k vF124) pF124 pF125. Proof. fini versC okF124 vF124. Qed.
Lemma mF125 : mail (v_k vF125) pF125 pF126. Proof. fini versC okF125 vF125. Qed.
Lemma mF126 : mail (v_k vF126) pF126 pF127. Proof. fini versC okF126 vF126. Qed.
Lemma mF127 : mail (v_k vF127) pF127 pF128. Proof. fini versC okF127 vF127. Qed.
Lemma mF128 : mail (v_k vF128) pF128 pF129. Proof. fini versC okF128 vF128. Qed.
Lemma mF129 : mail (v_k vF129) pF129 pF130. Proof. fini versC okF129 vF129. Qed.
Lemma mF130 : mail (v_k vF130) pF130 pF131. Proof. fini versG okF130 vF130. Qed.
Lemma mF131 : mail (v_k vF131) pF131 pF132. Proof. fini versG okF131 vF131. Qed.
Lemma mFB : mail 3 pF132 pFb. Proof. unfold mail. rewrite <- (monte_ok pF132),<- (monte_ok pFb). fini versB okFB vFB. Qed.
Lemma mP i : (i<nP)%nat -> mail (kP9 i) (posP9 i) (posP9 (S i)).
Proof. intro H. unfold nP in H. destruct i as [|i]; [exact mP0|]. destruct i as [|i]; [exact mP1|]. destruct i as [|i]; [exact mP2|]. destruct i as [|i]; [exact mP3|]. destruct i as [|i]; [exact mP4|]. destruct i as [|i]; [exact mP5|]. destruct i as [|i]; [exact mP6|]. destruct i as [|i]; [exact mP7|]. exfalso; lia. Qed.
Lemma mF i : (i<nF)%nat -> mail (kF9 i) (posF9 i) (posF9 (S i)).
Proof. intro H. unfold nF in H. destruct i as [|i]; [exact mF0|]. destruct i as [|i]; [exact mF1|]. destruct i as [|i]; [exact mF2|]. destruct i as [|i]; [exact mF3|]. destruct i as [|i]; [exact mF4|]. destruct i as [|i]; [exact mF5|]. destruct i as [|i]; [exact mF6|]. destruct i as [|i]; [exact mF7|]. destruct i as [|i]; [exact mF8|]. destruct i as [|i]; [exact mF9|]. destruct i as [|i]; [exact mF10|]. destruct i as [|i]; [exact mF11|]. destruct i as [|i]; [exact mF12|]. destruct i as [|i]; [exact mF13|]. destruct i as [|i]; [exact mF14|]. destruct i as [|i]; [exact mF15|]. destruct i as [|i]; [exact mF16|]. destruct i as [|i]; [exact mF17|]. destruct i as [|i]; [exact mF18|]. destruct i as [|i]; [exact mF19|]. destruct i as [|i]; [exact mF20|]. destruct i as [|i]; [exact mF21|]. destruct i as [|i]; [exact mF22|]. destruct i as [|i]; [exact mF23|]. destruct i as [|i]; [exact mF24|]. destruct i as [|i]; [exact mF25|]. destruct i as [|i]; [exact mF26|]. destruct i as [|i]; [exact mF27|]. destruct i as [|i]; [exact mF28|]. destruct i as [|i]; [exact mF29|]. destruct i as [|i]; [exact mF30|]. destruct i as [|i]; [exact mF31|]. destruct i as [|i]; [exact mF32|]. destruct i as [|i]; [exact mF33|]. destruct i as [|i]; [exact mF34|]. destruct i as [|i]; [exact mF35|]. destruct i as [|i]; [exact mF36|]. destruct i as [|i]; [exact mF37|]. destruct i as [|i]; [exact mF38|]. destruct i as [|i]; [exact mF39|]. destruct i as [|i]; [exact mF40|]. destruct i as [|i]; [exact mF41|]. destruct i as [|i]; [exact mF42|]. destruct i as [|i]; [exact mF43|]. destruct i as [|i]; [exact mF44|]. destruct i as [|i]; [exact mF45|]. destruct i as [|i]; [exact mF46|]. destruct i as [|i]; [exact mF47|]. destruct i as [|i]; [exact mF48|]. destruct i as [|i]; [exact mF49|]. destruct i as [|i]; [exact mF50|]. destruct i as [|i]; [exact mF51|]. destruct i as [|i]; [exact mF52|]. destruct i as [|i]; [exact mF53|]. destruct i as [|i]; [exact mF54|]. destruct i as [|i]; [exact mF55|]. destruct i as [|i]; [exact mF56|]. destruct i as [|i]; [exact mF57|]. destruct i as [|i]; [exact mF58|]. destruct i as [|i]; [exact mF59|]. destruct i as [|i]; [exact mF60|]. destruct i as [|i]; [exact mF61|]. destruct i as [|i]; [exact mF62|]. destruct i as [|i]; [exact mF63|]. destruct i as [|i]; [exact mF64|]. destruct i as [|i]; [exact mF65|]. destruct i as [|i]; [exact mF66|]. destruct i as [|i]; [exact mF67|]. destruct i as [|i]; [exact mF68|]. destruct i as [|i]; [exact mF69|]. destruct i as [|i]; [exact mF70|]. destruct i as [|i]; [exact mF71|]. destruct i as [|i]; [exact mF72|]. destruct i as [|i]; [exact mF73|]. destruct i as [|i]; [exact mF74|]. destruct i as [|i]; [exact mF75|]. destruct i as [|i]; [exact mF76|]. destruct i as [|i]; [exact mF77|]. destruct i as [|i]; [exact mF78|]. destruct i as [|i]; [exact mF79|]. destruct i as [|i]; [exact mF80|]. destruct i as [|i]; [exact mF81|]. destruct i as [|i]; [exact mF82|]. destruct i as [|i]; [exact mF83|]. destruct i as [|i]; [exact mF84|]. destruct i as [|i]; [exact mF85|]. destruct i as [|i]; [exact mF86|]. destruct i as [|i]; [exact mF87|]. destruct i as [|i]; [exact mF88|]. destruct i as [|i]; [exact mF89|]. destruct i as [|i]; [exact mF90|]. destruct i as [|i]; [exact mF91|]. destruct i as [|i]; [exact mF92|]. destruct i as [|i]; [exact mF93|]. destruct i as [|i]; [exact mF94|]. destruct i as [|i]; [exact mF95|]. destruct i as [|i]; [exact mF96|]. destruct i as [|i]; [exact mF97|]. destruct i as [|i]; [exact mF98|]. destruct i as [|i]; [exact mF99|]. destruct i as [|i]; [exact mF100|]. destruct i as [|i]; [exact mF101|]. destruct i as [|i]; [exact mF102|]. destruct i as [|i]; [exact mF103|]. destruct i as [|i]; [exact mF104|]. destruct i as [|i]; [exact mF105|]. destruct i as [|i]; [exact mF106|]. destruct i as [|i]; [exact mF107|]. destruct i as [|i]; [exact mF108|]. destruct i as [|i]; [exact mF109|]. destruct i as [|i]; [exact mF110|]. destruct i as [|i]; [exact mF111|]. destruct i as [|i]; [exact mF112|]. destruct i as [|i]; [exact mF113|]. destruct i as [|i]; [exact mF114|]. destruct i as [|i]; [exact mF115|]. destruct i as [|i]; [exact mF116|]. destruct i as [|i]; [exact mF117|]. destruct i as [|i]; [exact mF118|]. destruct i as [|i]; [exact mF119|]. destruct i as [|i]; [exact mF120|]. destruct i as [|i]; [exact mF121|]. destruct i as [|i]; [exact mF122|]. destruct i as [|i]; [exact mF123|]. destruct i as [|i]; [exact mF124|]. destruct i as [|i]; [exact mF125|]. destruct i as [|i]; [exact mF126|]. destruct i as [|i]; [exact mF127|]. destruct i as [|i]; [exact mF128|]. destruct i as [|i]; [exact mF129|]. destruct i as [|i]; [exact mF130|]. destruct i as [|i]; [exact mF131|]. exfalso; lia. Qed.
Definition cP9 (i:nat) := carte P_ (posP9 i). Definition cF9 (i:nat) := carte P_ (posF9 i).
Lemma S0 : rC (cP9 O) = cP9 O. Proof. exact (sym6_ok P_ pP0 ltac:(vm_compute; reflexivity)). Qed.
Lemma S1 : rC (cP9 nP) = cP9 nP. Proof. exact (sym6_ok P_ pP8 ltac:(vm_compute; reflexivity)). Qed.
Lemma SF : carte P_ pFb = rC (cF9 nF). Proof. exact (mir6_ok P_ pF132 pFb ltac:(vm_compute; reflexivity)). Qed.
Theorem atlas9 : exists (NP NF:nat->v4->v4->R->i5->R) (NB:v4->v4->R->i5->R) (TP TF:nat->R->R) (TB:R->R),
 (forall i, (i<nP)%nat -> maillon tm9 (kP9 i) (cP9 i) (cP9 (S i)) (NP i) (TP i)) /\ (forall i, (i<nF)%nat -> maillon tm9 (kF9 i) (cF9 i) (cF9 (S i)) (NF i) (TF i)) /\
 maillon tm9 3 (cF9 nF) (rC (cF9 nF)) NB TB /\ retourne tm9 3 (cF9 nF) (rC (cF9 nF)) NB TB.
Proof. pose (x0 := ((fun _ _ _ _ => 0),(fun _ => 0)) : (v4->v4->R->i5->R)*(R->R)).
 destruct (choix_fini _ x0 (fun i x => maillon tm9 (kP9 i) (cP9 i) (cP9 (S i)) (fst x) (snd x)) nP) as [f F]. { intros i Hi. destruct (mP i Hi) as [x [Hx _]]. exists x. exact Hx. }
 destruct (choix_fini _ x0 (fun i x => maillon tm9 (kF9 i) (cF9 i) (cF9 (S i)) (fst x) (snd x)) nF) as [g G]. { intros i Hi. destruct (mF i Hi) as [x [Hx _]]. exists x. exact Hx. }
 destruct mFB as [y [Y1 Y2]]. rewrite SF in Y1,Y2.
 exists (fun i => fst (f i)),(fun i => fst (g i)),(fst y),(fun i => snd (f i)),(fun i => snd (g i)),(snd y). split; [exact F|split; [exact G|split; [exact Y1|exact Y2]]]. Qed.
Lemma KP9 i : (i<nP)%nat -> kP9 i = 1%nat \/ kP9 i = 2%nat. Proof. intro H. unfold nP in H. do 8 (destruct i as [|i]; [vm_compute; auto|]). lia. Qed.
Lemma KF9 i : (i<nF)%nat -> kF9 i = 1%nat \/ kF9 i = 2%nat.
Proof. intro H. assert (T: forallb (fun i => Nat.eqb (kF9 i) 1 || Nat.eqb (kF9 i) 2)%bool (seq 0 nF) = true) by (vm_compute; reflexivity). rewrite forallb_forall in T. specialize (T i ltac:(apply in_seq; lia)). rewrite orb_true_iff,!Nat.eqb_eq in T. exact T. Qed.
