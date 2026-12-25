(* Resultat IX, suite : le meme atlas de maillons que dans Atlas9.v, avec deux bornes communes de plus : une duree maximale, et un minimum pour les inverses des distances aux alignements. *)
From Coq Require Import Reals ZArith Lra Lia List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Bouts Sym Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9 Vers9 Don9 Atlas9 Vers9b.
Require Import VP0 VP1 VP2 VP3 VP4 VP5 VP6 VP7 VF0 VF1 VF2 VF3 VF4 VF5 VF6 VF7 VF8 VF9 VF10 VF11 VF12 VF13 VF14 VF15 VF16 VF17 VF18 VF19 VF20 VF21 VF22 VF23 VF24 VF25 VF26 VF27 VF28 VF29 VF30 VF31 VF32 VF33 VF34 VF35 VF36 VF37 VF38 VF39 VF40 VF41 VF42 VF43 VF44 VF45 VF46 VF47 VF48 VF49 VF50 VF51 VF52 VF53 VF54 VF55 VF56 VF57 VF58 VF59 VF60 VF61 VF62 VF63 VF64 VF65 VF66 VF67 VF68 VF69 VF70 VF71 VF72 VF73 VF74 VF75 VF76 VF77 VF78 VF79 VF80 VF81 VF82 VF83 VF84 VF85 VF86 VF87 VF88 VF89 VF90 VF91 VF92 VF93 VF94 VF95 VF96 VF97 VF98 VF99 VF100 VF101 VF102 VF103 VF104 VF105 VF106 VF107 VF108 VF109 VF110 VF111 VF112 VF113 VF114 VF115 VF116 VF117 VF118 VF119 VF120 VF121 VF122 VF123 VF124 VF125 VF126 VF127 VF128 VF129 VF130 VF131 VFB.
Import ListNotations. Open Scope R_scope.
Definition versOb := vers_maillon_b P_ Sc_ D1 D2 iM_ iD_ N0_ n10_ m90_ d60_ EO1 EO2 EO3 N_ n1_ m9_ d6_ ES1 ES2 ES3 tm9.
Definition versCb := vers_maillon_b P_ Sc_ D1 D2 iM_ iD_ NC_ nC10_ mC90_ dC60_ EC1 EC2 EC3 N_ n1_ m9_ d6_ ES1 ES2 ES3 tm9.
Definition versGb := vers_maillon_b P_ Sc_ D1 D2 iM_ iD_ NC_ nC10_ mC90_ dC60_ EC1 EC2 EC3 NG_ nG1_ mG9_ dG6_ EG1 EG2 EG3 tm9.
Definition versBb := vers_maillon_b PB_ ScB_ D1B D2B iM_ iD_ ND_ nD10_ mD90_ dD60_ ED1 ED2 ED3 NG_ nG1_ mG9_ dG6_ EG1 EG2 EG3 tm9.
Ltac fini vers H V := refine (vers _ _ V _ _ _ H _ _); [first [left; reflexivity|right; left; reflexivity|right; right; reflexivity]|exact (assez_ok 18 V ltac:(discriminate) ltac:(vm_compute; reflexivity))].
Definition mailb (k:nat) (A B:pos) := exists x:(v4->v4->R->i5->R)*(R->R), maillon tm9 k (carte P_ A) (carte P_ B) (fst x) (snd x) /\ retourne tm9 k (carte P_ A) (carte P_ B) (fst x) (snd x) /\ exists B, forall t, Rabs t<=1 -> snd x t<=B.
Lemma bP0 : mailb (v_k vP0) pP0 pP1. Proof. fini versOb okP0 vP0. Qed.
Lemma bP1 : mailb (v_k vP1) pP1 pP2. Proof. fini versOb okP1 vP1. Qed.
Lemma bP2 : mailb (v_k vP2) pP2 pP3. Proof. fini versOb okP2 vP2. Qed.
Lemma bP3 : mailb (v_k vP3) pP3 pP4. Proof. fini versOb okP3 vP3. Qed.
Lemma bP4 : mailb (v_k vP4) pP4 pP5. Proof. fini versOb okP4 vP4. Qed.
Lemma bP5 : mailb (v_k vP5) pP5 pP6. Proof. fini versOb okP5 vP5. Qed.
Lemma bP6 : mailb (v_k vP6) pP6 pP7. Proof. fini versOb okP6 vP6. Qed.
Lemma bP7 : mailb (v_k vP7) pP7 pP8. Proof. fini versOb okP7 vP7. Qed.
Lemma bF0 : mailb (v_k vF0) pP0 pF1. Proof. fini versOb okF0 vF0. Qed.
Lemma bF1 : mailb (v_k vF1) pF1 pF2. Proof. fini versCb okF1 vF1. Qed.
Lemma bF2 : mailb (v_k vF2) pF2 pF3. Proof. fini versCb okF2 vF2. Qed.
Lemma bF3 : mailb (v_k vF3) pF3 pF4. Proof. fini versCb okF3 vF3. Qed.
Lemma bF4 : mailb (v_k vF4) pF4 pF5. Proof. fini versCb okF4 vF4. Qed.
Lemma bF5 : mailb (v_k vF5) pF5 pF6. Proof. fini versCb okF5 vF5. Qed.
Lemma bF6 : mailb (v_k vF6) pF6 pF7. Proof. fini versCb okF6 vF6. Qed.
Lemma bF7 : mailb (v_k vF7) pF7 pF8. Proof. fini versCb okF7 vF7. Qed.
Lemma bF8 : mailb (v_k vF8) pF8 pF9. Proof. fini versCb okF8 vF8. Qed.
Lemma bF9 : mailb (v_k vF9) pF9 pF10. Proof. fini versCb okF9 vF9. Qed.
Lemma bF10 : mailb (v_k vF10) pF10 pF11. Proof. fini versCb okF10 vF10. Qed.
Lemma bF11 : mailb (v_k vF11) pF11 pF12. Proof. fini versCb okF11 vF11. Qed.
Lemma bF12 : mailb (v_k vF12) pF12 pF13. Proof. fini versCb okF12 vF12. Qed.
Lemma bF13 : mailb (v_k vF13) pF13 pF14. Proof. fini versCb okF13 vF13. Qed.
Lemma bF14 : mailb (v_k vF14) pF14 pF15. Proof. fini versCb okF14 vF14. Qed.
Lemma bF15 : mailb (v_k vF15) pF15 pF16. Proof. fini versCb okF15 vF15. Qed.
Lemma bF16 : mailb (v_k vF16) pF16 pF17. Proof. fini versCb okF16 vF16. Qed.
Lemma bF17 : mailb (v_k vF17) pF17 pF18. Proof. fini versCb okF17 vF17. Qed.
Lemma bF18 : mailb (v_k vF18) pF18 pF19. Proof. fini versCb okF18 vF18. Qed.
Lemma bF19 : mailb (v_k vF19) pF19 pF20. Proof. fini versCb okF19 vF19. Qed.
Lemma bF20 : mailb (v_k vF20) pF20 pF21. Proof. fini versCb okF20 vF20. Qed.
Lemma bF21 : mailb (v_k vF21) pF21 pF22. Proof. fini versCb okF21 vF21. Qed.
Lemma bF22 : mailb (v_k vF22) pF22 pF23. Proof. fini versCb okF22 vF22. Qed.
Lemma bF23 : mailb (v_k vF23) pF23 pF24. Proof. fini versCb okF23 vF23. Qed.
Lemma bF24 : mailb (v_k vF24) pF24 pF25. Proof. fini versCb okF24 vF24. Qed.
Lemma bF25 : mailb (v_k vF25) pF25 pF26. Proof. fini versCb okF25 vF25. Qed.
Lemma bF26 : mailb (v_k vF26) pF26 pF27. Proof. fini versCb okF26 vF26. Qed.
Lemma bF27 : mailb (v_k vF27) pF27 pF28. Proof. fini versCb okF27 vF27. Qed.
Lemma bF28 : mailb (v_k vF28) pF28 pF29. Proof. fini versCb okF28 vF28. Qed.
Lemma bF29 : mailb (v_k vF29) pF29 pF30. Proof. fini versCb okF29 vF29. Qed.
Lemma bF30 : mailb (v_k vF30) pF30 pF31. Proof. fini versCb okF30 vF30. Qed.
Lemma bF31 : mailb (v_k vF31) pF31 pF32. Proof. fini versCb okF31 vF31. Qed.
Lemma bF32 : mailb (v_k vF32) pF32 pF33. Proof. fini versCb okF32 vF32. Qed.
Lemma bF33 : mailb (v_k vF33) pF33 pF34. Proof. fini versCb okF33 vF33. Qed.
Lemma bF34 : mailb (v_k vF34) pF34 pF35. Proof. fini versCb okF34 vF34. Qed.
Lemma bF35 : mailb (v_k vF35) pF35 pF36. Proof. fini versCb okF35 vF35. Qed.
Lemma bF36 : mailb (v_k vF36) pF36 pF37. Proof. fini versCb okF36 vF36. Qed.
Lemma bF37 : mailb (v_k vF37) pF37 pF38. Proof. fini versCb okF37 vF37. Qed.
Lemma bF38 : mailb (v_k vF38) pF38 pF39. Proof. fini versCb okF38 vF38. Qed.
Lemma bF39 : mailb (v_k vF39) pF39 pF40. Proof. fini versCb okF39 vF39. Qed.
Lemma bF40 : mailb (v_k vF40) pF40 pF41. Proof. fini versCb okF40 vF40. Qed.
Lemma bF41 : mailb (v_k vF41) pF41 pF42. Proof. fini versCb okF41 vF41. Qed.
Lemma bF42 : mailb (v_k vF42) pF42 pF43. Proof. fini versCb okF42 vF42. Qed.
Lemma bF43 : mailb (v_k vF43) pF43 pF44. Proof. fini versCb okF43 vF43. Qed.
Lemma bF44 : mailb (v_k vF44) pF44 pF45. Proof. fini versCb okF44 vF44. Qed.
Lemma bF45 : mailb (v_k vF45) pF45 pF46. Proof. fini versCb okF45 vF45. Qed.
Lemma bF46 : mailb (v_k vF46) pF46 pF47. Proof. fini versCb okF46 vF46. Qed.
Lemma bF47 : mailb (v_k vF47) pF47 pF48. Proof. fini versCb okF47 vF47. Qed.
Lemma bF48 : mailb (v_k vF48) pF48 pF49. Proof. fini versCb okF48 vF48. Qed.
Lemma bF49 : mailb (v_k vF49) pF49 pF50. Proof. fini versCb okF49 vF49. Qed.
Lemma bF50 : mailb (v_k vF50) pF50 pF51. Proof. fini versCb okF50 vF50. Qed.
Lemma bF51 : mailb (v_k vF51) pF51 pF52. Proof. fini versCb okF51 vF51. Qed.
Lemma bF52 : mailb (v_k vF52) pF52 pF53. Proof. fini versCb okF52 vF52. Qed.
Lemma bF53 : mailb (v_k vF53) pF53 pF54. Proof. fini versCb okF53 vF53. Qed.
Lemma bF54 : mailb (v_k vF54) pF54 pF55. Proof. fini versCb okF54 vF54. Qed.
Lemma bF55 : mailb (v_k vF55) pF55 pF56. Proof. fini versCb okF55 vF55. Qed.
Lemma bF56 : mailb (v_k vF56) pF56 pF57. Proof. fini versCb okF56 vF56. Qed.
Lemma bF57 : mailb (v_k vF57) pF57 pF58. Proof. fini versCb okF57 vF57. Qed.
Lemma bF58 : mailb (v_k vF58) pF58 pF59. Proof. fini versCb okF58 vF58. Qed.
Lemma bF59 : mailb (v_k vF59) pF59 pF60. Proof. fini versCb okF59 vF59. Qed.
Lemma bF60 : mailb (v_k vF60) pF60 pF61. Proof. fini versCb okF60 vF60. Qed.
Lemma bF61 : mailb (v_k vF61) pF61 pF62. Proof. fini versCb okF61 vF61. Qed.
Lemma bF62 : mailb (v_k vF62) pF62 pF63. Proof. fini versCb okF62 vF62. Qed.
Lemma bF63 : mailb (v_k vF63) pF63 pF64. Proof. fini versCb okF63 vF63. Qed.
Lemma bF64 : mailb (v_k vF64) pF64 pF65. Proof. fini versCb okF64 vF64. Qed.
Lemma bF65 : mailb (v_k vF65) pF65 pF66. Proof. fini versCb okF65 vF65. Qed.
Lemma bF66 : mailb (v_k vF66) pF66 pF67. Proof. fini versCb okF66 vF66. Qed.
Lemma bF67 : mailb (v_k vF67) pF67 pF68. Proof. fini versCb okF67 vF67. Qed.
Lemma bF68 : mailb (v_k vF68) pF68 pF69. Proof. fini versCb okF68 vF68. Qed.
Lemma bF69 : mailb (v_k vF69) pF69 pF70. Proof. fini versCb okF69 vF69. Qed.
Lemma bF70 : mailb (v_k vF70) pF70 pF71. Proof. fini versCb okF70 vF70. Qed.
Lemma bF71 : mailb (v_k vF71) pF71 pF72. Proof. fini versCb okF71 vF71. Qed.
Lemma bF72 : mailb (v_k vF72) pF72 pF73. Proof. fini versCb okF72 vF72. Qed.
Lemma bF73 : mailb (v_k vF73) pF73 pF74. Proof. fini versCb okF73 vF73. Qed.
Lemma bF74 : mailb (v_k vF74) pF74 pF75. Proof. fini versCb okF74 vF74. Qed.
Lemma bF75 : mailb (v_k vF75) pF75 pF76. Proof. fini versCb okF75 vF75. Qed.
Lemma bF76 : mailb (v_k vF76) pF76 pF77. Proof. fini versCb okF76 vF76. Qed.
Lemma bF77 : mailb (v_k vF77) pF77 pF78. Proof. fini versCb okF77 vF77. Qed.
Lemma bF78 : mailb (v_k vF78) pF78 pF79. Proof. fini versCb okF78 vF78. Qed.
Lemma bF79 : mailb (v_k vF79) pF79 pF80. Proof. fini versCb okF79 vF79. Qed.
Lemma bF80 : mailb (v_k vF80) pF80 pF81. Proof. fini versCb okF80 vF80. Qed.
Lemma bF81 : mailb (v_k vF81) pF81 pF82. Proof. fini versCb okF81 vF81. Qed.
Lemma bF82 : mailb (v_k vF82) pF82 pF83. Proof. fini versCb okF82 vF82. Qed.
Lemma bF83 : mailb (v_k vF83) pF83 pF84. Proof. fini versCb okF83 vF83. Qed.
Lemma bF84 : mailb (v_k vF84) pF84 pF85. Proof. fini versCb okF84 vF84. Qed.
Lemma bF85 : mailb (v_k vF85) pF85 pF86. Proof. fini versCb okF85 vF85. Qed.
Lemma bF86 : mailb (v_k vF86) pF86 pF87. Proof. fini versCb okF86 vF86. Qed.
Lemma bF87 : mailb (v_k vF87) pF87 pF88. Proof. fini versCb okF87 vF87. Qed.
Lemma bF88 : mailb (v_k vF88) pF88 pF89. Proof. fini versCb okF88 vF88. Qed.
Lemma bF89 : mailb (v_k vF89) pF89 pF90. Proof. fini versCb okF89 vF89. Qed.
Lemma bF90 : mailb (v_k vF90) pF90 pF91. Proof. fini versCb okF90 vF90. Qed.
Lemma bF91 : mailb (v_k vF91) pF91 pF92. Proof. fini versCb okF91 vF91. Qed.
Lemma bF92 : mailb (v_k vF92) pF92 pF93. Proof. fini versCb okF92 vF92. Qed.
Lemma bF93 : mailb (v_k vF93) pF93 pF94. Proof. fini versCb okF93 vF93. Qed.
Lemma bF94 : mailb (v_k vF94) pF94 pF95. Proof. fini versCb okF94 vF94. Qed.
Lemma bF95 : mailb (v_k vF95) pF95 pF96. Proof. fini versCb okF95 vF95. Qed.
Lemma bF96 : mailb (v_k vF96) pF96 pF97. Proof. fini versCb okF96 vF96. Qed.
Lemma bF97 : mailb (v_k vF97) pF97 pF98. Proof. fini versCb okF97 vF97. Qed.
Lemma bF98 : mailb (v_k vF98) pF98 pF99. Proof. fini versCb okF98 vF98. Qed.
Lemma bF99 : mailb (v_k vF99) pF99 pF100. Proof. fini versCb okF99 vF99. Qed.
Lemma bF100 : mailb (v_k vF100) pF100 pF101. Proof. fini versCb okF100 vF100. Qed.
Lemma bF101 : mailb (v_k vF101) pF101 pF102. Proof. fini versCb okF101 vF101. Qed.
Lemma bF102 : mailb (v_k vF102) pF102 pF103. Proof. fini versCb okF102 vF102. Qed.
Lemma bF103 : mailb (v_k vF103) pF103 pF104. Proof. fini versCb okF103 vF103. Qed.
Lemma bF104 : mailb (v_k vF104) pF104 pF105. Proof. fini versCb okF104 vF104. Qed.
Lemma bF105 : mailb (v_k vF105) pF105 pF106. Proof. fini versCb okF105 vF105. Qed.
Lemma bF106 : mailb (v_k vF106) pF106 pF107. Proof. fini versCb okF106 vF106. Qed.
Lemma bF107 : mailb (v_k vF107) pF107 pF108. Proof. fini versCb okF107 vF107. Qed.
Lemma bF108 : mailb (v_k vF108) pF108 pF109. Proof. fini versCb okF108 vF108. Qed.
Lemma bF109 : mailb (v_k vF109) pF109 pF110. Proof. fini versCb okF109 vF109. Qed.
Lemma bF110 : mailb (v_k vF110) pF110 pF111. Proof. fini versCb okF110 vF110. Qed.
Lemma bF111 : mailb (v_k vF111) pF111 pF112. Proof. fini versCb okF111 vF111. Qed.
Lemma bF112 : mailb (v_k vF112) pF112 pF113. Proof. fini versCb okF112 vF112. Qed.
Lemma bF113 : mailb (v_k vF113) pF113 pF114. Proof. fini versCb okF113 vF113. Qed.
Lemma bF114 : mailb (v_k vF114) pF114 pF115. Proof. fini versCb okF114 vF114. Qed.
Lemma bF115 : mailb (v_k vF115) pF115 pF116. Proof. fini versCb okF115 vF115. Qed.
Lemma bF116 : mailb (v_k vF116) pF116 pF117. Proof. fini versCb okF116 vF116. Qed.
Lemma bF117 : mailb (v_k vF117) pF117 pF118. Proof. fini versCb okF117 vF117. Qed.
Lemma bF118 : mailb (v_k vF118) pF118 pF119. Proof. fini versCb okF118 vF118. Qed.
Lemma bF119 : mailb (v_k vF119) pF119 pF120. Proof. fini versCb okF119 vF119. Qed.
Lemma bF120 : mailb (v_k vF120) pF120 pF121. Proof. fini versCb okF120 vF120. Qed.
Lemma bF121 : mailb (v_k vF121) pF121 pF122. Proof. fini versCb okF121 vF121. Qed.
Lemma bF122 : mailb (v_k vF122) pF122 pF123. Proof. fini versCb okF122 vF122. Qed.
Lemma bF123 : mailb (v_k vF123) pF123 pF124. Proof. fini versCb okF123 vF123. Qed.
Lemma bF124 : mailb (v_k vF124) pF124 pF125. Proof. fini versCb okF124 vF124. Qed.
Lemma bF125 : mailb (v_k vF125) pF125 pF126. Proof. fini versCb okF125 vF125. Qed.
Lemma bF126 : mailb (v_k vF126) pF126 pF127. Proof. fini versCb okF126 vF126. Qed.
Lemma bF127 : mailb (v_k vF127) pF127 pF128. Proof. fini versCb okF127 vF127. Qed.
Lemma bF128 : mailb (v_k vF128) pF128 pF129. Proof. fini versCb okF128 vF128. Qed.
Lemma bF129 : mailb (v_k vF129) pF129 pF130. Proof. fini versCb okF129 vF129. Qed.
Lemma bF130 : mailb (v_k vF130) pF130 pF131. Proof. fini versGb okF130 vF130. Qed.
Lemma bF131 : mailb (v_k vF131) pF131 pF132. Proof. fini versGb okF131 vF131. Qed.
Lemma bFB : mailb 3 pF132 pFb. Proof. unfold mailb. rewrite <- (monte_ok pF132),<- (monte_ok pFb). fini versBb okFB vFB. Qed.
Lemma bP i : (i<nP)%nat -> mailb (kP9 i) (posP9 i) (posP9 (S i)).
Proof. intro H. unfold nP in H. destruct i as [|i]; [exact bP0|]. destruct i as [|i]; [exact bP1|]. destruct i as [|i]; [exact bP2|]. destruct i as [|i]; [exact bP3|]. destruct i as [|i]; [exact bP4|]. destruct i as [|i]; [exact bP5|]. destruct i as [|i]; [exact bP6|]. destruct i as [|i]; [exact bP7|]. exfalso; lia. Qed.
Lemma bFi i : (i<nF)%nat -> mailb (kF9 i) (posF9 i) (posF9 (S i)).
Proof. intro H. unfold nF in H. destruct i as [|i]; [exact bF0|]. destruct i as [|i]; [exact bF1|]. destruct i as [|i]; [exact bF2|]. destruct i as [|i]; [exact bF3|]. destruct i as [|i]; [exact bF4|]. destruct i as [|i]; [exact bF5|]. destruct i as [|i]; [exact bF6|]. destruct i as [|i]; [exact bF7|]. destruct i as [|i]; [exact bF8|]. destruct i as [|i]; [exact bF9|]. destruct i as [|i]; [exact bF10|]. destruct i as [|i]; [exact bF11|]. destruct i as [|i]; [exact bF12|]. destruct i as [|i]; [exact bF13|]. destruct i as [|i]; [exact bF14|]. destruct i as [|i]; [exact bF15|]. destruct i as [|i]; [exact bF16|]. destruct i as [|i]; [exact bF17|]. destruct i as [|i]; [exact bF18|]. destruct i as [|i]; [exact bF19|]. destruct i as [|i]; [exact bF20|]. destruct i as [|i]; [exact bF21|]. destruct i as [|i]; [exact bF22|]. destruct i as [|i]; [exact bF23|]. destruct i as [|i]; [exact bF24|]. destruct i as [|i]; [exact bF25|]. destruct i as [|i]; [exact bF26|]. destruct i as [|i]; [exact bF27|]. destruct i as [|i]; [exact bF28|]. destruct i as [|i]; [exact bF29|]. destruct i as [|i]; [exact bF30|]. destruct i as [|i]; [exact bF31|]. destruct i as [|i]; [exact bF32|]. destruct i as [|i]; [exact bF33|]. destruct i as [|i]; [exact bF34|]. destruct i as [|i]; [exact bF35|]. destruct i as [|i]; [exact bF36|]. destruct i as [|i]; [exact bF37|]. destruct i as [|i]; [exact bF38|]. destruct i as [|i]; [exact bF39|]. destruct i as [|i]; [exact bF40|]. destruct i as [|i]; [exact bF41|]. destruct i as [|i]; [exact bF42|]. destruct i as [|i]; [exact bF43|]. destruct i as [|i]; [exact bF44|]. destruct i as [|i]; [exact bF45|]. destruct i as [|i]; [exact bF46|]. destruct i as [|i]; [exact bF47|]. destruct i as [|i]; [exact bF48|]. destruct i as [|i]; [exact bF49|]. destruct i as [|i]; [exact bF50|]. destruct i as [|i]; [exact bF51|]. destruct i as [|i]; [exact bF52|]. destruct i as [|i]; [exact bF53|]. destruct i as [|i]; [exact bF54|]. destruct i as [|i]; [exact bF55|]. destruct i as [|i]; [exact bF56|]. destruct i as [|i]; [exact bF57|]. destruct i as [|i]; [exact bF58|]. destruct i as [|i]; [exact bF59|]. destruct i as [|i]; [exact bF60|]. destruct i as [|i]; [exact bF61|]. destruct i as [|i]; [exact bF62|]. destruct i as [|i]; [exact bF63|]. destruct i as [|i]; [exact bF64|]. destruct i as [|i]; [exact bF65|]. destruct i as [|i]; [exact bF66|]. destruct i as [|i]; [exact bF67|]. destruct i as [|i]; [exact bF68|]. destruct i as [|i]; [exact bF69|]. destruct i as [|i]; [exact bF70|]. destruct i as [|i]; [exact bF71|]. destruct i as [|i]; [exact bF72|]. destruct i as [|i]; [exact bF73|]. destruct i as [|i]; [exact bF74|]. destruct i as [|i]; [exact bF75|]. destruct i as [|i]; [exact bF76|]. destruct i as [|i]; [exact bF77|]. destruct i as [|i]; [exact bF78|]. destruct i as [|i]; [exact bF79|]. destruct i as [|i]; [exact bF80|]. destruct i as [|i]; [exact bF81|]. destruct i as [|i]; [exact bF82|]. destruct i as [|i]; [exact bF83|]. destruct i as [|i]; [exact bF84|]. destruct i as [|i]; [exact bF85|]. destruct i as [|i]; [exact bF86|]. destruct i as [|i]; [exact bF87|]. destruct i as [|i]; [exact bF88|]. destruct i as [|i]; [exact bF89|]. destruct i as [|i]; [exact bF90|]. destruct i as [|i]; [exact bF91|]. destruct i as [|i]; [exact bF92|]. destruct i as [|i]; [exact bF93|]. destruct i as [|i]; [exact bF94|]. destruct i as [|i]; [exact bF95|]. destruct i as [|i]; [exact bF96|]. destruct i as [|i]; [exact bF97|]. destruct i as [|i]; [exact bF98|]. destruct i as [|i]; [exact bF99|]. destruct i as [|i]; [exact bF100|]. destruct i as [|i]; [exact bF101|]. destruct i as [|i]; [exact bF102|]. destruct i as [|i]; [exact bF103|]. destruct i as [|i]; [exact bF104|]. destruct i as [|i]; [exact bF105|]. destruct i as [|i]; [exact bF106|]. destruct i as [|i]; [exact bF107|]. destruct i as [|i]; [exact bF108|]. destruct i as [|i]; [exact bF109|]. destruct i as [|i]; [exact bF110|]. destruct i as [|i]; [exact bF111|]. destruct i as [|i]; [exact bF112|]. destruct i as [|i]; [exact bF113|]. destruct i as [|i]; [exact bF114|]. destruct i as [|i]; [exact bF115|]. destruct i as [|i]; [exact bF116|]. destruct i as [|i]; [exact bF117|]. destruct i as [|i]; [exact bF118|]. destruct i as [|i]; [exact bF119|]. destruct i as [|i]; [exact bF120|]. destruct i as [|i]; [exact bF121|]. destruct i as [|i]; [exact bF122|]. destruct i as [|i]; [exact bF123|]. destruct i as [|i]; [exact bF124|]. destruct i as [|i]; [exact bF125|]. destruct i as [|i]; [exact bF126|]. destruct i as [|i]; [exact bF127|]. destruct i as [|i]; [exact bF128|]. destruct i as [|i]; [exact bF129|]. destruct i as [|i]; [exact bF130|]. destruct i as [|i]; [exact bF131|]. exfalso; lia. Qed.
Lemma max_fini (T:nat->R->R) n : (forall i, (i<n)%nat -> exists B, forall t, Rabs t<=1 -> T i t<=B) -> exists B, forall i t, (i<n)%nat -> Rabs t<=1 -> T i t<=B.
Proof. induction n as [|n IH]; intro H. exists 0. intros; lia. destruct (IH ltac:(intros; apply H; lia)) as [B HB]. destruct (H n ltac:(lia)) as [C HC]. exists (Rmax B C). intros i t Hi Ht. destruct (Nat.eq_dec i n) as [->|N].
 eapply Rle_trans; [now apply HC|apply Rmax_r]. eapply Rle_trans; [apply HB; [lia|auto]|apply Rmax_l]. Qed.
Theorem atlas9b : exists (NP NF:nat->v4->v4->R->i5->R) (NB:v4->v4->R->i5->R) (TP TF:nat->R->R) (TB:R->R) (TM:R),
 (forall i, (i<nP)%nat -> maillon tm9 (kP9 i) (cP9 i) (cP9 (S i)) (NP i) (TP i)) /\ (forall i, (i<nF)%nat -> maillon tm9 (kF9 i) (cF9 i) (cF9 (S i)) (NF i) (TF i)) /\
 maillon tm9 3 (cF9 nF) (rC (cF9 nF)) NB TB /\ retourne tm9 3 (cF9 nF) (rC (cF9 nF)) NB TB /\
 (forall i t, (i<nP)%nat -> Rabs t<=1 -> TP i t<=TM) /\ (forall i t, (i<nF)%nat -> Rabs t<=1 -> TF i t<=TM) /\ (forall t, Rabs t<=1 -> TB t<=TM).
Proof. pose (x0 := ((fun _ _ _ _ => 0),(fun _ => 0)) : (v4->v4->R->i5->R)*(R->R)).
 destruct (choix_fini _ x0 (fun i x => maillon tm9 (kP9 i) (cP9 i) (cP9 (S i)) (fst x) (snd x) /\ exists B, forall t, Rabs t<=1 -> snd x t<=B) nP) as [f F]. { intros i Hi. destruct (bP i Hi) as [x [Hx [_ Hb]]]. exists x. split; [exact Hx|exact Hb]. }
 destruct (choix_fini _ x0 (fun i x => maillon tm9 (kF9 i) (cF9 i) (cF9 (S i)) (fst x) (snd x) /\ exists B, forall t, Rabs t<=1 -> snd x t<=B) nF) as [g G]. { intros i Hi. destruct (bFi i Hi) as [x [Hx [_ Hb]]]. exists x. split; [exact Hx|exact Hb]. }
 destruct bFB as [y [Y1 [Y2 [B3 Y3]]]]. rewrite SF in Y1,Y2.
 destruct (max_fini (fun i => snd (f i)) nP) as [B1 H1]. { intros i Hi. exact (proj2 (F i Hi)). } destruct (max_fini (fun i => snd (g i)) nF) as [B2 H2]. { intros i Hi. exact (proj2 (G i Hi)). }
 exists (fun i => fst (f i)),(fun i => fst (g i)),(fst y),(fun i => snd (f i)),(fun i => snd (g i)),(snd y),(Rmax B1 (Rmax B2 B3)).
 split; [intros i Hi; exact (proj1 (F i Hi))|split; [intros i Hi; exact (proj1 (G i Hi))|split; [exact Y1|split; [exact Y2|split; [|split]]]]].
 - intros i t Hi Ht. eapply Rle_trans; [now apply H1|apply Rmax_l]. - intros i t Hi Ht. eapply Rle_trans; [now apply H2|]. eapply Rle_trans; [apply Rmax_l|apply Rmax_r]. - intros t Ht. eapply Rle_trans; [now apply Y3|]. eapply Rle_trans; [apply Rmax_r|apply Rmax_r]. Qed.
(* aux alignements, les inverses des deux petites distances sont au moins 2^(-12) *)
Lemma bas_P : forallb (fun i => bas (zz P_) 12 (posP9 i)) (seq 0 (S nP)) = true. Proof. vm_compute. reflexivity. Qed.
Lemma bas_F : forallb (fun i => bas (zz P_) 12 (posF9 i)) (seq 0 (S nF)) = true. Proof. vm_compute. reflexivity. Qed.
Lemma basP i z : (i<=nP)%nat -> bx z -> /IZR (2^12)<=cP9 i z K1 /\ /IZR (2^12)<=cP9 i z K2.
Proof. intros Hi Hz. pose proof bas_P as T. rewrite forallb_forall in T. specialize (T i ltac:(apply in_seq; lia)). unfold bas in T. apply andb_true_iff in T. destruct T. unfold cP9. split; apply bas1_ok; auto; discriminate. Qed.
Lemma basF i z : (i<=nF)%nat -> bx z -> /IZR (2^12)<=cF9 i z K1 /\ /IZR (2^12)<=cF9 i z K2.
Proof. intros Hi Hz. pose proof bas_F as T. rewrite forallb_forall in T. specialize (T i ltac:(apply in_seq; lia)). unfold bas in T. apply andb_true_iff in T. destruct T. unfold cF9. split; apply bas1_ok; auto; discriminate. Qed.
