(* Les vols acceptes de la figure K donnent leurs maillons. Les autres (manege, arret, figures en miroir) viennent de Atlas9 et Atlas10. *)
From Coq Require Import Reals ZArith Lra Lia List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Bouts Sym Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9 Vers9 Don9 Atlas9 Miroir10.
Require Import DonK.
Require Import VK0 VK1 VK2 VK3 VK4 VK5 VK6 VK7 VK8 VK9 VK10 VK11 VK12 VK13 VK14 VK15 VK16 VK17 VK18 VK19 VK20 VK21 VK22 VK23 VK24 VK25 VK26 VK27 VK28 VK29 VK30 VK31 VK32 VK33 VK34 VK35 VK36 VK37 VK38 VK39 VK40 VK41 VK42 VK43 VK44 VK45 VK46 VK47 VK48 VK49 VK50 VK51 VK52 VK53 VK54 VK55 VK56 VK57 VK58 VK59 VK60 VK61 VK62 VK63 VK64 VK65 VK66 VK67 VK68 VK69 VK70 VK71 VK72 VK73 VK74 VK75 VK76 VK77 VK78 VK79 VK80 VK81 VK82 VK83 VK84 VK85 VK86 VK87 VK88 VK89 VK90 VK91 VK92 VK93 VK94 VK95 VK96 VK97 VK98 VK99 VK100 VK101 VK102 VK103 VK104 VK105 VK106 VK107 VK108 VK109 VK110 VK111 VK112 VK113 VK114 VK115 VK116 VK117 VK118 VK119 VK120 VK121 VK122 VK123 VK124 VK125 VK126 VK127 VK128 VK129 VK130 VK131 VK132 VK133 VK134 VK135 VK136 VK137 VK138 VK139 VK140.
Import ListNotations. Open Scope R_scope.
Definition nK : nat := 141%nat.
Definition lK : list nat := [1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;1;2;1;2;1]%nat.
Definition kK (i:nat) : nat := nth i lK 1%nat.
Definition posK (i:nat) : pos := nth i [pP0;pK1;pK2;pK3;pK4;pK5;pK6;pK7;pK8;pK9;pK10;pK11;pK12;pK13;pK14;pK15;pK16;pK17;pK18;pK19;pK20;pK21;pK22;pK23;pK24;pK25;pK26;pK27;pK28;pK29;pK30;pK31;pK32;pK33;pK34;pK35;pK36;pK37;pK38;pK39;pK40;pK41;pK42;pK43;pK44;pK45;pK46;pK47;pK48;pK49;pK50;pK51;pK52;pK53;pK54;pK55;pK56;pK57;pK58;pK59;pK60;pK61;pK62;pK63;pK64;pK65;pK66;pK67;pK68;pK69;pK70;pK71;pK72;pK73;pK74;pK75;pK76;pK77;pK78;pK79;pK80;pK81;pK82;pK83;pK84;pK85;pK86;pK87;pK88;pK89;pK90;pK91;pK92;pK93;pK94;pK95;pK96;pK97;pK98;pK99;pK100;pK101;pK102;pK103;pK104;pK105;pK106;pK107;pK108;pK109;pK110;pK111;pK112;pK113;pK114;pK115;pK116;pK117;pK118;pK119;pK120;pK121;pK122;pK123;pK124;pK125;pK126;pK127;pK128;pK129;pK130;pK131;pK132;pK133;pK134;pK135;pK136;pK137;pK138;pK139;pK140;pK141] pP0.
Lemma mK0 : mail (v_k vK0) pP0 pK1. Proof. fini versO okK0 vK0. Qed.
Lemma mK1 : mail (v_k vK1) pK1 pK2. Proof. fini versC okK1 vK1. Qed.
Lemma mK2 : mail (v_k vK2) pK2 pK3. Proof. fini versC okK2 vK2. Qed.
Lemma mK3 : mail (v_k vK3) pK3 pK4. Proof. fini versC okK3 vK3. Qed.
Lemma mK4 : mail (v_k vK4) pK4 pK5. Proof. fini versC okK4 vK4. Qed.
Lemma mK5 : mail (v_k vK5) pK5 pK6. Proof. fini versC okK5 vK5. Qed.
Lemma mK6 : mail (v_k vK6) pK6 pK7. Proof. fini versC okK6 vK6. Qed.
Lemma mK7 : mail (v_k vK7) pK7 pK8. Proof. fini versC okK7 vK7. Qed.
Lemma mK8 : mail (v_k vK8) pK8 pK9. Proof. fini versC okK8 vK8. Qed.
Lemma mK9 : mail (v_k vK9) pK9 pK10. Proof. fini versC okK9 vK9. Qed.
Lemma mK10 : mail (v_k vK10) pK10 pK11. Proof. fini versC okK10 vK10. Qed.
Lemma mK11 : mail (v_k vK11) pK11 pK12. Proof. fini versC okK11 vK11. Qed.
Lemma mK12 : mail (v_k vK12) pK12 pK13. Proof. fini versC okK12 vK12. Qed.
Lemma mK13 : mail (v_k vK13) pK13 pK14. Proof. fini versC okK13 vK13. Qed.
Lemma mK14 : mail (v_k vK14) pK14 pK15. Proof. fini versC okK14 vK14. Qed.
Lemma mK15 : mail (v_k vK15) pK15 pK16. Proof. fini versC okK15 vK15. Qed.
Lemma mK16 : mail (v_k vK16) pK16 pK17. Proof. fini versC okK16 vK16. Qed.
Lemma mK17 : mail (v_k vK17) pK17 pK18. Proof. fini versC okK17 vK17. Qed.
Lemma mK18 : mail (v_k vK18) pK18 pK19. Proof. fini versC okK18 vK18. Qed.
Lemma mK19 : mail (v_k vK19) pK19 pK20. Proof. fini versC okK19 vK19. Qed.
Lemma mK20 : mail (v_k vK20) pK20 pK21. Proof. fini versC okK20 vK20. Qed.
Lemma mK21 : mail (v_k vK21) pK21 pK22. Proof. fini versC okK21 vK21. Qed.
Lemma mK22 : mail (v_k vK22) pK22 pK23. Proof. fini versC okK22 vK22. Qed.
Lemma mK23 : mail (v_k vK23) pK23 pK24. Proof. fini versC okK23 vK23. Qed.
Lemma mK24 : mail (v_k vK24) pK24 pK25. Proof. fini versC okK24 vK24. Qed.
Lemma mK25 : mail (v_k vK25) pK25 pK26. Proof. fini versC okK25 vK25. Qed.
Lemma mK26 : mail (v_k vK26) pK26 pK27. Proof. fini versC okK26 vK26. Qed.
Lemma mK27 : mail (v_k vK27) pK27 pK28. Proof. fini versC okK27 vK27. Qed.
Lemma mK28 : mail (v_k vK28) pK28 pK29. Proof. fini versC okK28 vK28. Qed.
Lemma mK29 : mail (v_k vK29) pK29 pK30. Proof. fini versC okK29 vK29. Qed.
Lemma mK30 : mail (v_k vK30) pK30 pK31. Proof. fini versC okK30 vK30. Qed.
Lemma mK31 : mail (v_k vK31) pK31 pK32. Proof. fini versC okK31 vK31. Qed.
Lemma mK32 : mail (v_k vK32) pK32 pK33. Proof. fini versC okK32 vK32. Qed.
Lemma mK33 : mail (v_k vK33) pK33 pK34. Proof. fini versC okK33 vK33. Qed.
Lemma mK34 : mail (v_k vK34) pK34 pK35. Proof. fini versC okK34 vK34. Qed.
Lemma mK35 : mail (v_k vK35) pK35 pK36. Proof. fini versC okK35 vK35. Qed.
Lemma mK36 : mail (v_k vK36) pK36 pK37. Proof. fini versC okK36 vK36. Qed.
Lemma mK37 : mail (v_k vK37) pK37 pK38. Proof. fini versC okK37 vK37. Qed.
Lemma mK38 : mail (v_k vK38) pK38 pK39. Proof. fini versC okK38 vK38. Qed.
Lemma mK39 : mail (v_k vK39) pK39 pK40. Proof. fini versC okK39 vK39. Qed.
Lemma mK40 : mail (v_k vK40) pK40 pK41. Proof. fini versC okK40 vK40. Qed.
Lemma mK41 : mail (v_k vK41) pK41 pK42. Proof. fini versC okK41 vK41. Qed.
Lemma mK42 : mail (v_k vK42) pK42 pK43. Proof. fini versC okK42 vK42. Qed.
Lemma mK43 : mail (v_k vK43) pK43 pK44. Proof. fini versC okK43 vK43. Qed.
Lemma mK44 : mail (v_k vK44) pK44 pK45. Proof. fini versC okK44 vK44. Qed.
Lemma mK45 : mail (v_k vK45) pK45 pK46. Proof. fini versC okK45 vK45. Qed.
Lemma mK46 : mail (v_k vK46) pK46 pK47. Proof. fini versC okK46 vK46. Qed.
Lemma mK47 : mail (v_k vK47) pK47 pK48. Proof. fini versC okK47 vK47. Qed.
Lemma mK48 : mail (v_k vK48) pK48 pK49. Proof. fini versC okK48 vK48. Qed.
Lemma mK49 : mail (v_k vK49) pK49 pK50. Proof. fini versC okK49 vK49. Qed.
Lemma mK50 : mail (v_k vK50) pK50 pK51. Proof. fini versC okK50 vK50. Qed.
Lemma mK51 : mail (v_k vK51) pK51 pK52. Proof. fini versC okK51 vK51. Qed.
Lemma mK52 : mail (v_k vK52) pK52 pK53. Proof. fini versC okK52 vK52. Qed.
Lemma mK53 : mail (v_k vK53) pK53 pK54. Proof. fini versC okK53 vK53. Qed.
Lemma mK54 : mail (v_k vK54) pK54 pK55. Proof. fini versC okK54 vK54. Qed.
Lemma mK55 : mail (v_k vK55) pK55 pK56. Proof. fini versC okK55 vK55. Qed.
Lemma mK56 : mail (v_k vK56) pK56 pK57. Proof. fini versC okK56 vK56. Qed.
Lemma mK57 : mail (v_k vK57) pK57 pK58. Proof. fini versC okK57 vK57. Qed.
Lemma mK58 : mail (v_k vK58) pK58 pK59. Proof. fini versC okK58 vK58. Qed.
Lemma mK59 : mail (v_k vK59) pK59 pK60. Proof. fini versC okK59 vK59. Qed.
Lemma mK60 : mail (v_k vK60) pK60 pK61. Proof. fini versC okK60 vK60. Qed.
Lemma mK61 : mail (v_k vK61) pK61 pK62. Proof. fini versC okK61 vK61. Qed.
Lemma mK62 : mail (v_k vK62) pK62 pK63. Proof. fini versC okK62 vK62. Qed.
Lemma mK63 : mail (v_k vK63) pK63 pK64. Proof. fini versC okK63 vK63. Qed.
Lemma mK64 : mail (v_k vK64) pK64 pK65. Proof. fini versC okK64 vK64. Qed.
Lemma mK65 : mail (v_k vK65) pK65 pK66. Proof. fini versC okK65 vK65. Qed.
Lemma mK66 : mail (v_k vK66) pK66 pK67. Proof. fini versC okK66 vK66. Qed.
Lemma mK67 : mail (v_k vK67) pK67 pK68. Proof. fini versC okK67 vK67. Qed.
Lemma mK68 : mail (v_k vK68) pK68 pK69. Proof. fini versC okK68 vK68. Qed.
Lemma mK69 : mail (v_k vK69) pK69 pK70. Proof. fini versC okK69 vK69. Qed.
Lemma mK70 : mail (v_k vK70) pK70 pK71. Proof. fini versC okK70 vK70. Qed.
Lemma mK71 : mail (v_k vK71) pK71 pK72. Proof. fini versC okK71 vK71. Qed.
Lemma mK72 : mail (v_k vK72) pK72 pK73. Proof. fini versC okK72 vK72. Qed.
Lemma mK73 : mail (v_k vK73) pK73 pK74. Proof. fini versC okK73 vK73. Qed.
Lemma mK74 : mail (v_k vK74) pK74 pK75. Proof. fini versC okK74 vK74. Qed.
Lemma mK75 : mail (v_k vK75) pK75 pK76. Proof. fini versC okK75 vK75. Qed.
Lemma mK76 : mail (v_k vK76) pK76 pK77. Proof. fini versC okK76 vK76. Qed.
Lemma mK77 : mail (v_k vK77) pK77 pK78. Proof. fini versC okK77 vK77. Qed.
Lemma mK78 : mail (v_k vK78) pK78 pK79. Proof. fini versC okK78 vK78. Qed.
Lemma mK79 : mail (v_k vK79) pK79 pK80. Proof. fini versC okK79 vK79. Qed.
Lemma mK80 : mail (v_k vK80) pK80 pK81. Proof. fini versC okK80 vK80. Qed.
Lemma mK81 : mail (v_k vK81) pK81 pK82. Proof. fini versC okK81 vK81. Qed.
Lemma mK82 : mail (v_k vK82) pK82 pK83. Proof. fini versC okK82 vK82. Qed.
Lemma mK83 : mail (v_k vK83) pK83 pK84. Proof. fini versC okK83 vK83. Qed.
Lemma mK84 : mail (v_k vK84) pK84 pK85. Proof. fini versC okK84 vK84. Qed.
Lemma mK85 : mail (v_k vK85) pK85 pK86. Proof. fini versC okK85 vK85. Qed.
Lemma mK86 : mail (v_k vK86) pK86 pK87. Proof. fini versC okK86 vK86. Qed.
Lemma mK87 : mail (v_k vK87) pK87 pK88. Proof. fini versC okK87 vK87. Qed.
Lemma mK88 : mail (v_k vK88) pK88 pK89. Proof. fini versC okK88 vK88. Qed.
Lemma mK89 : mail (v_k vK89) pK89 pK90. Proof. fini versC okK89 vK89. Qed.
Lemma mK90 : mail (v_k vK90) pK90 pK91. Proof. fini versC okK90 vK90. Qed.
Lemma mK91 : mail (v_k vK91) pK91 pK92. Proof. fini versC okK91 vK91. Qed.
Lemma mK92 : mail (v_k vK92) pK92 pK93. Proof. fini versC okK92 vK92. Qed.
Lemma mK93 : mail (v_k vK93) pK93 pK94. Proof. fini versC okK93 vK93. Qed.
Lemma mK94 : mail (v_k vK94) pK94 pK95. Proof. fini versC okK94 vK94. Qed.
Lemma mK95 : mail (v_k vK95) pK95 pK96. Proof. fini versC okK95 vK95. Qed.
Lemma mK96 : mail (v_k vK96) pK96 pK97. Proof. fini versC okK96 vK96. Qed.
Lemma mK97 : mail (v_k vK97) pK97 pK98. Proof. fini versC okK97 vK97. Qed.
Lemma mK98 : mail (v_k vK98) pK98 pK99. Proof. fini versC okK98 vK98. Qed.
Lemma mK99 : mail (v_k vK99) pK99 pK100. Proof. fini versC okK99 vK99. Qed.
Lemma mK100 : mail (v_k vK100) pK100 pK101. Proof. fini versC okK100 vK100. Qed.
Lemma mK101 : mail (v_k vK101) pK101 pK102. Proof. fini versC okK101 vK101. Qed.
Lemma mK102 : mail (v_k vK102) pK102 pK103. Proof. fini versC okK102 vK102. Qed.
Lemma mK103 : mail (v_k vK103) pK103 pK104. Proof. fini versC okK103 vK103. Qed.
Lemma mK104 : mail (v_k vK104) pK104 pK105. Proof. fini versC okK104 vK104. Qed.
Lemma mK105 : mail (v_k vK105) pK105 pK106. Proof. fini versC okK105 vK105. Qed.
Lemma mK106 : mail (v_k vK106) pK106 pK107. Proof. fini versC okK106 vK106. Qed.
Lemma mK107 : mail (v_k vK107) pK107 pK108. Proof. fini versC okK107 vK107. Qed.
Lemma mK108 : mail (v_k vK108) pK108 pK109. Proof. fini versC okK108 vK108. Qed.
Lemma mK109 : mail (v_k vK109) pK109 pK110. Proof. fini versC okK109 vK109. Qed.
Lemma mK110 : mail (v_k vK110) pK110 pK111. Proof. fini versC okK110 vK110. Qed.
Lemma mK111 : mail (v_k vK111) pK111 pK112. Proof. fini versC okK111 vK111. Qed.
Lemma mK112 : mail (v_k vK112) pK112 pK113. Proof. fini versC okK112 vK112. Qed.
Lemma mK113 : mail (v_k vK113) pK113 pK114. Proof. fini versC okK113 vK113. Qed.
Lemma mK114 : mail (v_k vK114) pK114 pK115. Proof. fini versC okK114 vK114. Qed.
Lemma mK115 : mail (v_k vK115) pK115 pK116. Proof. fini versC okK115 vK115. Qed.
Lemma mK116 : mail (v_k vK116) pK116 pK117. Proof. fini versC okK116 vK116. Qed.
Lemma mK117 : mail (v_k vK117) pK117 pK118. Proof. fini versC okK117 vK117. Qed.
Lemma mK118 : mail (v_k vK118) pK118 pK119. Proof. fini versC okK118 vK118. Qed.
Lemma mK119 : mail (v_k vK119) pK119 pK120. Proof. fini versC okK119 vK119. Qed.
Lemma mK120 : mail (v_k vK120) pK120 pK121. Proof. fini versC okK120 vK120. Qed.
Lemma mK121 : mail (v_k vK121) pK121 pK122. Proof. fini versC okK121 vK121. Qed.
Lemma mK122 : mail (v_k vK122) pK122 pK123. Proof. fini versC okK122 vK122. Qed.
Lemma mK123 : mail (v_k vK123) pK123 pK124. Proof. fini versC okK123 vK123. Qed.
Lemma mK124 : mail (v_k vK124) pK124 pK125. Proof. fini versC okK124 vK124. Qed.
Lemma mK125 : mail (v_k vK125) pK125 pK126. Proof. fini versC okK125 vK125. Qed.
Lemma mK126 : mail (v_k vK126) pK126 pK127. Proof. fini versC okK126 vK126. Qed.
Lemma mK127 : mail (v_k vK127) pK127 pK128. Proof. fini versC okK127 vK127. Qed.
Lemma mK128 : mail (v_k vK128) pK128 pK129. Proof. fini versC okK128 vK128. Qed.
Lemma mK129 : mail (v_k vK129) pK129 pK130. Proof. fini versC okK129 vK129. Qed.
Lemma mK130 : mail (v_k vK130) pK130 pK131. Proof. fini versC okK130 vK130. Qed.
Lemma mK131 : mail (v_k vK131) pK131 pK132. Proof. fini versC okK131 vK131. Qed.
Lemma mK132 : mail (v_k vK132) pK132 pK133. Proof. fini versC okK132 vK132. Qed.
Lemma mK133 : mail (v_k vK133) pK133 pK134. Proof. fini versC okK133 vK133. Qed.
Lemma mK134 : mail (v_k vK134) pK134 pK135. Proof. fini versC okK134 vK134. Qed.
Lemma mK135 : mail (v_k vK135) pK135 pK136. Proof. fini versC okK135 vK135. Qed.
Lemma mK136 : mail (v_k vK136) pK136 pK137. Proof. fini versC okK136 vK136. Qed.
Lemma mK137 : mail (v_k vK137) pK137 pK138. Proof. fini versC okK137 vK137. Qed.
Lemma mK138 : mail (v_k vK138) pK138 pK139. Proof. fini versC okK138 vK138. Qed.
Lemma mK139 : mail (v_k vK139) pK139 pK140. Proof. fini versG okK139 vK139. Qed.
Lemma mK140 : mail (v_k vK140) pK140 pK141. Proof. fini versG okK140 vK140. Qed.
Lemma mK i : (i<nK)%nat -> mail (kK i) (posK i) (posK (S i)).
Proof. intro H. unfold nK in H. destruct i as [|i]; [exact mK0|]. destruct i as [|i]; [exact mK1|]. destruct i as [|i]; [exact mK2|]. destruct i as [|i]; [exact mK3|]. destruct i as [|i]; [exact mK4|]. destruct i as [|i]; [exact mK5|]. destruct i as [|i]; [exact mK6|]. destruct i as [|i]; [exact mK7|]. destruct i as [|i]; [exact mK8|]. destruct i as [|i]; [exact mK9|]. destruct i as [|i]; [exact mK10|]. destruct i as [|i]; [exact mK11|]. destruct i as [|i]; [exact mK12|]. destruct i as [|i]; [exact mK13|]. destruct i as [|i]; [exact mK14|]. destruct i as [|i]; [exact mK15|]. destruct i as [|i]; [exact mK16|]. destruct i as [|i]; [exact mK17|]. destruct i as [|i]; [exact mK18|]. destruct i as [|i]; [exact mK19|]. destruct i as [|i]; [exact mK20|]. destruct i as [|i]; [exact mK21|]. destruct i as [|i]; [exact mK22|]. destruct i as [|i]; [exact mK23|]. destruct i as [|i]; [exact mK24|]. destruct i as [|i]; [exact mK25|]. destruct i as [|i]; [exact mK26|]. destruct i as [|i]; [exact mK27|]. destruct i as [|i]; [exact mK28|]. destruct i as [|i]; [exact mK29|]. destruct i as [|i]; [exact mK30|]. destruct i as [|i]; [exact mK31|]. destruct i as [|i]; [exact mK32|]. destruct i as [|i]; [exact mK33|]. destruct i as [|i]; [exact mK34|]. destruct i as [|i]; [exact mK35|]. destruct i as [|i]; [exact mK36|]. destruct i as [|i]; [exact mK37|]. destruct i as [|i]; [exact mK38|]. destruct i as [|i]; [exact mK39|]. destruct i as [|i]; [exact mK40|]. destruct i as [|i]; [exact mK41|]. destruct i as [|i]; [exact mK42|]. destruct i as [|i]; [exact mK43|]. destruct i as [|i]; [exact mK44|]. destruct i as [|i]; [exact mK45|]. destruct i as [|i]; [exact mK46|]. destruct i as [|i]; [exact mK47|]. destruct i as [|i]; [exact mK48|]. destruct i as [|i]; [exact mK49|]. destruct i as [|i]; [exact mK50|]. destruct i as [|i]; [exact mK51|]. destruct i as [|i]; [exact mK52|]. destruct i as [|i]; [exact mK53|]. destruct i as [|i]; [exact mK54|]. destruct i as [|i]; [exact mK55|]. destruct i as [|i]; [exact mK56|]. destruct i as [|i]; [exact mK57|]. destruct i as [|i]; [exact mK58|]. destruct i as [|i]; [exact mK59|]. destruct i as [|i]; [exact mK60|]. destruct i as [|i]; [exact mK61|]. destruct i as [|i]; [exact mK62|]. destruct i as [|i]; [exact mK63|]. destruct i as [|i]; [exact mK64|]. destruct i as [|i]; [exact mK65|]. destruct i as [|i]; [exact mK66|]. destruct i as [|i]; [exact mK67|]. destruct i as [|i]; [exact mK68|]. destruct i as [|i]; [exact mK69|]. destruct i as [|i]; [exact mK70|]. destruct i as [|i]; [exact mK71|]. destruct i as [|i]; [exact mK72|]. destruct i as [|i]; [exact mK73|]. destruct i as [|i]; [exact mK74|]. destruct i as [|i]; [exact mK75|]. destruct i as [|i]; [exact mK76|]. destruct i as [|i]; [exact mK77|]. destruct i as [|i]; [exact mK78|]. destruct i as [|i]; [exact mK79|]. destruct i as [|i]; [exact mK80|]. destruct i as [|i]; [exact mK81|]. destruct i as [|i]; [exact mK82|]. destruct i as [|i]; [exact mK83|]. destruct i as [|i]; [exact mK84|]. destruct i as [|i]; [exact mK85|]. destruct i as [|i]; [exact mK86|]. destruct i as [|i]; [exact mK87|]. destruct i as [|i]; [exact mK88|]. destruct i as [|i]; [exact mK89|]. destruct i as [|i]; [exact mK90|]. destruct i as [|i]; [exact mK91|]. destruct i as [|i]; [exact mK92|]. destruct i as [|i]; [exact mK93|]. destruct i as [|i]; [exact mK94|]. destruct i as [|i]; [exact mK95|]. destruct i as [|i]; [exact mK96|]. destruct i as [|i]; [exact mK97|]. destruct i as [|i]; [exact mK98|]. destruct i as [|i]; [exact mK99|]. destruct i as [|i]; [exact mK100|]. destruct i as [|i]; [exact mK101|]. destruct i as [|i]; [exact mK102|]. destruct i as [|i]; [exact mK103|]. destruct i as [|i]; [exact mK104|]. destruct i as [|i]; [exact mK105|]. destruct i as [|i]; [exact mK106|]. destruct i as [|i]; [exact mK107|]. destruct i as [|i]; [exact mK108|]. destruct i as [|i]; [exact mK109|]. destruct i as [|i]; [exact mK110|]. destruct i as [|i]; [exact mK111|]. destruct i as [|i]; [exact mK112|]. destruct i as [|i]; [exact mK113|]. destruct i as [|i]; [exact mK114|]. destruct i as [|i]; [exact mK115|]. destruct i as [|i]; [exact mK116|]. destruct i as [|i]; [exact mK117|]. destruct i as [|i]; [exact mK118|]. destruct i as [|i]; [exact mK119|]. destruct i as [|i]; [exact mK120|]. destruct i as [|i]; [exact mK121|]. destruct i as [|i]; [exact mK122|]. destruct i as [|i]; [exact mK123|]. destruct i as [|i]; [exact mK124|]. destruct i as [|i]; [exact mK125|]. destruct i as [|i]; [exact mK126|]. destruct i as [|i]; [exact mK127|]. destruct i as [|i]; [exact mK128|]. destruct i as [|i]; [exact mK129|]. destruct i as [|i]; [exact mK130|]. destruct i as [|i]; [exact mK131|]. destruct i as [|i]; [exact mK132|]. destruct i as [|i]; [exact mK133|]. destruct i as [|i]; [exact mK134|]. destruct i as [|i]; [exact mK135|]. destruct i as [|i]; [exact mK136|]. destruct i as [|i]; [exact mK137|]. destruct i as [|i]; [exact mK138|]. destruct i as [|i]; [exact mK139|]. destruct i as [|i]; [exact mK140|]. exfalso; lia. Qed.
Definition cK (i:nat) := carte P_ (posK i).
Lemma SK : rC (cK nK) = cK nK. Proof. exact (sym6_ok P_ pK141 ltac:(vm_compute; reflexivity)). Qed.
Theorem atlasK : exists (N:nat->v4->v4->R->i5->R) (T:nat->R->R), forall i, (i<nK)%nat -> maillon tm9 (kK i) (cK i) (cK (S i)) (N i) (T i).
Proof. pose (x0 := ((fun _ _ _ _ => 0),(fun _ => 0)) : (v4->v4->R->i5->R)*(R->R)). destruct (choix_fini _ x0 (fun i x => maillon tm9 (kK i) (cK i) (cK (S i)) (fst x) (snd x)) nK) as [f F]. { intros i Hi. destruct (mK i Hi) as [x [Hx _]]. exists x. exact Hx. } exists (fun i => fst (f i)),(fun i => snd (f i)). exact F. Qed.
