# Altered inputs, all rejected

The computation of the theorem is one check, `tub7` (file `Tub7.v`), applied to the 42 pieces of the tube. It follows a whole piece of the way out, with its errors, and answers `true` only if every motion in it ends in the expected regime. Each line below is one change on the last piece (`T7_41.v`), everything else being untouched. The check answered `false` each time.

| Change |
|---|
| one step of the certificate is left out |
| one branch of the certificate stops one step too early |
| the certificate is empty |
| the piece of the way out is made larger (0 to 250 instead of 0 to 204) |
| the motions leave through another face |
| the certificate of this piece is used for another piece |
| the tube is made eight times thicker |
| the bodies must come out faster (v² ≥ 8 instead of 6.47) |

Two consecutive steps can be exchanged, and the check still answers `true`. This is normal: the steps are only hints for the length and the precision of each move, and the check bounds all the errors itself.

`Question7.v` also proves that the hypotheses are not empty: the equilateral triangle satisfies all of them, with k = 0.
