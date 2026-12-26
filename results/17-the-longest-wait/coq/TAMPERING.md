# Altered inputs, all rejected

To test the proof, we changed it on purpose and compiled it again, with everything that depends on the change. Coq rejected all fourteen versions.

Changes in the statement:

| Change | Rejected in |
|---|---|
| a limit shorter by 0.3% (299/100 instead of 3 in T(h)) | `Relie.v` |
| the angular momentum is no longer supposed to be zero | `Relie.v` |
| the centre of mass is no longer supposed to be at rest | `Relie.v` |
| another law of attraction (1/r instead of 1/r²) | `Relie.v` |
| a wrong formula for the energy | `Relie.v` |
| from rest, 49% of T(h) instead of half | `LongestWait.v` |
| `B-A < wait h` instead of `B-A <= wait h` for an open interval (false: Lagrange's triangle reaches the limit) | `LongestWait.v` |
| Lagrange's triangle would last 2% longer | `LongestWait.v` |

Changes in the clock and in the computation:

| Change | Rejected in |
|---|---|
| one constant of the clock (429/500 instead of 439/500), changed everywhere | `Calc.v`: the computation answers `false` |
| the domain of the computation made slightly too small | `Ineg.v` |
| the same constant, changed only in the computation | `Dyn3.v` |
| another constant of the clock (27/100 instead of 37/100), changed only in the computation | `Dyn3.v` |
| the same one, changed everywhere it is written in this form | `Dyn3.v` |
| a stronger inequality between the sides of a triangle (98/25 instead of 97/25) | `Forme4.v` |

Some of these versions are rejected because the text of the proof no longer fits the statement, and not because a computation answers `false`. This does not show that the altered statement is false: it only shows that Coq does not let it through.

The hypotheses are not empty: `longest_wait_is_attained` gives, for every h, a motion which satisfies all of them.
