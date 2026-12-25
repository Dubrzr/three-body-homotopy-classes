# Altered inputs, all rejected

The theorem rests on three checks which Coq computes: `verif` (one piece of the motion), `existe_` (an exact start near the computed one) and `stable` (the signs which give the stability). Each line below is one change, everything else being untouched. The check answered `false` each time.

| Check | Change |
|---|---|
| `verif` | the arrival is moved by 2^-60 |
| `verif` | one step of the motion is left out |
| `existe_` | the velocity at the arrival is changed by 2^-60: the bodies no longer stop |
| `existe_` | the inverse matrix is replaced by the identity |
| `existe_` | the start is replaced by the state after 62 steps, which is not at rest |
| `stable` | the start and the arrival are exchanged |
| `stable` | one entry of the matrix of the linearized flow is changed by 1/2 |
| `stable` | one of the bodies is moved by 1/4 at the arrival |

`Controle2.v` also proves that 1 is a multiplier of the motion and that 2 is not: the notion is not empty, and the bound is not trivial.
