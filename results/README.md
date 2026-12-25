# The results, one folder each

Every folder has the same README: the result in one sentence, the exact statement, what was known, how it is checked, how to run the check, and the limits. The table with all the results is on the [front page](../README.md).

- `coq/` holds a formal proof. Coq 8.18 with the libraries Coquelicot and Bignums is enough. On Ubuntu 24.04: `sudo apt install make coq libcoq-coquelicot libcoq-bignums`.
- `interval/` holds computations in which every rounding error is bounded. They need a C++17 compiler and an x86-64 processor with AVX2 and FMA. Never compile them with `-ffast-math`.
- Names and comments in the programs, and some of the longer proofs (`preuve.md`), are in French.
