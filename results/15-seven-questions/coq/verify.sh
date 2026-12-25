#!/bin/bash
# Compiles the proof of the answer to question 2 and prints its axioms.  Usage: bash verify.sh [-j N]     (about 20 minutes of computation, 10 with two cores)
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
J=1; [ "$1" = "-j" ] && J=$2
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
un() { coqc "$1.v" > "$1.log" 2>&1 && echo "$1 accepted" || { echo "$1 NOT ACCEPTED"; tail -5 "$1.log"; return 1; }; }
export -f un
for m in Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Dep2 Etats2 Inv2 Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Chaine2 Pasok2 Long2 Geo2 Point2 Alg2 Nomb2 Orb2 Red2 Stab2 Exist2 Lien2 Rel2 Statement15 Iner2 Mult2; do un $m || exit 1; done
seq 1 8 | xargs -P "$J" -I{} bash -c 'un V2_{} || exit 255' || exit 1
for m in Tot2 Question2 Controle2; do un $m || exit 1; done
echo 'Require Import Question2. Print Assumptions question_2.' > Axioms15.v; coqc Axioms15.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | grep -v Int63 | grep -v 'Uint63'; rm -f Axioms15.* .Axioms15.aux
echo "(and the 63-bit integers of Coq, with their specifications)"; echo "ALL ACCEPTED"
