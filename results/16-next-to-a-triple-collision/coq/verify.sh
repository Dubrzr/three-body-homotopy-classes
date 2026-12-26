#!/bin/bash
# Compiles the proof of the answer to question 7 and prints its axioms.  Usage: bash verify.sh [-j N]     (about three hours of computation, one hour with four cores)
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
J=1; [ "$1" = "-j" ] && J=$2
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
un() { coqc "$1.v" > "$1.log" 2>&1 && echo "$1 accepted" || { echo "$1 NOT ACCEPTED"; tail -5 "$1.log"; return 1; }; }
export -f un
for m in Gen1 Gen2 Prog Champ Gen3 Num Gen4 Gen5 Poly Poly2 Pas Zeros Compte Flot Ech Point2 Val Repere Pasok Pasok2 Pasok3 Coupe Depart Ham Loc Locok1 Locok2 Locok3 Bloc1 Bloc2 Bloc3 Bloc4 Lien2 Aire Bloc5 Exist Bloc6 Bloc7 Mono Ricc Croit Appro Evt Lien1 Lien3 Trois Lien4 Lien5 Lien6 Mot Nouv Pres Proche Val7 Atteint Entree Aux7 Horl Equi7 Dans7 Red Trans Arbre Tub Tub7 Tubok Tub7ok Pass7 Simp7 Zer7 Q7 Statement7 Tubf7; do un $m || exit 1; done
seq -w 0 41 | xargs -P "$J" -I{} bash -c 'un T7_{} || exit 255' || exit 1
for m in Tube7 Question7; do un $m || exit 1; done
echo 'Require Import Question7. Print Assumptions question_7.' > Axioms16.v; coqc Axioms16.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | grep -v Int63 | grep -v 'Uint63'; rm -f Axioms16.* .Axioms16.aux
echo "(and the 63-bit integers of Coq, with their specifications)"; echo "ALL ACCEPTED"
