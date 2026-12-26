#!/bin/bash
# Compiles the proof of the longest wait and prints its axioms.  Usage: bash verify.sh     (about ten minutes on one core)
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
for m in Statement8 Gen1 Gen2 Gen5 Prog Champ Flot Ech Num Gen3 Gen4 Poly Poly2 Pas Loc Zeros Compte Val Point2 Repere Pasok Pasok2 Pasok3 Coupe Depart Locok1 Ham Locok2 Locok3 Bloc1 Bloc2 Bloc3 Bloc4 Lien2 Trois Lien4 Aire Mono Ricc Croit Nouv Dyn1 Dyn2 Aff Form Reel Dyn3 Dyn4 Forme Forme2 Forme3 Forme4 Forme5 Dyn5 Crit Sound Sg Sl Sd Calc Ineg Dyn6 Colle Bouts Borne Attente Libre Borne2 Fort Relie Bloc5 Exist Bloc6 Bloc7 Evt Lien1 Lien3 Lien5 Lien6 Mot Horl Equi7 Lagrange LongestWait; do
  coqc "$m.v" > "$m.log" 2>&1 && echo "$m accepted" || { echo "$m NOT ACCEPTED"; tail -5 "$m.log"; exit 1; }
done
echo 'Require Import LongestWait. Print Assumptions longest_wait. Print Assumptions longest_wait_is_attained. Print Assumptions every_interval. Print Assumptions between_two_alignments. Print Assumptions from_rest.' > Axioms17.v
echo "Axioms:"; coqc Axioms17.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | grep -v Int63 | grep -v Uint63 | sort -u; rm -f Axioms17.* .Axioms17.aux
echo "(and the 63-bit integers of Coq, with their specifications)"; echo "ALL ACCEPTED"
