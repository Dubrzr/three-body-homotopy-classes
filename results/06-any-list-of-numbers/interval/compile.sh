#!/bin/sh
# Compile et lance tout. Second programme : un compilateur C++17 suffit. Premier programme : il faut CAPD (https://github.com/CAPDGroup/CAPD) ;
# donner le chemin de capd-config :  CAPD=/chemin/vers/capd-config sh compile.sh
# S'arrete avec un code d'erreur des qu'un programme n'imprime pas PROUVE.
set -e
cd "$(dirname "$0")"
python3 mots.py
lance(){ "./$1" boites.txt > "$1.neuf.log" || true; tail -1 "$1.neuf.log"; tail -1 "$1.neuf.log" | grep -q "^PROUVE ; 69 vols" || { echo "$1 : ECHEC"; exit 1; }; }
g++ -std=gnu++17 -O3 -march=native -ffp-contract=off -o preuve2 preuve2.cpp
lance preuve2
if [ -n "$CAPD" ]; then g++ preuve1.cpp -o preuve1 $("$CAPD" --cflags) $("$CAPD" --libs); lance preuve1; echo "Les deux programmes sont d'accord."; else echo "Second programme : verifie. Premier programme non lance (CAPD absent)."; fi
