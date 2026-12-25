#!/bin/sh
# Recompile toute la preuve des deux ballets (Coq 8.18, coq-bignums 9.0, Coquelicot 3.4). Environ 25 minutes sur deux coeurs.
# Le dossier du premier theoreme doit etre deja compile ; il est cherche dans ../../01-nobody-is-forgotten/coq (ou dans $T1)
set -e
T1=${T1:-../../01-nobody-is-forgotten/coq}
[ -f "$T1/Suites2.vo" ] || { echo "Compilez d'abord $T1 (sh verifier.sh)"; exit 1; }
for f in Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Certif Chaine Sym Enum Ballet DonS DonD; do echo "$(date +%T) $f.v"; coqc -R "$T1" "" $f.v 2>/dev/null; done
echo "$(date +%T) calculs : $(ls Cal*.v | wc -l) tranches"; ls Cal*.v | xargs -P ${COEURS:-2} -I{} sh -c 'coqc {} 2>/dev/null || { echo "REFUSE {}"; exit 255; }'
for f in ExisteS ExisteD BalletS BalletD; do echo "$(date +%T) $f.v"; coqc -R "$T1" "" $f.v 2>/dev/null; done
echo "$(date +%T) termine : les deux theoremes sont acceptes"
