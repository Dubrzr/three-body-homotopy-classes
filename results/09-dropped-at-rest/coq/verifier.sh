#!/bin/bash
# Compile tout, dans l'ordre, dans un dossier neuf. Il faut Coq (version 8.18 ou voisine) ; environ une heure et demie a deux heures sur un coeur.
set -e
t0=$(date +%s)
for m in $(cat ordre_total.txt); do t=$(date +%s); coqc -R . "" $m.v > $m.log 2>&1 || { echo "$m REFUSE"; tail -5 $m.log; exit 1; }; echo "$m accepte $(( $(date +%s)-t )) s"; done
echo "TOUT EST ACCEPTE en $(( $(date +%s)-t0 )) s"
cat ChuteLibre9.log DicteeLibre9.log Bornes9.log Continuum9.log Sensible9.log Nombre9.log Expo9.log Dense9.log Univers9.log
