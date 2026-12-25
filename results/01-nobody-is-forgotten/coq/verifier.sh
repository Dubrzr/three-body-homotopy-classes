#!/bin/sh
# Recompile toute la preuve (Coq 8.18 et Coquelicot 3.x). Compter environ 20 minutes, dont 18 pour Grand.v.
set -e
for f in Moteur Mecanique Psi Donnees Elim Grand Reel Sous Forme2 Etats2 Limite2 Continu2 Mouvement2 Croissance2 Perm2 Taille2 Borne2 Bornee2 Loin2 Globale2 Final2 Suites2 Exemple Piege2; do
  echo "$(date +%T) $f.v"; coqc $f.v 2>/dev/null
done
echo "$(date +%T) termine"
