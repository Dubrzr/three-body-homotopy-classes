#!/bin/bash
# Compiles the proof of result XI, then prints the axioms used by its two theorems (AllBraids.v and EveryBraid.v).
# Compile result X first: bash ../../10-every-family/coq/verify.sh -j 4
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
# One file at a time: bash verify.sh        On several cores (needs make): bash verify.sh -j 4
cd "$(dirname "$0")" || exit 1
X=../../10-every-family/coq
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
[ -f $X/AllFamilies.vo ] || { echo "Compile result X first: bash $X/verify.sh -j 4"; exit 1; }
fin() { rm -f AllBraids.vo EveryBraid.vo; for f in AllBraids EveryBraid; do coqc -R $X "" -R . "" $f.v || { echo "NOT ACCEPTED: $f"; exit 1; }; done; }
if [ "$1" = "-j" ]; then
  command -v make >/dev/null || { echo "make was not found: install it, or run this script without -j."; exit 1; }
  coq_makefile -f _CoqProject -o CoqMakefile && make -f CoqMakefile -j "${2:-2}" || { echo "NOT ACCEPTED: see the message above"; exit 1; }
  fin; echo "ALL ACCEPTED"; exit 0
fi
t0=$(date +%s)
for m in $(cat order.txt); do
  t=$(date +%s); coqc -R $X "" -R . "" "$m.v" > "$m.log" 2>&1 || { echo "$m NOT ACCEPTED"; tail -5 "$m.log"; exit 1; }
  echo "$m accepted, $(( $(date +%s)-t )) s"
done
fin; echo "ALL ACCEPTED in $(( $(date +%s)-t0 )) s"
