#!/bin/sh
# telecharge CAPD, le compile, puis lance les preuves. Il faut git, cmake et g++ (Linux x86-64).
set -e
V=99f53fd7a6fb9087c9f83f7e1ce15c2fbcc138bb   # version utilisee ici (6.1.0)
[ -d CAPD ] || { git init -q CAPD && git -C CAPD fetch -q --depth 1 https://github.com/CAPDGroup/CAPD.git $V && git -C CAPD checkout -q FETCH_HEAD; }
mkdir -p CAPD/build && cd CAPD/build && cmake .. -DCMAKE_BUILD_TYPE=Release && make -j4 && cd ../..
CF=$(CAPD/build/bin/capd-config --cflags); LF=$(CAPD/build/bin/capd-config --libs)
g++ -O2 -c arrondi87.cpp -o arrondi87.o
g++ preuve_ld.cpp arrondi87.o -o preuve_ld $CF $LF
g++ preuve_capd.cpp -o preuve_capd $CF $LF
echo "=== A. masses egales, famille 12 (suite 1,2,3,3,2,3,3,2)"
./preuve_ld -0.96361463603026021 0.020785934143356517 1 -0.99176203312601829 2.101459183487719 2 2 3
echo "=== B. m3 = 1/2, suite 1,2,1,2... sans rien effacer"
M3=0.5 ./preuve_capd -0.317271768669505167 0.853781878302660164 2.150368 1 3e-9
echo "=== Autres familles, masses egales"
echo "--- 13 (la meme que 12 a renumerotation pres, un autre ballet)"
./preuve_ld -0.964082010986718307 0.0177496939687232548 1 0.363370 2.789095 2 3 3
echo "--- 1212"
./preuve_ld -0.964224351982459704 0.0207787076188218935 1 -0.991871022479307 2.10140793729384 2 1 3
echo "--- 1213"
./preuve_ld -0.962618638697406492 0.0272355114491833507 1 7.54268621779765e-05 2.48450577554014 1 3 3
echo "--- 121212"
./preuve_capd -0.130851530502745450 0.697627170742552982 3.821499 M 1e-9
echo "--- 121213"
./preuve_ld -0.96493714364428884 0.017742002758237837 1 -0.36328306602948046 2.7892143985330895 2 3 3
echo "--- 12121313"
./preuve_ld -0.965341412155788614 0.0159614854621449691 1 -0.994964110122128 2.5763438554364 3 1 3
echo "--- 12132123"
./preuve_ld -0.0745294638449883473 0.61686246029464864 1 -0.254233065972648 1.93900194476392 2 3 1
