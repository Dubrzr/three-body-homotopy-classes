(* Question 7 : le tube qui part de la sortie du bloc mince. Condition de fin : la taille croit vite (v^2 >= 6,47). Aucune preuve ici. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Gen1 Gen2 Gen3 Gen4 Prog Champ Poly Poly2 Pas Loc Tub. Import ListNotations. Open Scope bigZ_scope.
Definition feu7 {n} (s:etat n) : bool := let B := boite 6 s in let x i := nt i B in
 let A := tdot 6 [x 0%nat;x 2%nat;x 4%nat] [x 1%nat;x 3%nat;x 5%nat] in
 let r1 := tdot 6 [x 2%nat;x 4%nat] [x 2%nat;x 4%nat] in let r2 := tdot 6 [x 0%nat;x 4%nat] [x 0%nat;x 4%nat] in let r3 := tdot 6 [x 0%nat;x 2%nat] [x 0%nat;x 2%nat] in
 let J := tdot 6 [r1;r2;r3] [r1;r2;r3] in let A2 := tdot 6 [A] [A] in
 BigZ.ltb (sup (tsc (-1) A)) 0 && BigZ.leb (sup (tsu (tsc 22326 J) (tsc 100 (tdot 6 [A2] [A2])))) 0 && BigZ.leb (sup J) (1048576*Un).
Definition tub7 (j:nat) (sg:bool) (v0 v1 g0 g1:Z) (a:arbre 4) : bool := match tubdep 6 5 j sg v0 v1 g0 g1 with Some s => verif feu7 (fun _ => false) a s | None => false end.
