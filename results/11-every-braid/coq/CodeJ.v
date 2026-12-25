(* Calculs d'un vol quand l'ensemble tourne un peu : le moment j est dans une boule minuscule. Memes pas que Code6, seul l'etat de depart change ; on certifie en plus le signe des trois abscisses a l'arrivee. Aucune preuve ici. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Num Suite Code Bouts Code6.
Import ListNotations. Local Open Scope bigZ_scope.
Section C.
Variables P Sc : BigZ.t.
Notation mul := (mul P Sc). Notation plus := (plus Sc). Notation moins := (moins Sc).
Definition sur (k:BigZ.t) (B:bo) := lin Sc 1 0 1 B k.
Record prej := Prej { q6:pre; qj:bo; qE:bo; qO:bo; qc2:bo; qc:bo }.
Definition prepj (jB:bo) (W:i4->bo) : prej := let x := prep P Sc W in let E := invb P Sc (pD x) in let je := mul jB E in let c2 := moins (pc2 x) (sur 12 (mul je je)) in Prej x jB E (sur 2 je) c2 (racb P Sc c2).
Definition prepokj (x:prej) := prepok P Sc (q6 x) && posb (qc2 x) && posb (qc x) && posb (mul (pD (q6 x)) (deux Sc (qc x))).
Definition depj (y:prej) : eb := let x := q6 y in let r1 := pr1 x in let r2 := pr2 x in let c := qc y in let O := qO y in let v13 := mul c (plus r1 (deux Sc r2)) in let v23 := mul c (plus (deux Sc r1) r2) in
  tab (fun p o => match p,o with A3,CX => opp r1 | A3,CU => opp (pa' x) | A3,CV => moins v13 (mul O r1) | A3,CG => pw x K1
    | A2,CX => pr3 x | A2,CU => plus (pb x) (pa' x) | A2,CV => plus (moins v23 v13) (mul O (pr3 x)) | A2,CG => pg3 x
    | A1,CX => r2 | A1,CU => pb x | A1,CV => plus v23 (mul O r2) | A1,CG => pw x K2 | _,CY => z0 end).
Definition penj (y:prej) (iE:bo) (d:i4->bo) : eb := let x := q6 y in let g1 := pw x K1 in let g2 := pw x K2 in let r1 := pr1 x in let r2 := pr2 x in let a := pa' x in let b := pb x in let c := qc y in let O := qO y in
  let R1 := opp (mul (mul r1 r1) (d K1)) in let R2 := opp (mul (mul r2 r2) (d K2)) in let R3 := plus R1 R2 in let G3 := opp (mul (mul (pg3 x) (pg3 x)) R3) in
  let A := plus (mul (pw x K3) (d K1)) (mul g1 (d K3)) in let B := plus (mul (pw x K4) (d K2)) (mul g2 (d K4)) in
  let dD := plus (plus (mul (deux Sc r1) R1) (plus (mul r1 R2) (mul r2 R1))) (mul (deux Sc r2) R2) in let dK := plus (plus (mul (deux Sc a) A) (plus (mul a B) (mul b A))) (mul (deux Sc b) B) in
  let dE := opp (mul (mul (qE y) (qE y)) dD) in let dO := sur 2 (mul (qj y) dE) in
  let dN := moins (moins (plus (d K1) (plus (d K2) G3)) (tiers Sc dK)) (sur 12 (mul (mul (qj y) (qj y)) dE)) in let C := mul (moins dN (mul (qc2 y) dD)) iE in
  let V13 := plus (mul C (plus r1 (deux Sc r2))) (mul c (plus R1 (deux Sc R2))) in let V23 := plus (mul C (plus (deux Sc r1) r2)) (mul c (plus (deux Sc R1) R2)) in
  tab (fun p o => match p,o with A3,CX => opp R1 | A3,CU => opp A | A3,CV => moins V13 (plus (mul dO r1) (mul O R1)) | A3,CG => d K1
    | A2,CX => R3 | A2,CU => plus B A | A2,CV => plus (moins V23 V13) (plus (mul dO (pr3 x)) (mul O R3)) | A2,CG => G3
    | A1,CX => R2 | A1,CU => B | A1,CV => plus V23 (plus (mul dO r2) (mul O R2)) | A1,CG => d K2 | _,CY => z0 end).
Definition ipenj (y:prej) := invb P Sc (mul (pD (q6 y)) (deux Sc (qc y))).
(* signe de l'abscisse du cote p a l'arrivee, quand le corps k est au milieu et que l'axe a tourne de moins (true) ou de plus (false) d'un quart de tour *)
Definition sgk (k:nat) (p:pa) : bool := match k with 1%nat => true | 2%nat => match p with A2 => true | _ => false end | _ => match p with A3 => true | _ => false end end.
Definition signe (b:bool) (x:bo) : bool := if b then posb x else posb (opp x).
Definition signes (k:nat) (sg:bool) (y:eb) : bool := signe (Bool.eqb sg (sgk k A3)) (y A3 CX) && signe (Bool.eqb sg (sgk k A2)) (y A2 CX) && signe (Bool.eqb sg (sgk k A1)) (y A1 CX).
End C.
Section Lien.
Variables P Sc : BigZ.t. Variable cz : pa->pa->BigZ.t. Variables (iM iD:nat) (N0:nat) (n10 m90 d60:BigZ.t) (N:nat) (n1 m9 d6:BigZ.t).
Variables (jB:bo) (A A':pos) (V:vol6) (sg:bool).
Definition centrej := prepj P Sc jB (tab4 (fun i => ex Sc (ce A i))).
Definition largej := prepj P Sc jB (tab4 (fun i => mk Sc (ce A i) (z4 (fun j => BigZ.succ (BigZ.shiftr (BigZ.abs (re A i j)) (ep A j)))))).
Definition vol_calcj : option ((i5->bo)*(i4->i5->bo)*(i5->bo)) := let x0 := centrej in let xb := largej in
  if prepokj P Sc x0 && prepokj P Sc xb && et4 (fun j => BigZ.leb 0 (ep A j)) && BigZ.leb 0 (v_ls V) && BigZ.leb (v_ls V) P then let c0 := depj P Sc x0 in let iE := ipenj P Sc xb in let D0 := tab4 (fun j => penj P Sc xb iE (fun i => ex Sc (re A i j))) in
    match etape P Sc (ep A) cz iM iD N0 n10 N n1 (al0 P Sc) (v_h0 V) c0 D0 with None => None | Some (c1,D1) =>
    match trajet P Sc (ep A) cz iM iD N0 n10 N n1 (v_hs V) c1 D1 with None => None | Some (c,D) => let st := boite Sc (ep A) c D in let sB := mk Sc (v_s V) (BigZ.shiftl 1 (P-v_ls V)) in
    match finc P Sc cz iM N0 m90 d60 (v_hf V) (ex Sc (v_s V)) c, fin4 P Sc cz iM iD N m9 d6 (v_hf V) sB (v_k V) st D, finc P Sc cz iM N m9 d6 (v_hf V) sB st with
    | Some y0, Some (M,Ms), Some yb => if signes (v_k V) sg yb then let r := arrB P Sc (v_k V) y0 in Some (tabF (fun i => match i with F1 => moins Sc (r F1) (ex Sc (ce A' K1)) | F2 => moins Sc (r F2) (ex Sc (ce A' K2)) | F3 => moins Sc (r F3) (ex Sc (ce A' K3)) | F4 => moins Sc (r F4) (ex Sc (ce A' K4)) | F5 => r F5 end),M,Ms) else None
    | _,_,_ => None end end end
  else None.
Variables (kc L kb:BigZ.t).
Definition lienj_ok : bool := match vol_calcj with Some (r0,M,Ms) => contracte P A A' V kc L r0 M Ms && inversible V kc kb && (BigZ.leb 0 kc && BigZ.leb 0 kb && BigZ.leb 0 L && et4 (fun j => BigZ.leb (ep A j) L) && et4 (fun j => BigZ.leb 0 (ep A' j) && BigZ.leb (ep A' j) L) && BigZ.leb (v_ls V) L) | None => false end.
End Lien.
