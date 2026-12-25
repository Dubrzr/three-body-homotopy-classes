(* Le manege tourne vraiment quand le moment n'est pas nul : on enferme un tour entier, a j = 2^-100, dans des boules minuscules, et l'angle total n'est pas nul. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Sym Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 Boucle10 Vers9 Don9 VP0 VP1 VP2 VP3 VP4 VP5 VP6 VP7 Atlas9 EtatJ CodeJ DepartJ LienJ AppliJ VolsJ AngleJ TourJ VolJ MaillonJ ChaineJ BoucleJ ContJ CentreJ DonL.
Import ListNotations.
Section Calcul.
Local Open Scope bigZ_scope.
Definition PL_ : BigZ.t := 220. Definition ScL_ : BigZ.t := 196. Definition dL_ : BigZ.t := 96. Definition NL_ : nat := 66. Definition nL10_ : BigZ.t := 201. Definition mL90_ : BigZ.t := BigZ.pow 9 67. Definition dL60_ : BigZ.t := 402.
Definition volP (i:nat) : vol6 := nth i [vP0;vP1;vP2;vP3;vP4;vP5;vP6;vP7] vP0.
Definition sgP (i:nat) : bool := nth i [true;false;true;true;true;true;true;true] true.
Definition exL (m:BigZ.t) : bo := ex ScL_ m.
Definition jL (s:bool) : bo := exL (let u := BigZ.shiftl 1 (PL_-100) in if s then u else -u).
Definition q4 (a:BigZ.t*BigZ.t*BigZ.t*BigZ.t) : i4->BigZ.t := let '(a,b,c,d) := a in fun i => match i with K1=>a|K2=>b|K3=>c|K4=>d end.
Definition swq (f:i4->BigZ.t) : i4->BigZ.t := fun i => match i with K1=>f K3|K2=>f K4|K3=>f K1|K4=>f K2 end.
Definition coL (s:bool) (i:nat) : i4->BigZ.t := if s then q4 (nth i tabP q4z) else match i with O => swq (q4 (nth 0 tabP q4z)) | 8%nat => swq (q4 (nth 8 tabP q4z)) | S i => q4 (nth i tabM q4z) end.
Definition tpL (s:bool) (i:nat) : BigZ.t := nth i (if s then tpsP else tpsM) 0.
Definition posL (i:nat) : pos := monte dL_ (posP9 i).
Definition passeL (s:bool) (i:nat) (r:BigZ.t) : option eb := let V := volP i in
  volcj PL_ ScL_ czS iM_ NL_ nL10_ mL90_ dL60_ (jL s) (cartB PL_ ScL_ (posL i) (fun k => elarg ScL_ (exL (coL s i k)) r)) (plus ScL_ (exL (BigZ.shiftl (v_s V) dL_)) (lin ScL_ 1 (v_ls V) 1 (elarg ScL_ (exL (tpL s i)) r) 1)) V.
Definition res0 (s:bool) (i:nat) (y:eb) : i5->bo := let a := arrB PL_ ScL_ (v_k (volP i)) y in let c := cartB PL_ ScL_ (posL (S i)) (fun k => exL (coL s (S i) k)) in
  fun l => match l with F1 => moins ScL_ (a F1) (c K1) | F2 => moins ScL_ (a F2) (c K2) | F3 => moins ScL_ (a F3) (c K3) | F4 => moins ScL_ (a F4) (c K4) | F5 => a F5 end.
Definition eta1 : BigZ.t := 130. (* l'erreur du raccord est plus petite que 2^-130 *)
Definition petit (x:BigZ.t) : bool := BigZ.leb (BigZ.abs x) (BigZ.shiftl 1 PL_).
Definition verif1 (s:bool) (i:nat) : bool := et4 (fun k => petit (coL s i k)) && petit (tpL s i) && match passeL s i 0 with None => false | Some y => let r := res0 s i y in et5 (fun l => BigZ.leb (dev6 (v_C (volP i) l) 0 r) (BigZ.shiftl 1 (PL_+kc_-eta1))) end.
Definition rhoL : BigZ.t := BigZ.shiftl 1 (PL_-eta1+6).
Definition pointL (s:bool) (i:nat) : option (bo*bo) := match passeL s i rhoL with None => None | Some y => let X := y A2 CX in let Y := y A2 CY in if posb X || posb (opp X) then Some (X,if s then Y else opp Y) else None end.
Definition cmB (u v:bo*bo) : bo*bo := (moins ScL_ (mul PL_ ScL_ (fst u) (fst v)) (mul PL_ ScL_ (snd u) (snd v)),plus ScL_ (mul PL_ ScL_ (fst u) (snd v)) (mul PL_ ScL_ (snd u) (fst v))).
Definition ordL : list (bool*nat) := [(true,0);(true,1);(true,2);(true,3);(true,4);(true,5);(true,6);(true,7);(false,7);(false,6);(false,5);(false,4);(false,3);(false,2);(false,1);(false,0)]%nat.
Fixpoint prodL (l:list (bool*nat)) (u:bo*bo) : option (bo*bo) := match l with [] => Some u | (s,i)::l => match pointL s i with None => None | Some v => prodL l (cmB u v) end end.
Definition finL : option (bo*bo) := prodL ordL (exL (BigZ.shiftl 1 PL_),exL 0).
Definition nonnul (o:option (bo*bo)) : bool := match o with None => false | Some u => posb (snd u) || posb (opp (snd u)) end.
Definition tourne_ok : bool := nonnul finL.
End Calcul.
