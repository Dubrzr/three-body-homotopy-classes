(* Les tests sur une boite, et ce qu'ils demontrent *)
From Coq Require Import Reals ZArith Lra Lia Psatz Bool List. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot. Require Import Aff Form Reel. Import ListNotations.
Definition box := (big*big)%type.
Section Code. Local Open Scope bigZ_scope.
Definition UU := 4194304. Definition half := 2097152.
Definition mil (b:box) := BigZ.shiftr (fst b+snd b) 1.
Definition v0 b := mkT (mil b) (snd b-mil b) 0 0 0. Definition v1 b := mkT (mil b) 0 (snd b-mil b) 0 0. Definition v2 b := mkT (mil b) 0 0 (snd b-mil b) 0. Definition cst d := mkT d 0 0 0 0.
Definition g0 t := 0<=?tlo t. Definition gp t := 0<?tlo t.
Fixpoint ex {A} (f:A->bool) (l:list A) := match l with [] => false | a::l => if f a then true else ex f l end.
Definition carz (b:box) := if 0<=?fst b then fst b*fst b else 0.
(* a^2 <= bm/U impossible *)
Definition hors (bm:big) (a:box) := if 0<?fst a then bm*UU<?fst a*fst a else if snd a<?0 then bm*UU<?snd a*snd a else false.
Definition D1 := [1677721;1048576;503316;209715].
(* ---- a gauche *)
Definition Lg := [(763,50,0,1);(883,50,57,100);(679,25,6361,1000);(931,25,14993,1000);(119,2,93,2);(127,1,1749,8);(599,2,2021,2)].
Definition LgT := map (fun p => match p with (a,b,c,d) => (trat a b,trat c d) end) Lg.
Definition lig (C E1 base:T) (d:big) (p:T*T) := let sl := tadd (tmul (fst p) C) E1 in if g0 sl then g0 (tsub (tadd (tmul (cst d) sl) base) (tmul (snd p) C)) else false.
Definition violg (z2 wb m:big) := 8*m*(3*wb+m)*UU<=?z2*(half-m).
Fixpoint bisg n (z2 wb lo hi:big) := match n with O => lo | S n => let m := BigZ.shiftr (lo+hi) 1 in if violg z2 wb m then bisg n z2 wb m hi else bisg n z2 wb lo m end.
Definition kg (bw bZ:box) := let z2 := carz bZ in let d := bisg 10 z2 (snd bw) 0 half in if violg z2 (snd bw) d then if 0<=?d then d else 0 else 0.
Definition coeur_g (w:T) (d0:big) (f:F T) : bool := let C := fC f in if gp C then
  let base := tadd (tadd (tmul (trat 45 2) (tmul w C)) (tsc 3 (tmul w (f1 f)))) (f0 f) in
  if ex (lig C (f1 f) base d0) LgT then true else
  let e3 := tmul (trat 1 3) (fu f) in let p := tsub (tmul (trat 194 25) C) e3 in let r := tadd (tadd (tmul (trat 15 2) C) (f1 f)) e3 in
  if gp p then if gp r then let M := tmag (fz f) in let pr := tlo p*tlo r in ex (fun d1 => if 2*(M*M)*UU<=?pr*(half-d1) then ex (lig C (f1 f) base d1) LgT else false) D1 else false else false else false.
Definition tg (bw ba bZ:box) : bool := if hors (BigZ.shiftr (3*(UU-fst bw)) 1+1) ba then true else coeur_g (v0 bw) (kg bw bZ) (gaucheT (v0 bw) (v1 ba) (v2 bZ) (tent 1)).
(* ---- a droite *)
Definition Ld := [(75,16,125,32,375,64);(192,25,1024,125,48,5);(12,1,16,1,15,1);(507,25,4394,125,507,20);(48,1,128,1,60,1);(147,1,686,1,735,4)].
Definition LdT := map (fun p => match p with (a,b,c,d,e,f) => (trat a b,trat c d,trat e f) end) Ld.
Definition ligd (C mE E0 m2h u:T) (K:big) (S t:T) := let sl := tadd (tmul (tadd (tsc 2 S) m2h) C) mE in if g0 sl then g0 (tadd (tadd (tmul (cst K) sl) (tsc 2 (tmul (tsub (tmul u S) t) C))) E0) else false.
Definition lignes (C mE E0 m2h u m m2 m3:T) (K:big) := if ligd C mE E0 m2h u K (tmul (trat 97 25) m2) (tent 0) then true else if ligd C mE E0 m2h u K (tmul (trat 127 25) m2) (tmul (trat 57 200) m3) then true else
 ex (fun p => match p with (a,b,c) => ligd C mE E0 m2h u K (tsub a m2) (tadd (tsub b (tmul c m)) (tsc 3 m3)) end) LdT.
Definition viold (z2 ma mb K:big) := let ub := UU-ma in 8*K*(ub+K)*(mb*mb)<=?z2*(BigZ.shiftr ma 1-ub-K)*UU.
Fixpoint bisd n (z2 ma mb lo hi:big) := match n with O => lo | S n => let m := BigZ.shiftr (lo+hi) 1 in if viold z2 ma mb m then bisd n z2 ma mb m hi else bisd n z2 ma mb lo m end.
Definition kd (bm bZ:box) := let z2 := carz bZ in let d := bisd 10 z2 (fst bm) (snd bm) 0 UU in if viold z2 (fst bm) (snd bm) d then if 0<=?d then d else 0 else 0.
Definition coeur_d (bm:box) (m:T) (K0:big) (f:F T) : bool := let C := fC f in if gp C then
  let m2 := tsq m in let m3 := tmul m2 m in let u := tsub (tent 1) m in let mE := tmul m (f1 f) in let m2h := tmul (trat 15 2) m2 in
  if lignes C mE (f0 f) m2h u m m2 m3 K0 then true else
  let p := tadd (tmul (tmul (trat 194 25) m2) C) (fu f) in let r := tsub (tadd (tmul m2h C) mE) (fu f) in
  if gp p then if gp r then let M := tmag (fz f) in let pr := tlo p*tlo r in let hm := BigZ.shiftr (fst bm) 1 in ex (fun d1 => if 0<?hm-d1 then if 2*(snd bm*snd bm)*(M*M)<=?pr*(hm-d1)*UU then lignes C mE (f0 f) m2h u m m2 m3 (let k := d1-(UU-fst bm) in if 0<=?k then k else 0) else false else false) D1 else false else false else false.
Definition td (bm ba bZ:box) : bool := if hors (half+snd bm) ba then true else coeur_d bm (v0 bm) (kd bm bZ) (droiteT (v0 bm) (v1 ba) (v2 bZ) (tent 1)).
(* ---- loin : Z = 1, W petit *)
Definition carm t := tmag t*tmag t.
Definition coeur_gl (w Y:T) (f:F T) : bool := let C := fC f in if gp C then let CY := tmul C Y in
  let c0 := tadd (tadd (f0 f) (tsc 3 (tmul (tmul w Y) (f1 f)))) (tmul (tmul CY Y) (tsub (tmul (trat 45 2) w) (trat 21 10))) in let l := tadd (f1 f) (tmul (trat 74 5) CY) in if gp c0 then if g0 l then true else carm l<?30*tlo C*tlo c0 else false else false.
Definition tgl (bw ba bY:box) : bool := if hors (BigZ.shiftr (3*(UU-fst bw)) 1+1) ba then true else coeur_gl (v0 bw) (v2 bY) (gaucheT (v0 bw) (v1 ba) (tent 1) (v2 bY)).
Definition coeur_dl (m Y:T) (f:F T) : bool := let C := fC f in if gp C then let CY := tmul C Y in
  let c0 := tsub (f0 f) (tsc 4 (tmul CY Y)) in let l := tadd (tmul m (f1 f)) (tsc 6 CY) in if gp c0 then if g0 l then true else carm l<?24*tlo C*tlo c0 else false else false.
Definition tdl (bm ba bY:box) : bool := if hors (half+snd bm) ba then true else coeur_dl (v0 bm) (v2 bY) (droiteT (v0 bm) (v1 ba) (tent 1) (v2 bY)).
(* ---- decoupage *)
Fixpoint go (n:nat) (t:box->box->box->bool) (x y z:box) : bool := if t x y z then true else match n with O => false | S n =>
 let lx := snd x-fst x in let ly := BigZ.shiftr (snd y-fst y) 1 in let lz := (snd z-fst z)*UU/(UU+fst z) in
 if (ly<=?lx) && (lz<=?lx) then let m := mil x in if go n t (fst x,m) y z then go n t (m,snd x) y z else false
 else if lz<=?ly then let m := mil y in if go n t x (fst y,m) z then go n t x (m,snd y) z else false
 else let m := mil z in if go n t x y (fst z,m) then go n t x y (m,snd z) else false end.
End Code.
Definition inb (r:R) (b:box) := IZR (zz (fst b))<=r*U<=IZR (zz (snd b)).
Lemma et2 (u v:bool) : (if u then v else false) = true -> u = true /\ v = true. Proof. destruct u; auto; discriminate. Qed.
Theorem go_ok (t:box->box->box->bool) (Q:R->R->R->Prop) : (forall x y z, t x y z = true -> forall a b c, inb a x -> inb b y -> inb c z -> Q a b c) -> forall n x y z, go n t x y z = true -> forall a b c, inb a x -> inb b y -> inb c z -> Q a b c.
Proof. intros H n. induction n as [|n IH]; intros x y z G a b c Ha Hb Hc.
 { cbn [go] in G. destruct (t x y z) eqn:Tt. exact (H x y z Tt a b c Ha Hb Hc). discriminate G. }
 cbn [go] in G. destruct (t x y z) eqn:Tt. exact (H x y z Tt a b c Ha Hb Hc). clear Tt.
 assert (cut: forall r b (m:big), inb r b -> inb r (fst b,m) \/ inb r (m,snd b)). { intros r [lo hi] m [h1 h2]. unfold inb. cbn [fst snd] in *. destruct (Rle_dec (r*U) (IZR (zz m))). left; lra. right; lra. }
 revert G. cbv zeta. set (b1 := (_ && _)%bool). destruct b1; [|set (b2 := (_ <=? _)%bigZ); destruct b2]; intro G.
 - match type of G with (if ?u then _ else _) = true => apply et2 in G; destruct G as [G1 G] end. destruct (cut a x (mil x) Ha) as [K|K]; [apply (IH _ _ _ G1)|apply (IH _ _ _ G)]; auto.
 - match type of G with (if ?u then _ else _) = true => apply et2 in G; destruct G as [G1 G] end. destruct (cut b y (mil y) Hb) as [K|K]; [apply (IH _ _ _ G1)|apply (IH _ _ _ G)]; auto.
 - match type of G with (if ?u then _ else _) = true => apply et2 in G; destruct G as [G1 G] end. destruct (cut c z (mil z) Hc) as [K|K]; [apply (IH _ _ _ G1)|apply (IH _ _ _ G)]; auto. Qed.
Lemma ex_ok {A} (f:A->bool) l : ex f l = true -> exists a, In a l /\ f a = true.
Proof. induction l as [|a l IH]; cbn [ex]. discriminate. destruct (f a) eqn:E. exists a. split; auto. now left. intro H. destruct (IH H) as [b [h1 h2]]. exists b. split; auto. now right. Qed.
Lemma mil_b (b:box) : IZR (zz (fst b))+IZR (zz (snd b))-1<=2*IZR (zz (mil b))<=IZR (zz (fst b))+IZR (zz (snd b)).
Proof. unfold mil. rewrite BigZ.spec_shiftr,BigZ.spec_add. pose proof (sr (zz (fst b)+zz (snd b)) 1 ltac:(lia)) as H. change (zz 1%bigZ) with 1%Z. rewrite plus_IZR in H. change (IZR (2^1)) with 2 in H. split; [|lra].
 destruct H as [_ H]. set (m := Z.shiftr (zz (fst b)+zz (snd b)) 1) in *. assert (I: (zz (fst b)+zz (snd b) < 2*(m+1))%Z). { apply lt_IZR. rewrite mult_IZR,!plus_IZR. lra. } assert (J: (zz (fst b)+zz (snd b)-1 <= 2*m)%Z) by lia. apply IZR_le in J. rewrite mult_IZR,minus_IZR,plus_IZR in J. lra. Qed.
Lemma dir r (b:box) : inb r b -> exists d, Rabs d<=1 /\ r*U = IZR (zz (mil b))+IZR (zz (snd b-mil b)%bigZ)*d.
Proof. intros [h1 h2]. pose proof (mil_b b) as [m1 m2]. rewrite BigZ.spec_sub,minus_IZR. set (c := IZR (zz (mil b))) in *. set (h := IZR (zz (snd b))) in *. set (l := IZR (zz (fst b))) in *.
 destruct (Req_dec (h-c) 0) as [E|E]. exists 0. rewrite Rabs_R0. split; lra. assert (P: 0<h-c) by lra. exists ((r*U-c)/(h-c)). split; [|field; lra].
 apply Rabs_le. split; [apply (Rmult_le_reg_r (h-c))|apply (Rmult_le_reg_r (h-c))]; auto; unfold Rdiv; rewrite Rmult_assoc,Rinv_l by lra; lra. Qed.
Lemma z0R : IZR (zz 0%bigZ) = 0. Proof. reflexivity. Qed.
Lemma g0_ok dx dy dz r t : Rabs dx<=1 -> Rabs dy<=1 -> Rabs dz<=1 -> ok dx dy dz r t -> g0 t = true -> 0<=r.
Proof. intros a b c H K. apply (ok_lo dx dy dz a b c) in H. apply leb_ok in K. rewrite z0R in K. pose proof U0. nra. Qed.
Lemma gp_ok dx dy dz r t : Rabs dx<=1 -> Rabs dy<=1 -> Rabs dz<=1 -> ok dx dy dz r t -> gp t = true -> 0<r.
Proof. intros a b c H K. apply (ok_lo dx dy dz a b c) in H. apply ltb_ok in K. rewrite z0R in K. pose proof U0. nra. Qed.
Lemma cst_ok dx dy dz d : ok dx dy dz (IZR (zz d)/U) (cst d).
Proof. unfold ok,lin,li,cst. cbn [tc tx ty tz te]. rewrite z0R. pose proof U0. replace (IZR (zz d)/U*U-(IZR (zz d)+(0*dx+0*dy+0*dz))) with 0 by (field; lra). rewrite Rabs_R0. lra. Qed.
Lemma UUe : IZR (zz UU) = U. Proof. reflexivity. Qed.
Lemma halfe : IZR (zz half) = U/2. Proof. unfold U. change (IZR (zz half)) with 2097152. change (2^22)%Z with 4194304%Z. lra. Qed.
Lemma hors_ok bm ba a x : hors bm ba = true -> inb a ba -> a*a<=x -> x*U<=IZR (zz bm) -> False.
Proof. intros H [h1 h2] A B. pose proof U0 as u0. assert (P: (a*U)*(a*U)<=IZR (zz bm)*U) by (replace (a*U*(a*U)) with (a*a*U*U) by ring; apply Rmult_le_compat_r; [lra|]; apply Rle_trans with (x*U); [apply Rmult_le_compat_r; lra|exact B]).
 unfold hors in H. destruct (0<?fst ba)%bigZ eqn:E1.
 - apply ltb_ok in E1,H. rewrite z0R in E1. rewrite !BigZ.spec_mul,!mult_IZR,UUe in H. nra.
 - destruct (snd ba<?0)%bigZ eqn:E2; [|discriminate]. apply ltb_ok in E2,H. rewrite z0R in E2. rewrite !BigZ.spec_mul,!mult_IZR,UUe in H. nra. Qed.
Lemma carz_ok r b : inb r b -> 0<=IZR (zz (carz b))<=(r*U)*(r*U).
Proof. intros [h1 h2]. unfold carz. destruct (0<=?fst b)%bigZ eqn:E. apply leb_ok in E. rewrite z0R in E. rewrite BigZ.spec_mul,mult_IZR. nra. rewrite z0R. split. lra. apply Rle_0_sqr. Qed.
