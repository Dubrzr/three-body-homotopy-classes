(* Trois masses egales, moment cinetique nul, energie -h : la taille r, b = r'/2, z = r D'/D-4b, et leurs derivees. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Champ Flot Bloc4 Lien2 Aire Mono Ricc Croit. Open Scope R_scope.
Section D.
Variables (y:R->nat->R)(h a0 b0:R). Hypotheses (h0:0<h)(M:Mv7 y h a0 b0).
Definition rT t := ry (y t). Definition bT t := W1y (y t)/(12*ry (y t)). Definition zT t := ry (y t)*(D1y (y t)/Dy (y t))-4*bT t.
Definition VT t := Vy (y t). Definition ST t := Sy (y t).
Definition BT t := rT t*(bT t*bT t+h/2). Definition kT t := VT t-2*BT t. Definition NT t := 2*(ST t-VT t)+15/2*kT t.
Variable t:R. Hypothesis Ht : a0<=t<=b0.
Lemma rT0 : 0<rT t. Proof. exact (rp y h a0 b0 t M Ht). Qed.
Lemma EW : Wy (y t) = 3*(rT t*rT t). Proof. symmetry. exact (r2 y h a0 b0 t M Ht). Qed.
Lemma EW1 : W1y (y t) = 12*rT t*bT t. Proof. unfold bT,rT. pose proof rT0 as r0. unfold rT in r0. field. lra. Qed.
Lemma ET : T6y (y t) = 6*(VT t/rT t-h). Proof. rewrite (M_E y h a0 b0 t M Ht). unfold VT,Vy,rT. pose proof rT0 as r0. unfold rT in r0. field. lra. Qed.
Lemma EU : Uy (y t) = VT t/rT t. Proof. unfold VT,Vy,rT. pose proof rT0 as r0. unfold rT in r0. field. lra. Qed.
Lemma ES : S3y (y t) = ST t/(rT t*rT t*rT t). Proof. unfold ST,Sy,rT. pose proof rT0 as r0. unfold rT in r0. field. lra. Qed.
Lemma Dr : is_derive rT t (2*bT t).
Proof. eapply dval. exact (dr y h a0 b0 t M Ht). cbv beta. unfold bT. pose proof rT0 as r0. unfold rT in r0. field. lra. Qed.
Lemma Db : is_derive bT t ((kT t/2-BT t)/(rT t*rT t)).
Proof. pose proof rT0 as r0. unfold bT. eapply dval. apply (dmul (fun t => W1y (y t)) (fun t => /(12*ry (y t)))). apply dW1y. exact (M_D y h a0 b0 t M Ht). exact (M_c y h a0 b0 t M Ht). apply (dinv (fun t => 12*ry (y t))). apply (dmul (fun _ => 12) (fun t => ry (y t))). apply dcst. exact Dr. unfold rT in r0. lra.
 cbv beta. rewrite EW1,ET,EU. unfold kT,BT. change (ry (y t)) with (rT t). set (r := rT t) in *. set (b := bT t). set (V := VT t). clearbody r b V. field. lra. Qed.
Hypothesis D0 : Dy (y t)<>0.
Lemma ED1 : D1y (y t) = (zT t+4*bT t)*Dy (y t)/rT t. Proof. unfold zT. change (ry (y t)) with (rT t). pose proof rT0 as r0. field. split; lra. Qed.
Lemma Dz : is_derive zT t (-(rT t*(zT t*zT t)+2*(rT t*(bT t*zT t))+NT t+kT t/2)/(rT t*rT t)).
Proof. pose proof rT0 as r0. pose proof (id_aire (y t) (M_J y h a0 b0 t M Ht)) as Ia. pose proof (dDy y t (M_D y h a0 b0 t M Ht)) as DD. pose proof (dD1y y t (M_D y h a0 b0 t M Ht)) as DD1.
 unfold zT at 1. eapply dval. apply (dsub (fun t => ry (y t)*(D1y (y t)/Dy (y t))) (fun t => 4*bT t)). apply (dmul (fun t => ry (y t)) (fun t => D1y (y t)/Dy (y t))). exact Dr. apply (dmul (fun t => D1y (y t)) (fun t => /Dy (y t))). exact DD1. apply (dinv (fun t => Dy (y t))). exact DD. exact D0. apply (dmul (fun _ => 4) bT). apply dcst. exact Db.
 cbv beta. set (k0 := vp (y t)*vs (y t)-vq (y t)*vr (y t)) in *. assert (Ek: k0 = (W1y (y t)*D1y (y t)-2*T6y (y t)*Dy (y t))/(2*Wy (y t))). { apply Rmult_eq_reg_l with (2*Wy (y t)). rewrite Ia. field. rewrite EW. nra. rewrite EW. nra. }
 rewrite Ek,ED1,ES,EW1,ET,EW. unfold NT,kT,BT. change (ry (y t)) with (rT t). set (r := rT t) in *. set (b := bT t). set (z := zT t). set (V := VT t). set (S := ST t). set (D := Dy (y t)) in *. clearbody r b z V S D. field. repeat split; try exact D0; lra. Qed.
Lemma DB : is_derive BT t (bT t*kT t/rT t).
Proof. pose proof rT0 as r0. unfold BT at 1. eapply dval. apply (dmul rT (fun t => bT t*bT t+h/2)). exact Dr. apply (dadd (fun t => bT t*bT t) (fun _ => h/2)). apply (dmul bT bT); exact Db. apply dcst. cbv beta. unfold BT. set (r := rT t) in *. set (b := bT t). set (k := kT t). clearbody r b k. field. lra. Qed.
End D.
