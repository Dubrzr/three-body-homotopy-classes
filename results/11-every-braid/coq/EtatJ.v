(* L'etat au moment d'un alignement, corps 3 au milieu, energie -1, et moment j quelconque (j est la somme des moments des trois cotes, soit trois fois le moment cinetique). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Bouts Sym Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Miroir10.
Import ListNotations. Open Scope R_scope.
Definition Ej (w:v4) := /dD (/w K1) (/w K2).
Definition Omj (w:v4) (j:R) := j*Ej w/2.
Definition nuj (w:v4) (j:R) := nu6 w-j*j*Ej w/12.
Definition gaj (w:v4) (j:R) := nuj w j*Ej w.
Definition ccj (w:v4) (j:R) := sqrt (gaj w j).
Definition SJ (w:v4) (j:R) : etat := fun p o => let r1 := /w K1 in let r2 := /w K2 in match p,o with
 | A3,CX => -r1 | A3,CU => -ra w | A3,CV => ccj w j*(r1+(r2+r2))-Omj w j*r1 | A3,CG => w K1
 | A2,CX => r1+r2 | A2,CU => rb w+ra w | A2,CV => ccj w j*(r1+r1+r2)-ccj w j*(r1+(r2+r2))+Omj w j*(r1+r2) | A2,CG => g12 w
 | A1,CX => r2 | A1,CU => rb w | A1,CV => ccj w j*(r1+r1+r2)+Omj w j*r2 | A1,CG => w K2
 | _,CY => 0 end.
Definition sainj (w:v4) (j:R) := 0<w K1 /\ 0<w K2 /\ 0<gaj w j.
Lemma Ej0 w : 0<w K1 -> 0<w K2 -> 0<Ej w. Proof. intros a b. apply Rinv_0_lt_compat,dD0; now apply Rinv_0_lt_compat. Qed.
Lemma DEj w : 0<w K1 -> 0<w K2 -> dD (/w K1) (/w K2)*Ej w = 1. Proof. intros a b. unfold Ej. field. pose proof (dD0 _ _ (Rinv_0_lt_compat _ a) (Rinv_0_lt_compat _ b)). lra. Qed.
Lemma bon_SJ w j : 0<w K1 -> 0<w K2 -> bon (SJ w j).
Proof. intros H1 H2. pose proof (Rinv_0_lt_compat _ H1) as r1. pose proof (Rinv_0_lt_compat _ H2) as r2. split.
 - intros [| |]; cbn [SJ]; split; auto; try (field; lra). unfold g12. apply Rinv_0_lt_compat. lra. unfold g12. assert (/w K1+/w K2<>0) by lra. field. split; [|split]; lra.
 - cbn [SJ]. repeat split; ring. Qed.
Lemma typ_SJ w j : 0<w K1 -> 0<w K2 -> typ 3 (SJ w j).
Proof. intros H1 H2. pose proof (Rinv_0_lt_compat _ H1) as r1. pose proof (Rinv_0_lt_compat _ H2) as r2. split. unfold aire; cbn. ring. unfold ps; cbn. pose proof (Rmult_lt_0_compat _ _ r1 r2). lra. Qed.
Lemma mom_SJ w j : 0<w K1 -> 0<w K2 -> mom (SJ w j) = j.
Proof. intros a b. pose proof (DEj w a b) as D. unfold mom; cbn [SJ]. unfold Omj. set (E := Ej w) in *. unfold dD in D. set (u := /w K1) in *. set (v := /w K2) in *. set (c := ccj w j).
 transitivity (j*((u*u+(u*v+v*v))*E)). field. rewrite D. ring. Qed.
Lemma ene_SJ w j : 0<w K1 -> 0<w K2 -> 0<gaj w j -> ene (SJ w j) = -1.
Proof. intros H1 H2 G. pose proof (DEj w H1 H2) as D. assert (E: ccj w j*ccj w j = gaj w j) by (apply sqrt_sqrt; lra).
 assert (K: ccj w j*ccj w j*dD (/w K1) (/w K2) = nuj w j). { rewrite E. unfold gaj. rewrite Rmult_assoc,(Rmult_comm (Ej w)),D. ring. }
 unfold ene; cbn [SJ]. unfold Omj. unfold nuj,nu6 in K. unfold dD in K,D. set (c := ccj w j) in *. set (a := ra w) in *. set (b := rb w) in *. set (e := Ej w) in *. set (u := /w K1) in *. set (v := /w K2) in *. set (g := g12 w) in *.
 match goal with |- ?A/6-_ = _ => replace (A/6) with ((a*a+(a*b+b*b))/3+c*c*(u*u+(u*v+v*v))+j*j*e*((u*u+(u*v+v*v))*e)/12) by field end. rewrite K,D. lra. Qed.
Lemma daire_SJ w j : sainj w j -> daire (SJ w j)<0.
Proof. intros [a [b g]]. pose proof (Rinv_0_lt_compat _ a) as r1. pose proof (Rinv_0_lt_compat _ b) as r2. pose proof (sqrt_lt_R0 _ g) as C. fold (ccj w j) in C. unfold daire. cbn [SJ]. set (u := /w K1) in *. set (v := /w K2) in *.
 pose proof (Rmult_lt_0_compat _ _ C (Rmult_lt_0_compat _ _ r1 r1)). pose proof (Rmult_lt_0_compat _ _ C (Rmult_lt_0_compat _ _ r1 r2)). pose proof (Rmult_lt_0_compat _ _ C (Rmult_lt_0_compat _ _ r2 r2)). set (o := Omj w j).
 match goal with |- ?A<0 => replace A with (-(2*(ccj w j*(u*u))+2*(ccj w j*(u*v))+2*(ccj w j*(v*v)))) by ring end. lra. Qed.
Theorem normalJ y j : bon y -> typ 3 y -> mom y = j -> ene y = -1 -> daire y<0 -> 0<gaj (w0 y) j /\ exists c s, c^2+s^2 = 1 /\ y = rot c s (SJ (w0 y) j).
Proof. intros [HG [h1 [h2 [h3 h4]]]] [A0 T3] M0 E0 D0. destruct (HG A3) as [g3p g3]. destruct (HG A1) as [g1p g1]. destruct (HG A2) as [g2p g2].
 assert (e2: forall c, c<>CG -> y A2 c = y A1 c-y A3 c) by (intros [| | | |] Hc; try congruence; lra). pose proof (e2 CX ltac:(congruence)) as x2. pose proof (e2 CY ltac:(congruence)) as y2. pose proof (e2 CU ltac:(congruence)) as u2. pose proof (e2 CV ltac:(congruence)) as v2. clear e2 h1 h2 h3 h4.
 set (X3 := y A3 CX) in *. set (Y3 := y A3 CY) in *. set (U3 := y A3 CU) in *. set (V3 := y A3 CV) in *. set (X1 := y A1 CX) in *. set (Y1 := y A1 CY) in *. set (U1 := y A1 CU) in *. set (V1 := y A1 CV) in *.
 set (G3 := y A3 CG) in *. set (G1 := y A1 CG) in *. set (G2 := y A2 CG) in *. set (r1 := /G3). set (r2 := /G1). assert (r1p: 0<r1) by now apply Rinv_0_lt_compat. assert (r2p: 0<r2) by now apply Rinv_0_lt_compat.
 set (c := X1*G1). set (s := Y1*G1). assert (CS: c^2+s^2 = 1) by (rewrite <- g1; unfold c,s; ring). assert (eX1: X1 = r2*c) by (unfold c,r2; field; lra). assert (eY1: Y1 = r2*s) by (unfold s,r2; field; lra).
 assert (Pl: X3*s-Y3*c = 0). { unfold aire in A0. fold X3 Y3 in A0. rewrite x2,y2 in A0. unfold c,s. replace (X3*(Y1*G1)-Y3*(X1*G1)) with (G1*(X3*(Y1-Y3)-Y3*(X1-X3))) by ring. rewrite A0. ring. }
 set (la := X3*c+Y3*s). assert (eX3: X3 = la*c). { transitivity (X3*(c^2+s^2)). rewrite CS. ring. transitivity (la*c+s*(X3*s-Y3*c)). unfold la. ring. rewrite Pl. ring. }
 assert (eY3: Y3 = la*s). { transitivity (Y3*(c^2+s^2)). rewrite CS. ring. transitivity (la*s-c*(X3*s-Y3*c)). unfold la. ring. rewrite Pl. ring. }
 assert (la0: la<0). { unfold ps in T3. fold X3 Y3 X1 Y1 in T3. rewrite eX1,eY1,eX3,eY3 in T3. replace (la*c*(r2*c)+la*s*(r2*s)) with (la*r2*(c^2+s^2)) in T3 by ring. rewrite CS in T3. nra. }
 assert (la1: la = -r1). { assert (Q: la*la = r1*r1). { transitivity (la*la*(c^2+s^2)). rewrite CS. ring. transitivity (X3^2+Y3^2). rewrite eX3,eY3. ring. unfold r1. transitivity (G3^2*(X3^2+Y3^2)*(/G3*/G3)). field. lra. rewrite g3. ring. } nra. }
 set (a3 := U3*c+V3*s). set (b3 := V3*c-U3*s). set (a1 := U1*c+V1*s). set (b1 := V1*c-U1*s).
 assert (eU3: U3 = a3*c-b3*s) by (transitivity (U3*(c^2+s^2)); [rewrite CS; ring|unfold a3,b3; ring]). assert (eV3: V3 = a3*s+b3*c) by (transitivity (V3*(c^2+s^2)); [rewrite CS; ring|unfold a3,b3; ring]).
 assert (eU1: U1 = a1*c-b1*s) by (transitivity (U1*(c^2+s^2)); [rewrite CS; ring|unfold a1,b1; ring]). assert (eV1: V1 = a1*s+b1*c) by (transitivity (V1*(c^2+s^2)); [rewrite CS; ring|unfold a1,b1; ring]).
 set (w := w0 y). assert (w1: w K1 = G3) by reflexivity. assert (w2: w K2 = G1) by reflexivity.
 assert (Ra: ra w = -a3). { unfold ra. change (w K3) with (X3*U3+Y3*V3). rewrite w1,eX3,eY3,la1. replace (-r1*c*U3+-r1*s*V3) with (-r1*a3) by (unfold a3; ring). unfold r1. field. lra. }
 assert (Rb: rb w = a1). { unfold rb. change (w K4) with (X1*U1+Y1*V1). rewrite w2,eX1,eY1. replace (r2*c*U1+r2*s*V1) with (r2*a1) by (unfold a1; ring). unfold r2. field. lra. }
 pose proof (dD0 _ _ r1p r2p) as d0. set (e := /dD r1 r2). assert (De: dD r1 r2*e = 1) by (unfold e; field; lra). assert (eE: Ej w = e) by (unfold Ej,e; now rewrite w1,w2).
 assert (Mo: b1*(r1+(r2+r2))-b3*(r1+r1+r2) = j). { unfold mom in M0. fold X3 Y3 U3 V3 X1 Y1 U1 V1 in M0. rewrite x2,y2,u2,v2,eX3,eY3,eX1,eY1,eU3,eV3,eU1,eV1,la1 in M0.
   match type of M0 with ?t = j => replace t with ((c^2+s^2)*(b1*(r1+(r2+r2))-b3*(r1+r1+r2))) in M0 by ring end. rewrite CS in M0. lra. }
 set (o := j*e/2). set (k := (b1-o*r2)*/(r1+r1+r2)). assert (n1: r1+r1+r2<>0) by lra. assert (eb1: b1 = k*(r1+r1+r2)+o*r2) by (unfold k; field; lra).
 assert (eb3: b3 = k*(r1+(r2+r2))-o*r1). { apply Rmult_eq_reg_r with (r1+r1+r2); auto. assert (J2: j = 2*dD r1 r2*o) by (unfold o; replace (2*dD r1 r2*(j*e/2)) with (j*(dD r1 r2*e)) by field; rewrite De; ring).
   replace (b3*(r1+r1+r2)) with (b1*(r1+(r2+r2))-j) by (rewrite <- Mo; ring). rewrite J2,eb1. unfold dD. ring. }
 assert (eG2: G2 = g12 w). { unfold g12. rewrite w1,w2. fold r1 r2. assert (Q: (G2*(r1+r2))^2 = 1). { rewrite x2,y2,eX1,eY1,eX3,eY3,la1 in g2. rewrite <- g2. transitivity (G2^2*((r1+r2)^2*(c^2+s^2))). rewrite CS. ring. ring. }
   assert (0<G2*(r1+r2)) by (apply Rmult_lt_0_compat; lra). assert (Q1: G2*(r1+r2) = 1) by nra. apply Rmult_eq_reg_r with (r1+r2); [|lra]. rewrite Q1. field. lra. }
 assert (K2': k*k*dD r1 r2 = nuj w j). { unfold ene in E0. fold U3 V3 U1 V1 G3 G1 G2 in E0. rewrite u2,v2,eU3,eV3,eU1,eV1,eb1,eb3 in E0. unfold nuj,nu6. rewrite Ra,Rb,w1,w2,<- eG2,eE.
   assert (oo: o*o*dD r1 r2 = j*j*e/4). { unfold o. replace (j*e/2*(j*e/2)*dD r1 r2) with (j*j*e*(dD r1 r2*e)/4) by field. rewrite De. field. }
   match type of E0 with ?t = -1 => replace t with ((c^2+s^2)*((a3*a3-a3*a1+a1*a1)/3+k*k*dD r1 r2+o*o*dD r1 r2/3)-(G3+G2+G1)) in E0 by (unfold dD; field) end. rewrite CS,oo in E0. lra. }
 assert (Gm: gaj w j = k*k). { unfold gaj. rewrite eE,<- K2',Rmult_assoc,De. ring. }
 assert (k0: 0<k). { unfold daire in D0. fold X3 Y3 U3 V3 in D0. rewrite x2,y2,u2,v2,eX3,eY3,eX1,eY1,eU3,eV3,eU1,eV1,la1,eb1,eb3 in D0. match type of D0 with ?t<0 => replace t with (-(c^2+s^2)*(k*(r2*(r1+(r2+r2))+r1*(r1+r1+r2)))) in D0 by ring end. rewrite CS in D0.
   assert (0<r2*(r1+(r2+r2))+r1*(r1+r1+r2)) by (pose proof (Rmult_lt_0_compat _ _ r1p r2p); nra). nra. }
 split. rewrite Gm. now apply Rmult_lt_0_compat. exists c,s. split; auto. assert (Cc: ccj w j = k) by (unfold ccj; rewrite Gm; apply sqrt_square; lra). assert (Oo: Omj w j = o) by (unfold Omj,o; now rewrite eE).
 et; unfold rot; cbn [SJ]; rewrite ?Cc,?Oo,?Ra,?Rb,?w1,?w2; fold r1 r2; fold X3 Y3 U3 V3 X1 Y1 U1 V1 G3 G1 G2; rewrite ?x2,?y2,?u2,?v2; auto; try (rewrite eX3,la1; ring); try (rewrite eY3,la1; ring); try (rewrite eU3,eb3; ring); try (rewrite eV3,eb3; ring); try (rewrite eX1; ring); try (rewrite eY1; ring); try (rewrite eU1,eb1; ring); try (rewrite eV1,eb1; ring).
 - rewrite eX3,eX1,la1. ring. - rewrite eY3,eY1,la1. ring. - rewrite eU3,eU1,eb1,eb3. ring. - rewrite eV3,eV1,eb1,eb3. ring. Qed.
(* renverser le temps change le signe de j ; l'image dans un miroir jouee a l'envers le garde *)
Lemma Ej_RR w : Ej (RR w) = Ej w. Proof. unfold Ej. f_equal. unfold dD,RR. ring. Qed.
Lemma nu6_RR w : nu6 (RR w) = nu6 w. Proof. unfold nu6,ra,rb,g12. cbn [RR]. rewrite (Rplus_comm (/w K2)). set (g := /(/w K1+/w K2)). field. Qed.
Lemma gaj_RR w j : gaj (RR w) (-j) = gaj w j. Proof. unfold gaj,nuj. rewrite Ej_RR,nu6_RR. f_equal. f_equal. unfold Rdiv. ring. Qed.
Lemma ren_SJ w j : ren (SJ w j) = SJ (RR w) (-j).
Proof. assert (C: ccj (RR w) (-j) = ccj w j) by (unfold ccj; now rewrite gaj_RR). assert (O: Omj (RR w) (-j) = -Omj w j) by (unfold Omj; rewrite Ej_RR; field).
 et; unfold ren; cbn [SJ]; rewrite ?C,?O; unfold ra,rb,g12; cbn [RR]; try ring. f_equal. ring. Qed.
Lemma Ej_EE w : Ej (EE w) = Ej w. Proof. reflexivity. Qed.
Lemma nu6_EE w : nu6 (EE w) = nu6 w. Proof. unfold nu6,ra,rb,g12. cbn [EE]. set (g := /(/w K1+/w K2)). field. Qed.
Lemma gaj_EE w j : gaj (EE w) j = gaj w j. Proof. unfold gaj,nuj. now rewrite Ej_EE,nu6_EE. Qed.
Lemma mir_SJ w j : mir (SJ w j) = SJ (EE w) j.
Proof. assert (C: ccj (EE w) j = ccj w j) by (unfold ccj; now rewrite gaj_EE). assert (O: Omj (EE w) j = Omj w j) by reflexivity.
 et; unfold mir; cbn [SJ]; rewrite ?C,?O; unfold ra,rb,g12; cbn [EE]; ring. Qed.
Lemma sainj_RR w j : sainj w j -> sainj (RR w) (-j). Proof. intros [a [b c]]. split; [|split]; auto. now rewrite gaj_RR. Qed.
Lemma sainj_EE w j : sainj w j -> sainj (EE w) j. Proof. intros [a [b c]]. split; [|split]; auto. now rewrite gaj_EE. Qed.
Lemma SJ0 w : SJ w 0 = S6 w.
Proof. assert (G: gaj w 0 = gam w) by (unfold gaj,nuj,gam; fold (Ej w); f_equal; unfold Rdiv; ring). assert (C: ccj w 0 = cc w) by (unfold ccj,cc; now rewrite G). assert (O: Omj w 0 = 0) by (unfold Omj,Rdiv; ring). et; cbn [SJ S6]; rewrite ?C,?O; ring. Qed.
