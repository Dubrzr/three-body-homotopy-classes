(* Resultat VI : energie et moment conserves ; un alignement d'energie -1 et de moment nul est, a une rotation pres, l'etat S6 de ses quatre coordonnees. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Bouts Sym Code6 Depart6 Vol6 Appli6 Norm6.
Import ListNotations. Open Scope R_scope.
Definition mom (y:etat) := (y A3 CX*y A3 CV-y A3 CY*y A3 CU)+(y A2 CX*y A2 CV-y A2 CY*y A2 CU)+(y A1 CX*y A1 CV-y A1 CY*y A1 CU).
Definition ene (y:etat) := (y A3 CU*y A3 CU+y A3 CV*y A3 CV+(y A2 CU*y A2 CU+y A2 CV*y A2 CV)+(y A1 CU*y A1 CU+y A1 CV*y A1 CV))/6-(y A3 CG+y A2 CG+y A1 CG).
Lemma cst0 (g:R->R) A B : (forall t, A<t<B -> is_derive g t 0) -> forall a b, A<a<B -> A<b<B -> g a = g b.
Proof. intros H a b Ha Hb. destruct (MVT_gen g a b (fun _ => 0)) as [c [_ E]].
 - intros x Hx. apply H. unfold Rmin,Rmax in Hx. destruct (Rle_dec a b); lra. - intros x Hx. apply continuity_pt_filterlim. apply (ex_derive_continuous g). exists 0. apply H. unfold Rmin,Rmax in Hx. destruct (Rle_dec a b); lra. - lra. Qed.
Lemma cons f A B : sol 1 f A B -> forall a b, A<a<B -> A<b<B -> mom (f a) = mom (f b) /\ ene (f a) = ene (f b).
Proof. intros H a b Ha Hb.
 assert (P2: forall (u v:R->R) t du dv l, is_derive u t du -> is_derive v t dv -> l = du*v t+u t*dv -> is_derive (fun t => u t*v t) t l). { intros u v t du dv l Hu Hv ->. evar_last. apply (is_derive_mult u v t du dv Hu Hv). intros; apply Rmult_comm. unfold plus,mult; simpl. ring. }
 assert (PL: forall (u v:R->R) t du dv l, is_derive u t du -> is_derive v t dv -> l = du+dv -> is_derive (fun t => u t+v t) t l). { intros u v t du dv l Hu Hv ->. apply (is_derive_plus u v t du dv Hu Hv). }
 assert (MI: forall (u v:R->R) t du dv l, is_derive u t du -> is_derive v t dv -> l = du-dv -> is_derive (fun t => u t-v t) t l). { intros u v t du dv l Hu Hv ->. apply (is_derive_minus u v t du dv Hu Hv). }
 split.
 - apply (cst0 (fun t => mom (f t)) A B); auto. intros t Ht. destruct (H t Ht) as [[_ [h1 [h2 [h3 h4]]]] D]. unfold mom.
   assert (Q: forall p, is_derive (fun t => f t p CX*f t p CV-f t p CY*f t p CU) t (f t p CX*champ 1 (f t) p CV-f t p CY*champ 1 (f t) p CU)). { intro p. eapply MI; [eapply P2; [apply D|apply D|reflexivity]|eapply P2; [apply D|apply D|reflexivity]|]. cbn [champ]. ring. }
   eapply PL; [eapply PL; [apply (Q A3)|apply (Q A2)|reflexivity]|apply (Q A1)|]. unfold champ,sg,cr. rewrite ?h1,?h2. field.
 - apply (cst0 (fun t => ene (f t)) A B); auto. intros t Ht. destruct (H t Ht) as [[_ [h1 [h2 [h3 h4]]]] D]. unfold ene.
   assert (Q: forall p, is_derive (fun t => f t p CU*f t p CU+f t p CV*f t p CV) t (2*(f t p CU*champ 1 (f t) p CU+f t p CV*champ 1 (f t) p CV))). { intro p. eapply PL; [eapply P2; [apply D|apply D|reflexivity]|eapply P2; [apply D|apply D|reflexivity]|]. ring. }
   eapply MI; [|eapply PL; [eapply PL; [apply (D A3 CG)|apply (D A2 CG)|reflexivity]|apply (D A1 CG)|reflexivity]|].
   { apply (is_derive_ext (fun t => /6*(f t A3 CU*f t A3 CU+f t A3 CV*f t A3 CV+(f t A2 CU*f t A2 CU+f t A2 CV*f t A2 CV)+(f t A1 CU*f t A1 CU+f t A1 CV*f t A1 CV)))). intro z. apply Rmult_comm. apply (is_derive_scal (fun t => f t A3 CU*f t A3 CU+f t A3 CV*f t A3 CV+(f t A2 CU*f t A2 CU+f t A2 CV*f t A2 CV)+(f t A1 CU*f t A1 CU+f t A1 CV*f t A1 CV))). eapply PL; [eapply PL; [apply (Q A3)|apply (Q A2)|reflexivity]|apply (Q A1)|reflexivity]. }
   unfold champ,sg,cr. rewrite ?h1,?h2,?h3,?h4. field. Qed.
Lemma mom_S6 w : mom (S6 w) = 0. Proof. unfold mom; cbn [S6]. ring. Qed.
Lemma ene_S6 w : 0<w K1 -> 0<w K2 -> 0<gam w -> ene (S6 w) = -1.
Proof. intros H1 H2 G. pose proof (Rinv_0_lt_compat _ H1) as r1. pose proof (Rinv_0_lt_compat _ H2) as r2. pose proof (dD0 _ _ r1 r2) as D0. assert (E: cc w*cc w = gam w) by (apply sqrt_sqrt; lra).
 assert (K: cc w*cc w*dD (/w K1) (/w K2) = nu6 w) by (rewrite E; unfold gam; field; lra). unfold ene; cbn [S6]. unfold nu6 in K. unfold dD in K. set (c := cc w) in *. set (a := ra w) in *. set (b := rb w) in *. set (u := /w K1) in *. set (v := /w K2) in *. set (g := g12 w) in *.
 replace ((-a*-a+c*(u+(v+v))*(c*(u+(v+v)))+((b+a)*(b+a)+(c*(u+u+v)-c*(u+(v+v)))*(c*(u+u+v)-c*(u+(v+v))))+(b*b+c*(u+u+v)*(c*(u+u+v))))/6) with ((a*a+(a*b+b*b))/3+c*c*(u*u+(u*v+v*v))) by field. rewrite K. lra. Qed.
Definition w0 (y:etat) : v4 := fun i => match i with K1 => y A3 CG | K2 => y A1 CG | K3 => rv y A3 | K4 => rv y A1 end.
Theorem normal y : bon y -> typ 3 y -> mom y = 0 -> ene y = -1 -> daire y<0 -> 0<gam (w0 y) /\ exists c s, c^2+s^2 = 1 /\ y = rot c s (S6 (w0 y)).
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
 assert (Mo: b1*(r1+(r2+r2)) = b3*(r1+r1+r2)). { unfold mom in M0. fold X3 Y3 U3 V3 X1 Y1 U1 V1 in M0. rewrite x2,y2,u2,v2,eX3,eY3,eX1,eY1,eU3,eV3,eU1,eV1,la1 in M0.
   match type of M0 with ?t = 0 => replace t with ((c^2+s^2)*(b1*(r1+(r2+r2))-b3*(r1+r1+r2))) in M0 by ring end. rewrite CS in M0. lra. }
 set (k := b1*/(r1+r1+r2)). assert (n1: r1+r1+r2<>0) by lra. assert (eb1: b1 = k*(r1+r1+r2)) by (unfold k; field; lra). assert (eb3: b3 = k*(r1+(r2+r2))). { apply Rmult_eq_reg_r with (r1+r1+r2); auto. rewrite <- Mo,eb1. ring. }
 assert (eG2: G2 = g12 w). { unfold g12. rewrite w1,w2. fold r1 r2. assert (Q: (G2*(r1+r2))^2 = 1). { rewrite x2,y2,eX1,eY1,eX3,eY3,la1 in g2. rewrite <- g2. transitivity (G2^2*((r1+r2)^2*(c^2+s^2))). rewrite CS. ring. ring. }
   assert (0<G2*(r1+r2)) by (apply Rmult_lt_0_compat; lra). assert (Q1: G2*(r1+r2) = 1) by nra. apply Rmult_eq_reg_r with (r1+r2); [|lra]. rewrite Q1. field. lra. }
 assert (K2': k*k*dD r1 r2 = nu6 w). { unfold ene in E0. fold U3 V3 U1 V1 G3 G1 G2 in E0. rewrite u2,v2,eU3,eV3,eU1,eV1,eb1,eb3 in E0. unfold nu6. rewrite Ra,Rb,w1,w2,<- eG2. unfold dD.
   match type of E0 with ?t = -1 => replace t with ((c^2+s^2)*((a3*a3-a3*a1+a1*a1)/3+k*k*(r1*r1+(r1*r2+r2*r2)))-(G3+G2+G1)) in E0 by field end. rewrite CS in E0. lra. }
 pose proof (dD0 _ _ r1p r2p) as d0. assert (Gm: gam w = k*k). { unfold gam. rewrite w1,w2. fold r1 r2. rewrite <- K2'. field. lra. }
 assert (k0: 0<k). { unfold daire in D0. fold X3 Y3 U3 V3 in D0. rewrite x2,y2,u2,v2,eX3,eY3,eX1,eY1,eU3,eV3,eU1,eV1,la1,eb1,eb3 in D0. match type of D0 with ?t<0 => replace t with (-(c^2+s^2)*(k*(r2*(r1+(r2+r2))+r1*(r1+r1+r2)))) in D0 by ring end. rewrite CS in D0.
   assert (0<r2*(r1+(r2+r2))+r1*(r1+r1+r2)) by (pose proof (Rmult_lt_0_compat _ _ r1p r2p); nra). nra. }
 split. rewrite Gm. now apply Rmult_lt_0_compat. exists c,s. split; auto. assert (Cc: cc w = k) by (unfold cc; rewrite Gm; apply sqrt_square; lra).
 et; unfold rot; cbn [S6]; rewrite ?Cc,?Ra,?Rb,?w1,?w2; fold r1 r2; fold X3 Y3 U3 V3 X1 Y1 U1 V1 G3 G1 G2; rewrite ?x2,?y2,?u2,?v2; auto; try (rewrite eX3,la1; ring); try (rewrite eY3,la1; ring); try (rewrite eU3,eb3; ring); try (rewrite eV3,eb3; ring); try (rewrite eX1; ring); try (rewrite eY1; ring); try (rewrite eU1,eb1; ring); try (rewrite eV1,eb1; ring).
 - rewrite eX3,eX1,la1. ring. - rewrite eY3,eY1,la1. ring. - rewrite eU3,eU1,eb1,eb3. ring. - rewrite eV3,eV1,eb1,eb3. ring. Qed.
