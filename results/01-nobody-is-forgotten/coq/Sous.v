(* T < U : Psi0 >= 0 et la forme quadratique M2 >= 0, pour t1>=t2>0, t3>0 (coefficients tous positifs). *)
From Coq Require Import Reals ZArith List Bool Lra Lia Psatz Ring_polynom BinList.
Require Import Moteur Psi Donnees Elim Grand Reel. Import ListNotations. Open Scope R_scope.
Definition su (a b c:Z) : list Po := [padd (X 1) (X 2); X 2; X 3; Pc a; Pc b; Pc c].
Definition un (a b c:Z) : list Po := [X 1; X 2; X 3; Pc a; Pc b; Pc c].
Definition mat (g:Z->Z->Z->list Po) := let f := fun a b c => comp (g a b c) pM2 in let a := f 1%Z 0%Z 0%Z in let b := f 0%Z 1%Z 0%Z in let c := f 0%Z 0%Z 1%Z in
 (two a, two b, two c, psub (psub (f 1%Z 1%Z 0%Z) a) b, psub (psub (f 1%Z 0%Z 1%Z) a) c, psub (psub (f 0%Z 1%Z 1%Z) b) c).
Definition m1 := let '(a,b,c,d,e,f) := mat su in a.
Definition m12 := let '(a,b,c,d,e,f) := mat su in psub (pmul a b) (pmul d d).
Definition m123 := let '(a,b,c,d,e,f) := mat su in padd (psub (pmul a (psub (pmul b c) (pmul f f))) (pmul d (psub (pmul d c) (pmul f e)))) (pmul e (psub (pmul d f) (pmul b e))).
Definition fl := [false;true;true].
Lemma tM : (strict fl m1 && strict fl m12 && nonneg m123 && nonneg (comp (su 0 0 0) pP0))%bool = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
(* M2 est bien quadratique en P *)
Definition quad2 : Po := let '(a,b,c,d,e,f) := mat un in let x := X 4 in let y := X 5 in let z := X 6 in
 psub (two pM2) (padd (padd (padd (pmul a (pmul x x)) (pmul b (pmul y y))) (pmul c (pmul z z))) (two (padd (padd (pmul d (pmul x y)) (pmul e (pmul x z))) (pmul f (pmul y z))))).
Lemma tq : zero quad2 = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma bM2 : borne6 M2 = true. Proof. vm_compute; reflexivity. Qed.
Lemma bP0 : borne6 Psi0 = true. Proof. vm_compute; reflexivity. Qed.
Lemma sylv a b c d e f x y z : 0 < a -> 0 < a*c-e*e -> 0 <= a*(b*c-f*f)-d*(d*c-f*e)+e*(d*f-b*e) -> 0 <= a*x*x+b*y*y+c*z*z+2*d*x*y+2*e*x*z+2*f*y*z.
Proof. intros Ha Hm Hd. set (m := a*c-e*e) in *. set (D := a*(b*c-f*f)-d*(d*c-f*e)+e*(d*f-b*e)) in *. set (q := a*x*x+b*y*y+c*z*z+2*d*x*y+2*e*x*z+2*f*y*z).
 assert (I: a*m*q = m*(a*x+d*y+e*z)^2 + (m*z+(a*f-d*e)*y)^2 + a*D*y^2) by (unfold q,m,D; ring).
 assert (0 <= a*m*q). { rewrite I. pose proof (pow2_ge_0 (a*x+d*y+e*z)). pose proof (pow2_ge_0 (m*z+(a*f-d*e)*y)). pose proof (pow2_ge_0 y). assert (0<=m*(a*x+d*y+e*z)^2) by (apply Rmult_le_pos; lra). assert (0<=a*D*y^2) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra). lra. }
 assert (0 < a*m) by (apply Rmult_lt_0_compat; auto). destruct (Rle_or_lt 0 q); auto. exfalso. nra. Qed.
Section S.
Variables a b c x y z:R. Hypotheses (H1:0<b) (H2:b<=a) (H3:0<c).
Let r := st6 a b c x y z.
Definition fe (p q w:R) := re (st6 a b c p q w) M2.
Lemma ev_su p q w : ev [a-b;b;c] (comp (su p q w) pM2) = fe (IZR p) (IZR q) (IZR w).
Proof. rewrite comp_ok. unfold fe. rewrite <- ev6 by apply bM2. rewrite <- eM2. f_equal. unfold su,X,l6. cbn [map]. rewrite ev_add,!ev_var,!ev_c. cbn [BinList.nth]. simpl. f_equal. ring. Qed.
Lemma ev_un p q w : ev (l6 a b c x y z) (comp (un p q w) pM2) = fe (IZR p) (IZR q) (IZR w).
Proof. rewrite comp_ok. unfold fe. rewrite <- ev6 by apply bM2. rewrite <- eM2. f_equal. unfold un,X,l6. cbn [map]. rewrite !ev_var,!ev_c. reflexivity. Qed.
Lemma ok3 : ok fl [a-b;b;c]. Proof. unfold fl. repeat apply Forall2_cons; try apply Forall2_nil; split; intros; try lra; discriminate. Qed.
Theorem M2_pos : 0 <= re r M2.
Proof. pose proof tM as T. apply andb_prop in T as [T _]. apply andb_prop in T as [T T3]. apply andb_prop in T as [T1 T2].
 apply (strict_ok _ _ _ ok3) in T1. apply (strict_ok _ _ _ ok3) in T2. apply (nonneg_ok _ _ _ ok3) in T3.
 unfold m1,m12,m123,mat,two in *. cbv zeta in *. repeat (rewrite ?ev_add,?ev_sub,?ev_mul,?ev_c,?ev_su in * ).
 pose proof tq as Q. apply (zero_ok _ (l6 a b c x y z)) in Q. unfold quad2,mat,two in Q. cbv zeta in Q. repeat (rewrite ?ev_add,?ev_sub,?ev_mul,?ev_c,?ev_un in Q). unfold X in Q. rewrite !ev_var in Q. cbn [BinList.nth l6 jump List.hd List.tl] in Q.
 rewrite eM2,ev6 in Q by apply bM2. fold r in Q.
 set (A := fe 1 0 0) in *. set (B := fe 0 1 0) in *. set (C0 := fe 0 0 1) in *. set (D := fe 1 1 0) in *. set (E := fe 1 0 1) in *. set (F := fe 0 1 1) in *.
 assert (T2': 0 < (2*A)*(2*B)-(D-A-B)*(D-A-B)) by lra.
 assert (T3': 0 <= (2*A)*((2*C0)*(2*B)-(F-B-C0)*(F-B-C0))-(E-A-C0)*((E-A-C0)*(2*B)-(F-B-C0)*(D-A-B))+(D-A-B)*((E-A-C0)*(F-B-C0)-(2*C0)*(D-A-B))) by (eapply Rle_trans; [exact T3|apply Req_le; ring]).
 pose proof (sylv (2*A) (2*C0) (2*B) (E-A-C0) (D-A-B) (F-B-C0) x z y T1 T2' T3') as S.
 clearbody A B C0 D E F. set (W := re r M2) in *. clearbody W. change (IZR 2) with 2 in Q. lra. Qed.
Theorem Psi0_pos : 0 <= re r Psi0.
Proof. pose proof tM as T. apply andb_prop in T as [_ T]. apply (nonneg_ok _ _ _ ok3) in T. rewrite comp_ok in T.
 unfold r. rewrite <- ev6 by apply bP0. rewrite <- eP0. 
 (* Psi0 ne depend pas de P *)
 assert (D: dans 3 pP0 = true) by (vm_compute; reflexivity).
 rewrite (dans_ok _ _ _ _ D (ag3 a b c x y z)). rewrite (dans_ok pP0 3 _ [a;b;c] D) in T; auto.
 intros i Hi. unfold su,X. cbn [map]. rewrite ev_add,!ev_var. do 3 (destruct i; [simpl; try ring; reflexivity|]). lia. Qed.
End S.
