(* Les inegalites de forme : conclusion pour tous les triplets *)
From Coq Require Import Reals ZArith Lra Lia Psatz Bool List. From Bignums Require Import BigZ. Require Import Aff Forme Forme2. Import ListNotations. Open Scope R_scope.
Notation RR x := (IZR (zz x)).
Lemma psi_p s : 0<s -> 0<=psiR s. Proof. intro H. unfold psiR. apply Rlt_le,Rdiv_lt_0_compat. lra. apply Rmult_lt_0_compat. lra. apply Rmult_lt_0_compat; lra. Qed.
Lemma chi_p s : 0<s -> 0<=chiR s. Proof. intro H. unfold chiR. assert (0<s*s) by now apply Rmult_lt_0_compat. assert (0<s*s*s) by now apply Rmult_lt_0_compat. apply Rlt_le,Rdiv_lt_0_compat. lra. apply Rmult_lt_0_compat. lra. apply Rmult_lt_0_compat; lra. Qed.
Lemma comb_p f t s1 s2 s3 : (forall s, 0<s -> 0<=f s) -> 0<s1 -> 0<s2 -> 0<s3 -> 0<=comb f t s1 s2 s3.
Proof. intros F A B C. unfold comb. pose proof (F _ A). pose proof (Rmult_le_pos _ _ (Rle_0_sqr t) (F _ B)) as X. pose proof (Rmult_le_pos _ _ (Rle_0_sqr (1-t)) (F _ C)) as Y. unfold Rsqr in *. lra. Qed.
Lemma et2 (u v:bool) : (if u then v else false) = true -> u = true /\ v = true. Proof. destruct u; auto; discriminate. Qed.
Lemma ou2 (u v:bool) : (if u then true else v) = true -> u = true \/ v = true. Proof. destruct u; auto. Qed.
Theorem essai_ok n pos (e t:b2) : essai n pos e t = true -> forall x y, in2 x e -> in2 y t -> Qf n pos x y.
Proof. intros T x y [X1 X2] [Y1 Y2] x0 y0 Cn Cp s1 s2 s3 S1 S2 S3 E1 E2 E3. pose proof q0 as Q0. unfold essai in T. cbv zeta in T. set (el := fst e) in *. set (eh := snd e) in *. set (tl := fst t) in *. set (th := snd t) in *. clearbody el eh tl th.
 apply et2 in T. destruct T as [G T]. apply andb_prop in G. destruct G as [G G3]. apply andb_prop in G. destruct G as [G1 G2]. apply leb_ok in G1,G2,G3. rewrite bmz,Qq in G3. change (RR 0%bigZ) with 0 in *. change (RR 2%bigZ) with 2 in G3.
 assert (W2: RR (ml tl tl)<=y*y*q<=RR (mu th th)) by (split; [apply ml_ok; lra|apply mu_ok; lra]). assert (Qt: RR (Q-tl)%bigZ = q-RR tl) by now rewrite bsz,Qq. assert (Qh: RR (Q-th)%bigZ = q-RR th) by now rewrite bsz,Qq.
 assert (W3: RR (ml (Q-th) (Q-th))<=(1-y)*(1-y)*q<=RR (mu (Q-tl) (Q-tl))) by (split; [apply ml_ok; rewrite ?Qh; lra|apply mu_ok; rewrite ?Qt; lra]).
 assert (L2: RR (ml tl el)<=y*x*q) by (apply ml_ok; lra). assert (U2: y*x*q<=RR (mu th eh)) by (apply mu_ok; lra). assert (L3: RR (ml (Q-th) el)<=(1-y)*x*q) by (apply ml_ok; rewrite ?Qh; lra). assert (U3: (1-y)*x*q<=RR (mu (Q-tl) eh)) by (apply mu_ok; rewrite ?Qt; lra).
 apply ou2 in T. destruct T as [T|T].
 { exfalso. apply ltb_ok in T. rewrite !bmz,!baz,!bmz,Qh,Qq in T. change (RR 3%bigZ) with 3 in T. change (RR 2%bigZ) with 2 in T. set (a := RR el) in *. set (b := RR th) in *. clearbody a b.
   assert (A1: a*a<=(x*q)*(x*q)) by (apply Rmult_le_compat; lra). assert (A2: q*q+b*b+(q-b)*(q-b)<=(1+y*y+(1-y)*(1-y))*(q*q)). { assert (0<=(b-y*q)*(q-y*q-b)) by (apply Rmult_le_pos; lra). lra. }
   assert (A3: a*a*(q*q+b*b+(q-b)*(q-b))<=((x*q)*(x*q))*((1+y*y+(1-y)*(1-y))*(q*q))). { apply Rmult_le_compat; auto. apply Rle_0_sqr. pose proof (Rle_0_sqr q). pose proof (Rle_0_sqr b). pose proof (Rle_0_sqr (q-b)). unfold Rsqr in *. lra. }
   assert (q4: 0<q*q*(q*q)) by (apply Rmult_lt_0_compat; now apply Rmult_lt_0_compat). assert (A4: x*x*(1+y*y+(1-y)*(1-y))*(q*q*(q*q))<=3/2*(q*q*(q*q))) by (apply Rmult_le_compat_r; lra). lra. }
 apply ou2 in T. destruct T as [T|T].
 { destruct pos; [discriminate|]. exfalso. apply ltb_ok in T. rewrite bmz,bsz,Qq in T. change (RR 9%bigZ) with 9 in T. specialize (Cp eq_refl). assert (1/9*q<=(1-x)*q) by (apply Rmult_le_compat_r; lra). lra. }
 apply et2 in T. destruct T as [G T]. pose proof (comb_p psiR y s1 s2 s3 psi_p S1 S2 S3) as cp. pose proof (comb_p chiR y s1 s2 s3 chi_p S1 S2 S3) as cc.
 destruct pos; cbn [sg] in *.
 - apply andb_prop in G. destruct G as [g1 g2]. apply ltb_ok in g1,g2. rewrite Qq in g1,g2.
   refine (fin_ok n x y s1 s2 s3 el eh _ _ _ _ _ _ _ G1 (conj X1 X2) _ W2 W3 _ _ _ x0 cp cc T). lra.
   + apply (ev_ok el eh x s1); auto; lra.
   + apply (ev_ok _ _ (-(y*x)) s2); auto; rewrite ?boz; lra.
   + apply (ev_ok _ _ (-((1-y)*x)) s3); auto; rewrite ?boz; lra.
 - apply ltb_ok in G. rewrite Qq in G. assert (0<=y*x) by (apply Rmult_le_pos; lra). assert (0<=(1-y)*x) by (apply Rmult_le_pos; lra).
   refine (fin_ok n x y s1 s2 s3 el eh _ _ _ _ _ _ _ G1 (conj X1 X2) _ W2 W3 _ _ _ x0 cp cc T). lra.
   + apply (ev_ok _ _ (-x) s1); auto; rewrite ?boz; lra.
   + apply (ev_ok _ _ (y*x) s2); auto; try lra. assert (0<=RR (ml tl el)); [|lra]. unfold ml. rewrite BigZ.spec_div. apply IZR_le. apply Z.div_pos. rewrite BigZ.spec_mul. apply Z.mul_nonneg_nonneg; apply le_IZR; auto. reflexivity.
   + apply (ev_ok _ _ ((1-y)*x) s3); auto; try lra. assert (0<=RR (ml (Q-th) el)); [|lra]. unfold ml. rewrite BigZ.spec_div. apply IZR_le. apply Z.div_pos. rewrite BigZ.spec_mul. apply Z.mul_nonneg_nonneg; apply le_IZR; auto. rewrite Qh. lra. reflexivity. Qed.
