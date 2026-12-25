(* In English: the same statement for three bodies in the plane. A chain that starts at rest and ends in the escape region gives a motion that starts at
   rest, has the prescribed syzygies up to the time T, and from the time T on loses the body b = second name of fs (im3 ks0) (3 :: types of H). *)
(* Le meme enonce pour trois corps dans le plan : depart a l'arret, alignements dictes jusqu'a un instant T, puis un corps s'en va pour toujours. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Repos9 Miroir10 Boucle10 Reseau10 Tour11.
Require Import Evade14 Fini14 Chaine14. Import ListNotations. Open Scope R_scope.
Definition dist2 (q:mouvement) (i j:nat) (t:R) := (px q i t-px q j t)^2+(py q i t-py q j t)^2.
(* a partir de l'instant T, le corps k s'eloigne pour toujours, n'est plus jamais au milieu, et les deux autres restent a moins de 1 l'un de l'autre *)
Definition s_echappe (q:mouvement) (k:nat) (T:R) := forall t, T<=t -> ~type k q t /\ forall i j, lt2 i -> lt2 j -> i<>k -> j<>k -> i<>j -> dist2 q i j t<1 /\ (6+11/10*(t-T))^2<=dist2 q k i t.
Lemma parti_typ y D : 0<D -> parti y D -> aire y = 0 -> typ 1 y \/ typ 3 y.
Proof. intros D0 [B [G [a [b _]]]] A. pose proof B as [Bp [hx [hy _]]]. destruct (Bp A3) as [_ n3]. unfold typ. rewrite A. unfold aire in A. unfold ps. rewrite hx,hy in *. set (x3 := y A3 CX) in *. set (y3 := y A3 CY) in *. set (x2 := y A2 CX) in *. set (y2 := y A2 CY) in *.
 assert (x20: 0<x2) by lra. assert (E: x2*(x3*x2+y3*y2) = x3*(x2^2+y2^2)). { transitivity (x3*(x2^2+y2^2)-y2*(x3*y2-y3*x2)). ring. rewrite A. ring. }
 assert (F: x2*(x3*(x3+x2)+y3*(y3+y2)) = x3*(x2^2+y2^2)+x2*(x3^2+y3^2)). { transitivity (x3*(x2^2+y2^2)-y2*(x3*y2-y3*x2)+x2*(x3^2+y3^2)). ring. rewrite A. ring. }
 assert (S2: 0<x2^2+y2^2) by (pose proof (pow2_ge_0 y2); nra). destruct (Rtotal_order x3 0) as [q|[q|q]].
 - right. split; auto. assert (F2: x2^2*(x3*(x3+x2)+y3*(y3+y2)) = x3*(x3+x2)*(x2^2+y2^2)). { assert (y3x: y3*x2 = x3*y2) by lra. transitivity (x2^2*(x3*(x3+x2))+(y3*x2)*(y3*x2)+(y3*x2)*(x2*y2)). ring. rewrite y3x. ring. }
   assert (x3*(x3+x2)<0) by nra. assert (x3*(x3+x2)*(x2^2+y2^2)<0) by nra. assert (0<x2^2) by nra. nra.
 - exfalso. rewrite q in *. assert (y3 = 0) by nra. rewrite H in n3. replace (0^2+0^2) with 0 in n3 by ring. lra.
 - left. split; auto. assert (0<x3*(x2^2+y2^2)) by (apply Rmult_lt_0_compat; lra). nra. Qed.
Lemma parti_dist y D : 0<D -> parti y D -> (pX y 1-pX y 3)^2+(pY y 1-pY y 3)^2<1 /\ D^2<=(pX y 2-pX y 1)^2+(pY y 2-pY y 1)^2 /\ D^2<=(pX y 2-pX y 3)^2+(pY y 2-pY y 3)^2.
Proof. intros D0 [B [G [a [b _]]]]. pose proof B as [Bp [hx [hy _]]]. destruct (Bp A3) as [g3 n3].
 replace (pX y 1-pX y 3) with (y A3 CX) by (unfold pX; field). replace (pY y 1-pY y 3) with (y A3 CY) by (unfold pY; field). replace (pX y 2-pX y 1) with (y A2 CX) by (unfold pX; field). replace (pY y 2-pY y 1) with (y A2 CY) by (unfold pY; field). replace (pX y 2-pX y 3) with (y A1 CX) by (unfold pX; rewrite hx; field). replace (pY y 2-pY y 3) with (y A1 CY) by (unfold pY; rewrite hy; field).
 split; [|split].
 - assert (0<=y A3 CX^2+y A3 CY^2) by (pose proof (pow2_ge_0 (y A3 CX)); pose proof (pow2_ge_0 (y A3 CY)); lra). assert (1<y A3 CG^2) by nra. nra.
 - pose proof (pow2_ge_0 (y A2 CY)). assert (D^2<=y A2 CX^2) by (apply pow_incr; lra). lra.
 - pose proof (pow2_ge_0 (y A1 CY)). assert (D^2<=y A1 CX^2) by (apply pow_incr; lra). lra. Qed.
Lemma six_cas a b c i : six (a,b,c) -> lt2 i -> i = a \/ i = b \/ i = c. Proof. unfold six. simpl. intros S I. repeat (destruct S as [S|S]; [injection S as <- <- <-; destruct I as [->|[->| ->]]; auto|]). contradiction. Qed.
Lemma six_dis a b c : six (a,b,c) -> a<>b /\ b<>c /\ a<>c. Proof. unfold six. simpl. intro S. repeat (destruct S as [S|S]; [injection S as <- <- <-; repeat split; discriminate|]). contradiction. Qed.
Lemma cherche (tt:nat->R) n x : tt 0%nat<=x<=tt n -> (exists l, (l<=n)%nat /\ tt l = x) \/ exists l, (l<n)%nat /\ tt l<x<tt (S l).
Proof. induction n as [|n IH]; intro H. left. exists 0%nat. split. lia. lra. destruct (Rle_dec x (tt n)) as [q|q].
 - destruct (IH ltac:(lra)) as [[l [a b]]|[l [a b]]]. left. exists l. split; auto. right. exists l. split; auto.
 - destruct (Req_dec x (tt (S n))) as [e|e]. left. exists (S n). split; auto. right. exists n. split. lia. lra. Qed.
Section Mv.
Variables (tm:R)(cE cF:v4->v4)(NB:v4->v4->R->i5->R)(TB:R->R)(H:list lien).
Hypotheses (t0m:0<tm)(ML:maillon tm 3 cE (rC cE) NB TB)(RL:retourne tm 3 cE (rC cE) NB TB)(CH:chem tm (rC cE) H cF)(H0:H<>[])(HF:forall z, bx z -> crit (S6 (cF z))).
Variables (ks:list nat)(z:Z->v4)(s:Z->R). Hypotheses (Tk:tous2 ks)(HS:solch Z (fun l => l+1)%Z (fun l => lN (Chaine14.at_ tm cE NB TB H l)) z s).
Notation m := (length H). Notation KK := (3%nat::map lk H). Notation mu := (TB (s 0%Z)/2).
Definition lu := lets (im3 ks) KK.
Lemma K_tous : tous2 KK.
Proof. intros k [<-|K]. right; now right. rewrite in_map_iff in K. destruct K as [a [<- Ha]]. destruct (In_nth H a (dm tm cE) Ha) as [i [Hi E]]. destruct (nHb tm cE cF H CH i Hi) as [[_ F] _]. rewrite E in F. specialize (F (fun _ => 0) (fun _ => 0) 0). destruct a as [k g d N T]. cbn [lk lg ld lN lT] in *.
 (* le type d'un maillon vient d'un vol : on prend le point fixe de la chaine *) 
 pose proof (kn2 tm cE cF NB TB H ML CH H0 z s HS (S i)) as q. unfold kn' in q. rewrite at_p,E in q. exact q. Qed.
Lemma im3_app a b : tous2 a -> tous2 b -> im3 (a++b) = fs (im3 a) b.
Proof. intros Ha Hb. rewrite im3_fs by (intros x Hx; apply in_app_or in Hx; destruct Hx; auto). rewrite fs_app,<- (im3_fs a Ha). reflexivity. Qed.
Lemma lu_len : length lu = S m. Proof. unfold lu. rewrite lets_len. cbn [length]. now rewrite map_length. Qed.
Lemma lets_nth'' l : forall i s0, (i<length l)%nat -> nth i (lets s0 l) 0%nat = tiers3 (fs s0 (firstn (S i) l)).
Proof. induction l as [|x l IH]; intros i s0 K; simpl in K. lia. destruct i as [|i]. reflexivity. cbn [lets nth]. rewrite IH by lia. reflexivity. Qed.
Theorem mouvement_f : exists (q:mouvement) (Q:R->etat) (tau:nat->R), q = mv 1 Q /\ (forall A B, sol 1 Q A B) /\ Q (-mu) = act ks (S6 (cE (z 0%Z))) /\ solution_globale 1 1 1 q /\ arret q 0 /\ sens q 0<>0 /\ 0<tau 0%nat /\ (forall i, (i<m)%nat -> tau i<tau (S i)) /\
 (forall i, (i<=m)%nat -> type (nth i lu 0%nat) q (tau i)) /\ (forall t j, 0<=t<=tau m -> type j q t -> exists i, (i<=m)%nat /\ tau i = t /\ nth i lu 0%nat = j) /\ s_echappe q (let '(a,b,c) := fs (im3 ks) KK in b) (tau m).
Proof. destruct (suite_f tm cE cF NB TB H t0m ML RL CH H0 HF z s HS) as [G [c [a [G1 [G2 [G3 [G4 [G5 [G6 G7]]]]]]]]]. set (TT := Tn tm cE NB TB H s) in *. set (tt := tt6 TT) in *.
 pose proof (kn2 tm cE cF NB TB H ML CH H0 z s HS) as k2. pose proof (Tn1 tm cE cF NB TB H ML CH H0 z s HS) as T1. fold TT in T1. assert (t1: tt 1%nat = 2*mu). { unfold tt. simpl. unfold TT,Tn. simpl. field. } assert (mp: 0<mu) by (pose proof (T1 0%nat) as q; unfold TT,Tn in q; cbn in q; lra).
 assert (inc: forall l, tt l+tm<=tt (S l)) by (intro l; unfold tt; simpl; pose proof (T1 l); lra). assert (mon: forall i j, (i<=j)%nat -> tt i<=tt j) by (induction 1 as [|j _ IH]; [lra|pose proof (inc j); lra]).
 assert (Bo: forall t, bon (G t)) by (intro t; apply (G1 (t-1) (t+1)); lra). set (Q := fun t => act ks (G (mu+t))).
 assert (QS: forall A B, sol 1 Q A B). { intros A B. pose proof (sol_dec 1 G (mu+A) (mu+B) (-mu) (G1 _ _)) as q. replace (mu+A+-mu) with A in q by ring. replace (mu+B+-mu) with B in q by ring. unfold Q. replace (fun t => act ks (G (mu+t))) with (fun t => act ks (G (t- -mu))) by (apply functional_extensionality; intro; do 2 f_equal; ring). exact (act_sol ks _ _ _ q). }
 assert (Qb: forall t, bon (Q t)) by (intro t; apply act_bon,Bo). exists (mv 1 Q),Q,(fun i => tt (S i)-mu).
 assert (KT: tous2 KK) by exact K_tous. assert (Kf: forall i, tous2 (firstn i KK)) by (intros i x Hx; apply KT; rewrite <- (firstn_skipn i KK); apply in_or_app; now left).
 (* le type a l'alignement de rang l *)
 assert (ty: forall l, (1<=l<=S m)%nat -> typ (nth (l-1) lu 0%nat) (Q (tt l-mu))).
 { intros l Hl. unfold Q. replace (mu+(tt l-mu)) with (tt l) by ring. destruct (G4 l ltac:(lia)) as [c1 [a1 [cs1 E1]]]. fold tt in E1. rewrite E1,act_rot. apply typ_rot; auto. rewrite <- act_app. destruct (vol_n tm cE cF NB TB H ML CH H0 z s HS (l-1) ltac:(lia)) as [_ [_ [[w1 [w2 _]] _]]]. replace (S (l-1)) with l in w1,w2 by lia.
   unfold lu. rewrite lets_nth'' by (cbn [length]; rewrite map_length; lia). replace (S (l-1)) with l by lia. rewrite <- im3_app by auto. change (tiers3 (im3 (ks++firstn l KK))) with (im (ks++firstn l KK) 3). apply act_typ. intros x Hx. apply in_app_or in Hx. destruct Hx as [Hx|Hx]; [now apply Tk|now apply (Kf l)]. now apply bon_S6. now apply typ_S6. }
 split. reflexivity. split. exact QS. split. { unfold Q. replace (mu+-mu) with 0 by ring. now rewrite G2. }
 split. { destruct (cons G (-1) (mu+1) (G1 _ _) mu 0 ltac:(lra) ltac:(lra)) as [c1 c2]. destruct (vol_0 tm cE NB TB H ML z s HS) as [_ [[w1 [w2 w3]] _]]. apply globale_mv. exact QS. unfold Q. rewrite Rplus_0_r,act_mom,c1,G2 by apply Bo. apply mom_S6. unfold Q. rewrite Rplus_0_r,act_ene,c2,G2 by apply Bo. now apply ene_S6. }
 split. { apply nul_arret. unfold Q. rewrite Rplus_0_r. now apply nul_act. }
 split. { rewrite sens_aire. unfold Q. rewrite Rplus_0_r. intro A. apply act_aire in A; auto. apply (G5 0%nat mu). lia. fold tt. rewrite t1. unfold tt. simpl. lra. exact A. }
 split. rewrite t1. lra. split. { intros i Hi. pose proof (inc (S i)). lra. }
 split. { intros i Hi. apply type_typ. lra. apply Qb. pose proof (ty (S i) ltac:(lia)) as q. replace (S i-1)%nat with i in q by lia. exact q. }
 split.
 - intros t j Ht Hj. apply type_typ in Hj; [|lra|apply Qb]. assert (A: aire (G (mu+t)) = 0) by (apply (act_aire ks); auto; apply Hj). assert (t0z: tt 0%nat = 0) by reflexivity. destruct (cherche tt (S m) (mu+t) ltac:(lra)) as [[l [l1 l2]]|[l [l1 l2]]].
   + destruct l as [|i]. exfalso. lra. exists i. split. lia. split. lra. apply (typ_unique (Q t)); auto. pose proof (ty (S i) ltac:(lia)) as q. replace (S i-1)%nat with i in q by lia. replace (tt (S i)-mu) with t in q by lra. exact q.
   + exfalso. exact (G5 l (mu+t) l1 l2 A).
 - assert (E: fs (im3 ks) KK = im3 (ks++KK)) by (symmetry; now apply im3_app). rewrite E. set (L := ks++KK). assert (TL: tous2 L) by (intros x Hx; apply in_app_or in Hx; destruct Hx; auto). destruct (act_canon L TL) as [S6' _]. unfold im3 in *. set (a1 := im L 1) in *. set (b1 := im L 2) in *. set (c1 := im L 3) in *. cbv iota beta.
   destruct (six_dis _ _ _ S6') as [d1 [d2 d3]].
   intros t Ht. assert (Hg: tt (S m)<=mu+t) by lra. destruct (G7 (mu+t) Hg) as [y [e1 e2]]. fold tt in e2. replace (6+11/10*(mu+t-tt (S m))) with (6+11/10*(t-(tt (S m)-mu))) in e2 by ring. set (D := 6+11/10*(t-(tt (S m)-mu))) in *. assert (D0: 0<D) by (unfold D; lra). assert (By: bon y) by apply e2.
   assert (Ey: Q t = rot c a (act L y)) by (unfold Q,L; now rewrite e1,act_rot,act_app).
   split.
   + intro Hb. apply type_typ in Hb; [|lra|apply Qb]. rewrite Ey in Hb. apply typ_rot in Hb; auto. assert (A: aire y = 0) by (apply (act_aire L); auto; apply Hb). destruct (parti_typ y D D0 e2 A) as [q|q]; apply (act_typ L _ _ TL By) in q; pose proof (typ_unique _ _ _ (act_bon L y By) Hb q) as w; [exact (d1 (eq_sym w))|exact (d2 w)].
   + destruct (parti_dist y D D0 e2) as [p1 [p2 p3]].
     assert (P: forall j j', lt2 j -> lt2 j' -> dist2 (mv 1 Q) (im L j) (im L j') t = (pX y j-pX y j')^2+(pY y j-pY y j')^2).
     { intros j j' Hj Hj'. unfold dist2. rewrite !px_mv,!py_mv,Ey,!px_rot,!py_rot. destruct (act_pos L y j TL By Hj) as [u1 u2]. destruct (act_pos L y j' TL By Hj') as [u3 u4]. rewrite u1,u2,u3,u4. transitivity ((c^2+a^2)*((pX y j-pX y j')^2+(pY y j-pY y j')^2)). ring. rewrite G6. ring. }
     assert (l1: lt2 1) by now left. assert (l2: lt2 2) by (right; now left). assert (l3: lt2 3) by (right; now right).
     intros i j Hi Hj ib jb ij. destruct (six_cas _ _ _ i S6' Hi) as [ei|[ei|ei]]; [|contradiction|]; destruct (six_cas _ _ _ j S6' Hj) as [ej|[ej|ej]]; try contradiction; try (exfalso; congruence); rewrite ei,ej.
     * split. unfold a1,c1. rewrite P by auto. exact p1. unfold a1,b1. rewrite P by auto. exact p2.
     * split. unfold a1,c1. rewrite P by auto. replace ((pX y 3-pX y 1)^2+(pY y 3-pY y 1)^2) with ((pX y 1-pX y 3)^2+(pY y 1-pY y 3)^2) by ring. exact p1. unfold c1,b1. rewrite P by auto. exact p3. Qed.
End Mv.
