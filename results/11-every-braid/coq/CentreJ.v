(* Passe centrale seule, en boules minces : ou arrive le vol qui part d'un point donne. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Sym Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6 EtatJ CodeJ DepartJ LienJ AppliJ.
Import ListNotations. Open Scope R_scope.
Section C.
Variables P Sc : BigZ.t. Variable cz:pa->pa->BigZ.t. Variables iM : nat. Variables (N0:nat) (n10 m90 d60:BigZ.t).
Fixpoint trajc (hs:list (BigZ.t*BigZ.t)) (c:eb) : option eb := match hs with [] => Some c | h::hs => match pasc P Sc cz iM N0 n10 h c with Some c1 => trajc hs c1 | None => None end end.
Definition volcj (jB:bo) (W:i4->bo) (sB:bo) (V:vol6) : option eb := let x := prepj P Sc jB W in if prepokj P Sc x then match trajc (v_h0 V::v_hs V) (depj P Sc x) with Some c => finc P Sc cz iM N0 m90 d60 (v_hf V) sB c | None => None end else None.
(* un point de la carte A, coordonnees en boules *)
Definition cartB (A:pos) (aB:i4->bo) : i4->bo := tab4 (fun i => let t j := lin Sc 1 (ep A j) 1 (mul P Sc (ex Sc (re A i j)) (aB j)) 1 in plus Sc (ex Sc (ce A i)) (plus Sc (plus Sc (t K1) (t K2)) (plus Sc (t K3) (t K4)))).
Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z). Hypothesis Hcz : forall p q, IZR (zz (cz p q)) = cr 1 p q.
Hypotheses (Hn0:zz n10 = (3*Z.of_nat (S N0))%Z)(H90:zz m90 = (9^Z.of_nat (S N0))%Z)(H60:zz d60 = (6*Z.of_nat (S N0))%Z).
Notation inb := (inb P Sc). Notation dans := (dans P Sc).
Lemma trajc_ok hs : forall c c1 y, trajc hs c = Some c1 -> dans y c -> bon y -> dans (iter 1 hs y) c1 /\ bon (iter 1 hs y).
Proof. induction hs as [|[a b] hs IH]; intros c c1 y; cbn [trajc iter]. intro E. injection E as <-. auto. destruct (pasc P Sc cz iM N0 n10 (a,b) c) as [c'|] eqn:E; [|discriminate]. intros R0 H B.
 destruct (pasc_ok P Sc HS HP cz Hcz iM N0 n10 m90 d60 Hn0 H90 H60 a b c c' y E H B) as [H1 B1]. now apply (IH c'). Qed.
Theorem volcj_ok j jB w W s sB V y : inb j jB -> (forall i, inb (w i) (W i)) -> inb s sB -> volcj jB W sB V = Some y -> dans (Y 1 (hr (fst (v_hf V)) (snd (v_hf V))) (iter 1 (v_hs V) (saut 1 (hr (fst (v_h0 V)) (snd (v_h0 V))) (SJ w j))) s) y.
Proof. intros Hj HW Hs. unfold volcj. destruct (prepokj P Sc (prepj P Sc jB W)) eqn:K; [|discriminate]. destruct (trajc (v_h0 V::v_hs V) (depj P Sc (prepj P Sc jB W))) as [c|] eqn:E; [|discriminate]. intro F. destruct (depj_ok P Sc HS HP j jB Hj W K w HW) as [D [B _]].
 destruct (trajc_ok _ _ _ _ E D B) as [D1 B1]. destruct (v_h0 V) as [a b]. cbn [iter fst snd] in *. destruct (v_hf V) as [af bf]. exact (finc_ok P Sc HS HP cz Hcz iM N0 n10 m90 d60 Hn0 H90 H60 af bf sB c y _ s F D1 Hs). Qed.
Lemma cartB_ok A a aB : (forall j, (0<=zz (ep A j))%Z) -> (forall j, inb (a j) (aB j)) -> forall i, inb (carte P A a i) (cartB A aB i).
Proof. intros He Ha i. unfold cartB. rewrite tab4_ok. cbv zeta. assert (T: forall j, inb (IZR (zz (re A i j))/un P*(ta (ep A) j*a j)) (lin Sc 1 (ep A j) 1 (mul P Sc (ex Sc (re A i j)) (aB j)) 1)).
 { intro j. pose proof (mul_ok P Sc HS HP _ _ _ _ (ex_ok P Sc HS HP (re A i j)) (Ha j)) as m. pose proof (lin_ok P Sc HS HP 1%bigZ (ep A j) 1%bigZ _ _ 1%bigZ ltac:(discriminate) (He j) eq_refl m) as q.
   replace (IZR (zz (re A i j))/un P*(ta (ep A) j*a j)) with (IZR (zz 1%bigZ)/IZR (2^zz (ep A j))*(IZR (zz 1%bigZ)*(IZR (zz (re A i j))/un P*a j))/IZR (zz 1%bigZ)). exact q. change (zz 1%bigZ) with 1%Z. unfold ta. field. split. apply not_0_IZR. apply Z.pow_nonzero; [lia|apply He]. pose proof (un0 P HP). lra. }
 unfold carte,s4. apply plus_ok; auto. now apply ex_ok. replace (IZR (zz (re A i K1))/un P*(ta (ep A) K1*a K1)+IZR (zz (re A i K2))/un P*(ta (ep A) K2*a K2)+IZR (zz (re A i K3))/un P*(ta (ep A) K3*a K3)+IZR (zz (re A i K4))/un P*(ta (ep A) K4*a K4))
   with ((IZR (zz (re A i K1))/un P*(ta (ep A) K1*a K1)+IZR (zz (re A i K2))/un P*(ta (ep A) K2*a K2))+(IZR (zz (re A i K3))/un P*(ta (ep A) K3*a K3)+IZR (zz (re A i K4))/un P*(ta (ep A) K4*a K4))) by ring.
 apply plus_ok; auto; apply plus_ok; auto. Qed.
End C.
(* ---- produit de vecteurs du plan : les angles s'ajoutent ---- *)
Definition cmu (u v:R*R) : R*R := (fst u*fst v-snd u*snd v,fst u*snd v+snd u*fst v).
Definition cp (l:list (R*R)) (u:R*R) : R*R := fold_left cmu l u.
Lemma cp_angle l : forall angs ph r, Forall2 (fun xy a => exists x0, fst xy = x0*cos a /\ snd xy = x0*sin a) l angs -> exists r', cp l (r*cos ph,r*sin ph) = (r'*cos (fold_left Rplus angs ph),r'*sin (fold_left Rplus angs ph)).
Proof. induction l as [|v l IH]; intros angs ph r H; inversion H as [|? a ? angs' [x0 [e1 e2]] H']; subst; cbn [cp fold_left]. now exists r. destruct v as [x y]. cbn [fst snd] in e1,e2. subst x y. unfold cmu at 2. cbn [fst snd].
 replace (r*cos ph*(x0*cos a)-r*sin ph*(x0*sin a)) with (r*x0*cos (ph+a)) by (rewrite cos_plus; ring). replace (r*cos ph*(x0*sin a)+r*sin ph*(x0*cos a)) with (r*x0*sin (ph+a)) by (rewrite sin_plus; ring). apply (IH angs' (ph+a) (r*x0) H'). Qed.
