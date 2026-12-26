(* Les formules de l'horloge, ecrites une seule fois pour les reels et pour les formes affines.  gauche : B <= 3/2, w = 1-2B/3.  droite : B >= 3/2, m = 1/(2B-2).  (Z:W) coordonnees homogenes. *)
From Coq Require Import Reals ZArith Lra Lia Psatz Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot. Require Import Aff.
Definition bind {A B:Type} (e:A) (f:A->B) := f e.
Notation "x <- e ;; f" := (bind e (fun x => f)) (at level 100, e at next level, right associativity).
Record F (A:Type) := mkF { fC:A; f1:A; fu:A; fz:A; f0:A }. Arguments mkF {A}. Arguments fC {A}. Arguments f1 {A}. Arguments fu {A}. Arguments fz {A}. Arguments f0 {A}.
Section G. Variable A:Type. Variables add sub mul quo:A->A->A. Variable sq:A->A. Variable sc:big->A->A. Variable ent:big->A. Variable rat:big->big->A.
Infix "+" := add. Infix "-" := sub. Infix "*" := mul. Local Notation un := (ent 1%bigZ).
Definition gaucheG (w a Z W:A) : F A :=
  B <- rat 3%bigZ 2%bigZ*(un-w) ;; AA <- sq a ;; q <- B-AA ;; Z2 <- sq Z ;; W2 <- sq W ;; n <- sc 9%bigZ W2 ;; s <- quo n (Z2+n) ;; x <- un-s ;; t2 <- un-sc 2%bigZ s ;; y <- un+s*t2 ;;
  A0 <- rat 439%bigZ 500%bigZ-rat 4%bigZ 25%bigZ*w ;; A1 <- rat 19%bigZ 100%bigZ+rat 17%bigZ 100%bigZ*w ;; v <- rat 37%bigZ 100%bigZ*w ;; aZ <- a*Z ;; aW <- aZ*W ;; P <- q*W2+sq (Z+a*W) ;; gz <- A0+A1*y ;; e0 <- A0-un ;; xt <- x*t2 ;; AW <- AA*W2 ;; BW <- B*W2 ;;
  C <- rat 3%bigZ 2%bigZ*W2+A0*(Z2-BW)+A1*(Z2*xt-sc 4%bigZ (aW*(s*x))-y*BW)-sc 2%bigZ (v*(aW+AW)) ;;
  E1 <- P*(W*(rat 37%bigZ 150%bigZ*AA-rat 1%bigZ 2%bigZ*(v+gz))+(rat 8%bigZ 75%bigZ-rat 17%bigZ 150%bigZ*x)*aZ) ;;
  eu <- P*(rat 3%bigZ 2%bigZ*W2-rat 37%bigZ 100%bigZ*(sc 2%bigZ aW+(sc 3%bigZ AA-q)*W2)) ;;
  ez <- P*(Z*(e0+A1*xt)+sc 2%bigZ (a*W*(e0+A1*sq x))) ;;
  mkF C E1 eu ez (w*eu+Z*ez).
Definition droiteG (m a Z W:A) : F A :=
  u <- un-m ;; b <- rat 1%bigZ 2%bigZ+m ;; AA <- sq a ;; Q <- b-AA ;; m2 <- sq m ;; Z2 <- sq Z ;; W2 <- sq W ;; n <- sc 9%bigZ (m2*m*W2) ;; s <- quo n (Z2+n) ;; x <- un-s ;; t2 <- un-sc 2%bigZ s ;; y <- un+s*t2 ;;
  A0 <- rat 439%bigZ 500%bigZ+u*(rat 2%bigZ 5%bigZ+rat 7%bigZ 25%bigZ*u) ;; A1 <- rat 19%bigZ 100%bigZ-u*(rat 11%bigZ 25%bigZ-rat 13%bigZ 50%bigZ*u) ;; d <- rat 37%bigZ 50%bigZ+rat 34%bigZ 25%bigZ*u ;; v <- u*d ;;
  aZ <- a*Z ;; aW <- m*aZ*W ;; mA <- m2*AA*W2 ;; Q2 <- Q*W2 ;; t <- Z+m*(a*W) ;; tt <- sq t ;; ph <- tt+Q2 ;; mQ <- m2*Q2 ;; p <- tt+mQ ;; gz <- A0+A1*y ;; h <- A0+A1*x ;; e0 <- A0-un ;; xt <- x*t2 ;; AmW <- m*AA*W ;; m1 <- un+m ;;
  C <- rat 3%bigZ 2%bigZ*W2+A0*(Z2-mA-Q2)+A1*(Z2*xt-sc 4%bigZ (aW*(s*x))-y*(mA+Q2))-sc 2%bigZ (v*(aW+mA)) ;;
  E1 <- W2*(sc 3%bigZ (a*t)-sc 4%bigZ (Q*(aZ*h-v*AmW)))+ph*m*(sc 2%bigZ ((rat 2%bigZ 5%bigZ+rat 14%bigZ 25%bigZ*u-(rat 11%bigZ 25%bigZ-rat 13%bigZ 25%bigZ*u)*x)*aZ-(rat 37%bigZ 50%bigZ+rat 68%bigZ 25%bigZ*u)*AmW)-rat 1%bigZ 2%bigZ*((v+gz)*W)) ;;
  br <- aW*h-v*mA-gz*(Z2+aW)+v*mQ-ph ;;
  eu <- p*(W2+m1*(AA*W2)-d*(sc 2%bigZ aW+sc 3%bigZ mA-mQ))+m1*Q2*br ;;
  ez <- p*(Z*(e0+A1*xt)+sc 2%bigZ (m*(a*W)*(e0+A1*sq x))) ;;
  mkF C E1 eu ez (u*eu+Z*ez).
End G.
Definition rsc (k:big) (r:R) := IZR (zz k)*r. Definition rent (k:big) := IZR (zz k). Definition rrat (n d:big) := IZR (zz n)/IZR (zz d).
Definition gaucheR := gaucheG R Rplus Rminus Rmult Rdiv (fun x => x*x) rsc rent rrat. Definition droiteR := droiteG R Rplus Rminus Rmult Rdiv (fun x => x*x) rsc rent rrat.
Definition gaucheT := gaucheG T tadd tsub tmul tquo tsq tsc tent trat. Definition droiteT := droiteG T tadd tsub tmul tquo tsq tsc tent trat.
Section Sens.
Variables dx dy dz : R. Hypothesis Hx : Rabs dx <= 1. Hypothesis Hy : Rabs dy <= 1. Hypothesis Hz : Rabs dz <= 1.
Notation "r ~ t" := (ok dx dy dz r t) (at level 70).
Definition okF (f:F R) (g:F T) := fC f ~ fC g /\ f1 f ~ f1 g /\ fu f ~ fu g /\ fz f ~ fz g /\ f0 f ~ f0 g.
Lemma rel_bind (e:R) (e':T) f g : e ~ e' -> (forall x y, x = e -> x ~ y -> okF (f x) (g y)) -> okF (bind e f) (bind e' g). Proof. intros H K. unfold bind. now apply K. Qed.
Ltac so := match goal with
 | H : ok dx dy dz ?r ?t |- ok dx dy dz ?r ?t => exact H
 | |- ok dx dy dz (?a+?b) (tadd _ _) => apply (add_ok dx dy dz); so
 | |- ok dx dy dz (?a-?b) (tsub _ _) => apply (sub_ok dx dy dz); so
 | |- ok dx dy dz _ (tsq _) => apply (sq_ok dx dy dz Hx Hy Hz); so
 | |- ok dx dy dz (?a*?b) (tmul _ _) => apply (mul_ok dx dy dz Hx Hy Hz); so
 | |- ok dx dy dz _ (tsc _ _) => apply (sc_ok dx dy dz); so
 | |- ok dx dy dz _ (tent _) => apply (ent_ok dx dy dz)
 | |- ok dx dy dz _ (trat _ _) => apply (rat_ok dx dy dz); reflexivity
 end.
Ltac pas := match goal with |- okF (bind _ _) (bind _ _) => idtac end; apply rel_bind; [cbv beta; so|let x := fresh "r" in let y := fresh "t" in let E := fresh "E" in intros x y E ?; cbv beta].
Lemma gauche_ok w a Z W tw ta tZ tW : 0<Z*Z+9*(W*W) -> w ~ tw -> a ~ ta -> Z ~ tZ -> W ~ tW -> okF (gaucheR w a Z W) (gaucheT tw ta tZ tW).
Proof. intros P0 H1 H2 H3 H4. unfold gaucheR,gaucheT,gaucheG. do 6 pas.
 apply rel_bind. { unfold rsc in E4. change (IZR (zz 9%bigZ)) with 9 in E4. apply quo_ok; auto. subst; lra. subst. pose proof (Rle_0_sqr Z). pose proof (Rle_0_sqr W). unfold Rsqr in *. lra. so. } intros ? ? ? ?. cbv beta.
 repeat pas. unfold okF. cbn [fC f1 fu fz f0]. repeat split; so. Qed.
Lemma droite_ok m a Z W tm ta tZ tW : 0<=m -> 0<Z*Z+9*(m*m*m*(W*W)) -> m ~ tm -> a ~ ta -> Z ~ tZ -> W ~ tW -> okF (droiteR m a Z W) (droiteT tm ta tZ tW).
Proof. intros m0 P0 H1 H2 H3 H4. unfold droiteR,droiteT,droiteG. do 8 pas.
 apply rel_bind. { unfold rsc in E6. change (IZR (zz 9%bigZ)) with 9 in E6. apply quo_ok; auto. subst; lra. subst. pose proof (Rle_0_sqr Z) as z1. pose proof (Rle_0_sqr W) as z2. unfold Rsqr in *. assert (0<=m*m*m*(W*W)) by (apply Rmult_le_pos; [repeat apply Rmult_le_pos; auto|exact z2]). lra. so. } intros ? ? ? ?. cbv beta.
 repeat pas. unfold okF. cbn [fC f1 fu fz f0]. repeat split; so. Qed.
End Sens.
