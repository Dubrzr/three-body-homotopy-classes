(* Effacer les doublons d'une suite d'alignements lue en rond. Combinatoire pure. *)
From Coq Require Import List Arith Lia PeanoNat Bool.
Import ListNotations. Open Scope nat_scope.
(* un pas : deux lettres voisines egales disparaissent, ou bien on commence la lecture ailleurs (la suite d'une periode se lit en rond) *)
Inductive efface : list nat -> list nat -> Prop :=
 | ef_double : forall x a y, efface (x++a::a::y) (x++y)
 | ef_tourne : forall x y, efface (x++y) (y++x).
(* v se reduit en u : on passe de v a u par un nombre fini de tels pas ; aucune lettre n'est jamais ajoutee *)
Inductive se_reduit : list nat -> list nat -> Prop :=
 | sr_fin : forall u, se_reduit u u
 | sr_pas : forall u v w, efface u v -> se_reduit v w -> se_reduit u w.
Lemma sr_trans u v w : se_reduit u v -> se_reduit v w -> se_reduit u w. Proof. induction 1; auto. intro H1. eapply sr_pas; eauto. Qed.
(* doublons seulement *)
Inductive rl : list nat -> list nat -> Prop := rl_fin : forall u, rl u u | rl_pas : forall x a y w, rl (x++y) w -> rl (x++a::a::y) w.
Lemma rl_sr u v : rl u v -> se_reduit u v. Proof. induction 1. constructor. eapply sr_pas; [apply ef_double|exact IHrl]. Qed.
Lemma rl_trans u v w : rl u v -> rl v w -> rl u w. Proof. induction 1; auto. intro H1. constructor. auto. Qed.
Lemma rl_ctx p q u v : rl u v -> rl (p++u++q) (p++v++q).
Proof. induction 1. constructor. replace (p++(x++a::a::y)++q) with ((p++x)++a::a::(y++q)) by (now rewrite <- !app_assoc). constructor. replace ((p++x)++y++q) with (p++(x++y)++q) by (now rewrite <- !app_assoc). exact IHrl. Qed.
Lemma rl_app u v u' v' : rl u v -> rl u' v' -> rl (u++u') (v++v').
Proof. intros H H'. apply rl_trans with (v++u'). pose proof (rl_ctx [] u' u v H) as a. exact a. pose proof (rl_ctx v [] u' v' H') as a. now rewrite !app_nil_r in a. Qed.
(* la reduction calculee avec une pile *)
Fixpoint pile (st u:list nat) : list nat := match u with [] => rev st | a::r => match st with b::s => if Nat.eqb a b then pile s r else pile (a::st) r | [] => pile [a] r end end.
Definition red (u:list nat) := pile [] u.
Lemma pile_ok u : forall st, rl (rev st++u) (pile st u).
Proof. induction u as [|a r IH]; intro st; cbn [pile]. rewrite app_nil_r. constructor. destruct st as [|b s].
 - exact (IH [a]). - destruct (Nat.eqb a b) eqn:E. apply Nat.eqb_eq in E. subst b. cbn [rev]. rewrite <- app_assoc. cbn [app]. constructor. apply IH.
   specialize (IH (a::b::s)). cbn [rev] in *. rewrite <- !app_assoc in *. cbn [app] in *. exact IH. Qed.
Lemma red_ok u : rl u (red u). Proof. exact (pile_ok u []). Qed.
Lemma rl_revf f : rl (rev f++f) []. Proof. induction f as [|a f IH]. constructor. cbn [rev]. rewrite <- app_assoc. cbn [app]. now constructor. Qed.
Lemma rl_nil w : rl [] w -> w = []. Proof. intro H. inversion H; auto. destruct x; discriminate. Qed.
(* deux blocs de la forme f x f^-1 se composent *)
Lemma rl_prod f A B x y : rl A (f++x++rev f) -> rl B (f++y++rev f) -> rl (A++B) (f++(x++y)++rev f).
Proof. intros H K. eapply rl_trans. apply rl_app; [exact H|exact K]. pose proof (rl_ctx (f++x) (y++rev f) _ _ (rl_revf f)) as Q. replace ((f++x++rev f)++f++y++rev f) with ((f++x)++(rev f++f)++y++rev f) by (now rewrite <- !app_assoc). replace (f++(x++y)++rev f) with ((f++x)++[]++y++rev f) by (now rewrite <- !app_assoc). exact Q. Qed.
(* chaque lettre a est ecrite par un bloc V a qui se reduit en f a f^-1 : la suite entiere se reduit en u *)
Section V.
Variables (V:nat->list nat)(f:list nat)(lettre:nat->Prop). Hypothesis HV : forall a, lettre a -> rl (V a) (f++[a]++rev f).
Lemma rl_concat u : u<>[] -> (forall a, In a u -> lettre a) -> rl (concat (map V u)) (f++u++rev f).
Proof. induction u as [|a r IH]; intros N H. congruence. pose proof (HV a (H a ltac:(now left))) as Ha.
 cbn [map concat]. destruct r as [|b r]. cbn [map concat]. rewrite app_nil_r. exact Ha.
 specialize (IH ltac:(discriminate) ltac:(intros x Hx; apply H; now right)). eapply rl_trans. apply rl_app; [exact Ha|exact IH].
 pose proof (rl_ctx (f++[a]) ((b::r)++rev f) _ _ (rl_revf f)) as Q. replace ((f++[a]++rev f)++f++(b::r)++rev f) with ((f++[a])++(rev f++f)++(b::r)++rev f) by (now rewrite <- !app_assoc). replace (f++(a::b::r)++rev f) with ((f++[a])++[]++(b::r)++rev f) by (now rewrite <- !app_assoc). exact Q. Qed.
Theorem se_reduit_concat u : u<>[] -> (forall a, In a u -> lettre a) -> se_reduit (concat (map V u)) u.
Proof. intros N H. eapply sr_trans. apply rl_sr. apply rl_concat; auto. eapply sr_pas. apply (ef_tourne f (u++rev f)). rewrite <- app_assoc. apply rl_sr. pose proof (rl_ctx u [] _ _ (rl_revf f)) as Q. now rewrite !app_nil_r in Q. Qed.
End V.
