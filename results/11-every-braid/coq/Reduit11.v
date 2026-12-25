(* Effacer les doublons d'une suite d'alignements qui se repete a un echange de noms pres. Combinatoire pure. *)
From Coq Require Import List Arith Lia PeanoNat Bool.
Require Import Reduit10. Import ListNotations. Open Scope nat_scope.
(* un pas : deux lettres voisines egales disparaissent, ou bien on commence la lecture ailleurs : les lettres deja lues reviennent a la fin, echangees par s *)
Inductive efface_p (s:nat->nat) : list nat -> list nat -> Prop :=
 | ep_double : forall x a y, efface_p s (x++a::a::y) (x++y)
 | ep_tourne : forall x y, efface_p s (x++y) (y++map s x).
Inductive se_reduit_p (s:nat->nat) : list nat -> list nat -> Prop :=
 | srp_fin : forall u, se_reduit_p s u u
 | srp_pas : forall u v w, efface_p s u v -> se_reduit_p s v w -> se_reduit_p s u w.
Lemma srp_trans s u v w : se_reduit_p s u v -> se_reduit_p s v w -> se_reduit_p s u w. Proof. induction 1; auto. intro H1. eapply srp_pas; eauto. Qed.
Lemma rl_srp s u v : rl u v -> se_reduit_p s u v. Proof. induction 1. constructor. eapply srp_pas; [apply ep_double|exact IHrl]. Qed.
Lemma rl_map (s:nat->nat) u v : rl u v -> rl (map s u) (map s v). Proof. induction 1. constructor. rewrite map_app in IHrl. rewrite map_app. cbn [map]. now constructor. Qed.
Lemma srp_conj s f u : se_reduit_p s (f++u++map s (rev f)) u.
Proof. eapply srp_pas. apply ep_tourne. rewrite <- app_assoc,<- map_app. apply rl_srp. pose proof (rl_map s _ _ (rl_revf f)) as H. cbn [map] in H. pose proof (rl_app u u _ _ (rl_fin u) H) as K. now rewrite app_nil_r in K. Qed.
Lemma efface_p_len s u v : efface_p s u v -> length v<=length u. Proof. intros [x a y|x y]; rewrite !app_length; simpl; rewrite ?map_length; lia. Qed.
Lemma reduit_p_len s u v : se_reduit_p s u v -> length v<=length u. Proof. induction 1; auto. apply efface_p_len in H. lia. Qed.
