(* In English: the reduced form of a word does not depend on the order in which pairs of equal neighbours are erased (red_rl), and it stays long
   when a short word is appended to a long reduced one (red_long). *)
(* La forme reduite d'un mot ne depend pas de l'ordre des effacements. Combinatoire pure. *)
From Coq Require Import List Arith Lia PeanoNat Bool.
Require Import Reduit10. Import ListNotations. Open Scope nat_scope.
(* aucune lettre double *)
Fixpoint sd (l:list nat) : Prop := match l with a::((b::_) as r) => a<>b /\ sd r | _ => True end.
(* une lettre de plus au sommet de la pile *)
Definition emp (st:list nat) (a:nat) : list nat := match st with b::s => if Nat.eqb a b then s else a::st | [] => [a] end.
Definition empile (st x:list nat) : list nat := fold_left emp x st.
Lemma pile_emp u : forall st, pile st u = rev (empile st u).
Proof. induction u as [|a r IH]; intro st; cbn [pile empile fold_left]. reflexivity. destruct st as [|b s]; cbn [emp]. apply IH. destruct (Nat.eqb a b); apply IH. Qed.
Lemma sd_tl a l : sd (a::l) -> sd l. Proof. destruct l as [|b r]. intros _. exact I. intros [_ H]. exact H. Qed.
Lemma emp_sd st a : sd st -> sd (emp st a). Proof. destruct st as [|b s]; intro H; cbn [emp]. exact I. destruct (Nat.eqb a b) eqn:E. exact (sd_tl _ _ H). apply Nat.eqb_neq in E. split; auto. Qed.
Lemma empile_sd x : forall st, sd st -> sd (empile st x). Proof. induction x as [|a r IH]; intros st H; cbn. exact H. apply IH,emp_sd,H. Qed.
Lemma emp_deux st a : sd st -> emp (emp st a) a = st.
Proof. destruct st as [|b s]; intro H; cbn [emp]. now rewrite Nat.eqb_refl. destruct (Nat.eqb a b) eqn:E. apply Nat.eqb_eq in E. subst b. destruct s as [|c s]; cbn [emp]. reflexivity. destruct H as [n _]. rewrite (proj2 (Nat.eqb_neq a c) n). reflexivity. cbn [emp]. now rewrite Nat.eqb_refl. Qed.
Lemma empile_app st x y : empile st (x++y) = empile (empile st x) y. Proof. apply fold_left_app. Qed.
Theorem red_rl u v : rl u v -> red u = red v.
Proof. induction 1 as [u|x a y w _ IH]. reflexivity. rewrite <- IH. unfold red. rewrite !pile_emp,!empile_app. f_equal. cbn [empile fold_left]. change (empile (emp (emp (empile [] x) a) a) y = empile (empile [] x) y). rewrite emp_deux. reflexivity. apply empile_sd. exact I. Qed.
Lemma emp_len st a : length st<=S (length (emp st a)) /\ length (emp st a)<=S (length st). Proof. destruct st as [|b s]; cbn [emp length]. lia. destruct (Nat.eqb a b); cbn [length]; lia. Qed.
Lemma empile_len x : forall st, length st<=length x+length (empile st x) /\ length (empile st x)<=length x+length st.
Proof. induction x as [|a r IH]; intro st; cbn [empile fold_left length]. lia. pose proof (IH (emp st a)) as h. pose proof (emp_len st a). unfold empile in h. lia. Qed.
Lemma red_len u : length (red u)<=length u. Proof. unfold red. rewrite pile_emp,rev_length. pose proof (empile_len u []). cbn [length] in *. lia. Qed.
Lemma empile_net x : forall st, sd (rev x++st) -> empile st x = rev x++st.
Proof. induction x as [|a r IH]; intros st H; cbn [empile fold_left rev] in *. reflexivity. rewrite <- app_assoc in H. cbn [app] in H. assert (E: emp st a = a::st). { destruct st as [|b s]; cbn [emp]. reflexivity. assert (n: a<>b). { clear IH. revert H. generalize (rev r) as l. induction l as [|c l IH]; intro H. apply H. apply IH. exact (sd_tl _ _ H). } now rewrite (proj2 (Nat.eqb_neq a b) n). }
 rewrite E. change (empile (a::st) r = (rev r++[a])++st). rewrite IH by exact H. now rewrite <- app_assoc. Qed.
Theorem red_long a b : sd (rev a) -> length a<=length b+length (red (a++b)).
Proof. intro H. unfold red. rewrite pile_emp,rev_length,empile_app. rewrite (empile_net a []) by (now rewrite app_nil_r). rewrite app_nil_r. pose proof (empile_len b (rev a)) as h. rewrite rev_length in h. lia. Qed.
