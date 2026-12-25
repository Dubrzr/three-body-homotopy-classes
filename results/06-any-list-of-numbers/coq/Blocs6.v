(* Resultat VI : concatenation bi-infinie d'une suite de blocs non vides (combinatoire pure, sur les entiers). *)
From Coq Require Import ZArith Lia List Bool.
Import ListNotations. Open Scope Z_scope.
Section Blocs.
Variables (A:Type) (a0:A) (bl:Z->list A). Hypothesis Lp : forall j, bl j<>[].
Definition len (j:Z) : Z := Z.of_nat (length (bl j)).
Lemma len1 j : 1<=len j. Proof. unfold len. pose proof (Lp j). destruct (bl j). congruence. simpl length. lia. Qed.
Fixpoint dp (n:nat) : Z := match n with O => 0 | S n => dp n+len (Z.of_nat n) end.
Fixpoint dn (n:nat) : Z := match n with O => 0 | S n => dn n-len (-Z.of_nat (S n)) end.
Definition dd (j:Z) : Z := if Z.leb 0 j then dp (Z.to_nat j) else dn (Z.to_nat (-j)).
Lemma dd_p n : dd (Z.of_nat n) = dp n. Proof. unfold dd. replace (0<=?Z.of_nat n) with true by (symmetry; apply Z.leb_le; lia). now rewrite Nat2Z.id. Qed.
Lemma dd_n n : dd (-Z.of_nat n) = dn n. Proof. unfold dd. destruct (0<=?-Z.of_nat n) eqn:E. apply Z.leb_le in E. assert (n = 0)%nat by lia. now subst n. now rewrite Z.opp_involutive,Nat2Z.id. Qed.
Lemma dd_0 : dd 0 = 0. Proof. reflexivity. Qed.
Lemma dd_S j : dd (j+1) = dd j+len j.
Proof. destruct (Z_le_dec 0 j) as [H|H]. - replace j with (Z.of_nat (Z.to_nat j)) by lia. set (n := Z.to_nat j). replace (Z.of_nat n+1) with (Z.of_nat (S n)) by lia. rewrite !dd_p. reflexivity.
 - replace j with (-Z.of_nat (S (Z.to_nat (-j-1)))) by lia. set (n := Z.to_nat (-j-1)). replace (-Z.of_nat (S n)+1) with (-Z.of_nat n) by lia. rewrite !dd_n. change (dn (S n)) with (dn n-len (-Z.of_nat (S n))). lia. Qed.
Lemma dd_mon j k : j<=k -> dd j+(k-j)<=dd k.
Proof. intro H. replace k with (j+Z.of_nat (Z.to_nat (k-j))) by lia. set (n := Z.to_nat (k-j)). clearbody n. induction n as [|n IH]. rewrite Z.add_0_r. lia. replace (j+Z.of_nat (S n)) with (j+Z.of_nat n+1) by lia. rewrite dd_S. pose proof (len1 (j+Z.of_nat n)). lia. Qed.
Fixpoint jp (n:nat) : Z := match n with O => 0 | S n => if Z.eqb (dd (jp n+1)) (Z.of_nat (S n)) then jp n+1 else jp n end.
Fixpoint jn (n:nat) : Z := match n with O => 0 | S n => if Z.ltb (-Z.of_nat (S n)) (dd (jn n)) then jn n-1 else jn n end.
Lemma jp_ok n : dd (jp n)<=Z.of_nat n<dd (jp n+1).
Proof. induction n as [|n IH]. simpl jp. rewrite dd_S,dd_0. pose proof (len1 0). simpl. lia. cbn [jp]. destruct (Z.eqb _ _) eqn:E. apply Z.eqb_eq in E. rewrite (dd_S (jp n+1)). pose proof (len1 (jp n+1)). lia. apply Z.eqb_neq in E. lia. Qed.
Lemma jn_ok n : dd (jn n)<= -Z.of_nat n<dd (jn n+1).
Proof. induction n as [|n IH]. simpl jn. rewrite dd_S,dd_0. pose proof (len1 0). simpl. lia. cbn [jn]. destruct (Z.ltb _ _) eqn:E. apply Z.ltb_lt in E. replace (jn n-1+1) with (jn n) by lia. pose proof (dd_S (jn n-1)) as q. replace (jn n-1+1) with (jn n) in q by lia. pose proof (len1 (jn n-1)). lia. apply Z.ltb_ge in E. lia. Qed.
Definition jj (l:Z) : Z := if Z.leb 0 l then jp (Z.to_nat l) else jn (Z.to_nat (-l)).
Lemma jj_ok l : dd (jj l)<=l<dd (jj l+1).
Proof. unfold jj. destruct (0<=?l) eqn:E. apply Z.leb_le in E. pose proof (jp_ok (Z.to_nat l)). lia. apply Z.leb_gt in E. pose proof (jn_ok (Z.to_nat (-l))). lia. Qed.
Lemma jj_un l j : dd j<=l<dd (j+1) -> jj l = j.
Proof. intro H. pose proof (jj_ok l) as K. destruct (Z.lt_trichotomy (jj l) j) as [h|[h|h]]; auto. pose proof (dd_mon (jj l+1) j ltac:(lia)). lia. pose proof (dd_mon (j+1) (jj l) ltac:(lia)). lia. Qed.
Definition cat (l:Z) : A := nth (Z.to_nat (l-dd (jj l))) (bl (jj l)) a0.
Lemma cat_ok j i : (i<length (bl j))%nat -> cat (dd j+Z.of_nat i) = nth i (bl j) a0.
Proof. intro H. unfold cat. rewrite (jj_un _ j). f_equal. lia. rewrite dd_S. unfold len. lia. Qed.
Lemma cat_tout l : exists j i, (i<length (bl j))%nat /\ l = dd j+Z.of_nat i.
Proof. pose proof (jj_ok l) as H. rewrite dd_S in H. unfold len in H. exists (jj l),(Z.to_nat (l-dd (jj l))). split; lia. Qed.
End Blocs.
