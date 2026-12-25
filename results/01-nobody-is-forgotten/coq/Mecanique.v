(* Calcul de dF/dt a partir des equations de Newton, pour un triangle non aplati. *)
From Coq Require Import Reals Lra Lia Psatz.
Open Scope R_scope.
(* Derivee de P_i = w_i/t_i, w_i = p_i.(q_i-J) = (r_ik p_i.d_ij + r_ij p_i.d_ik)/(2s). *)
Definition Pval (rij rik al be s t:R) := (rik*al+rij*be)/(2*s*t).
Definition dPval (rij rik al be s t drij drik dal dbe ds dt:R) := ((drik*al+rik*dal+drij*be+rij*dbe)*(s*t) - (rik*al+rij*be)*(ds*t+s*dt))/(2*(s*t)^2).
(* sommet i, autres sommets j,k ; impulsions p_i = Sij e_ij + Sik e_ik, etc. *)
Section Ham.
Variables ti tj tk ui uj uk Sij Sik Sjk : R.
Hypotheses (Hi:0<ti) (Hj:0<tj) (Hk:0<tk) (Ui:0<ui) (Uj:0<uj) (Uk:0<uk).
Let rij := ti+tj. Let rik := ti+tk. Let rjk := tj+tk. Let s := ti+tj+tk.
Let ci := (rij^2+rik^2-rjk^2)/(2*rij*rik). Let cj := (rij^2+rjk^2-rik^2)/(2*rij*rjk). Let ck := (rik^2+rjk^2-rij^2)/(2*rik*rjk).
Let Pi := Sij+Sik. Let Pj := Sij+Sjk. Let Pk := Sik+Sjk.
Let al := rij*(Sij+Sik*ci). Let be := rik*(Sij*ci+Sik).
Let pii := Sij^2+Sik^2+2*Sij*Sik*ci.
Let pij := -Sij^2-Sij*Sjk*cj-Sij*Sik*ci+Sik*Sjk*ck.
Let pik := -Sik^2-Sik*Sjk*ck-Sij*Sik*ci+Sij*Sjk*cj.
Let drij := ui*(Sij+Sik*ci)+uj*(Sij+Sjk*cj).
Let drik := ui*(Sik+Sij*ci)+uk*(Sik+Sjk*ck).
Let drjk := uj*(Sjk+Sij*cj)+uk*(Sjk+Sik*ck).
Let dal := -1/(ui*uj*rij)-rij*ci/(ui*uk*rik^2)+ui*pii-uj*pij.
Let dbe := -rik*ci/(ui*uj*rij^2)-1/(ui*uk*rik)+ui*pii-uk*pik.
Let ds := (drij+drik+drjk)/2. Let dti := ds-drjk.
Definition gi := tj*tk*(Pj-Pk)^2+s*ti*Pi^2.
Definition gj := ti*tk*(Pi-Pk)^2+s*tj*Pj^2.
Definition gk := ti*tj*(Pi-Pj)^2+s*tk*Pk^2.
Ltac F := unfold dPval,Pval,gi,gj,gk,dti,ds,dal,dbe,drij,drik,drjk,pii,pij,pik,al,be,ci,cj,ck,Pi,Pj,Pk,rij,rik,rjk,s; field; repeat split; lra.
Lemma H_P : Pval rij rik al be s ti = Pi. Proof. F. Qed.
Lemma H_n : pii = gi/(rij*rik). Proof. F. Qed.
Lemma H_dt : dti = ui*(s*ti*Pi)/(rij*rik) + uj*(ti*tk*(Pi-Pk))/(rij*rjk) + uk*(ti*tj*(Pi-Pj))/(rik*rjk). Proof. F. Qed.
Lemma H_dP : dPval rij rik al be s ti drij drik dal dbe ds dti =
  -(1/2)*( ui*(((s+ti)*Pi^2)*(rij*rik)-gi*(rij+rik))/(rij*rik)^2
         + uj*((tk*(Pi-Pk)^2+tj*Pj^2)*(rij*rjk)-gj*rjk)/(rij*rjk)^2
         + uk*((tj*(Pi-Pj)^2+tk*Pk^2)*(rik*rjk)-gk*rjk)/(rik*rjk)^2 )
  - 1/(ui*uj*rij^2) - 1/(ui*uk*rik^2).
Proof. Time F. Time Qed.
End Ham.
