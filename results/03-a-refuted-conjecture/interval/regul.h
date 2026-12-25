// Probleme plan des trois corps, regularise (Lemaitre / Waldvogel), masses quelconques, energie E = -1.
// Positions relatives (complexes) : X1 = q3-q2 = (a^2-b^2)^2 , X2 = q1-q3 = 4 a^2 b^2 , X3 = q2-q1 = -(a^2+b^2)^2 ; somme nulle.
// Distances : r1 = |a^2-b^2|^2, r2 = 4|a|^2|b|^2, r3 = |a^2+b^2|^2 ; temps dt = r1 r2 r3 ds. Champ polynomial, sans singularite aux chocs doubles.
// Alignements : corps 1 au milieu <=> Re(conj(a) b)=0 ; corps 2 <=> |a|=|b| ; corps 3 <=> Im(conj(a) b)=0.
#pragma once
#include "capd/capdlib.h"
#include <iostream>
#include <vector>
using namespace std; using namespace capd; using capd::autodiff::Node;
static double M1=1,M2=1,M3=1;               // masses (doubles exacts ; 1/M aussi : 1 ou 2)
struct Cx{Node x,y;};
inline Cx operator+(const Cx&a,const Cx&b){return {a.x+b.x,a.y+b.y};}
inline Cx operator-(const Cx&a,const Cx&b){return {a.x-b.x,a.y-b.y};}
inline Cx operator*(const Cx&a,const Cx&b){return {a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x};}
inline Cx operator*(const Node&r,const Cx&b){return {r*b.x,r*b.y};}
inline Cx operator*(double r,const Cx&b){return {r*b.x,r*b.y};}
inline Cx cj(const Cx&a){return {a.x,-a.y};}
inline Cx carre(const Cx&a){return {(a.x^2)-(a.y^2),2*(a.x*a.y)};}
inline Node n2(const Cx&a){return (a.x^2)+(a.y^2);}
struct Tout{Cx a,b,p,q,s,g,A1,A2,A3,da,db;Node r1,r2,r3,na,nb;};
inline void base(Node in[],Tout&T){
  Cx a{in[0],in[1]},b{in[2],in[3]},p{in[4],in[5]},q{in[6],in[7]};
  Cx aa=carre(a),bb=carre(b),s=aa-bb,g=aa+bb; Node na=n2(a),nb=n2(b);
  Cx bp=cj(b)*p,aq=cj(a)*q,ap=cj(a)*p,bq=cj(b)*q; Cx A1=bp+aq,A2=ap-bq,A3=bp-aq;
  Node r1=n2(s),r2=4*(na*nb),r3=n2(g);
  Node k1=r1*(1/M1),k2=r2*(1/M2),k3=r3*(1/M3);
  Cx da=0.0625*(b*(k1*A1+k3*A3)+k2*(a*A2)), db=0.0625*(a*(k1*A1-k3*A3)-k2*(b*A2));
  T.a=a;T.b=b;T.p=p;T.q=q;T.s=s;T.g=g;T.A1=A1;T.A2=A2;T.A3=A3;T.da=da;T.db=db;T.r1=r1;T.r2=r2;T.r3=r3;T.na=na;T.nb=nb;
}
inline void champ(Node,Node in[],int,Node out[],int,Node[],int){
  Tout T; base(in,T); const double m1=M2*M3,m2=M1*M3,m3=M1*M2,E=-1;
  Node c1=(0.03125/M1)*n2(T.A1)-(m3*T.r2+m2*T.r3+E*(T.r2*T.r3));
  Node c2=(0.03125/M2)*n2(T.A2)-(m3*T.r1+m1*T.r3+E*(T.r1*T.r3));
  Node c3=(0.03125/M3)*n2(T.A3)-(m2*T.r1+m1*T.r2+E*(T.r1*T.r2));
  Cx u=4*(c1*T.s), w=4*(c3*T.g);
  Cx t1=(0.0625/M1)*(T.r1*cj(T.A1)), t2=(0.0625/M2)*(T.r2*cj(T.A2)), t3=(0.0625/M3)*(T.r3*cj(T.A3));
  Cx dp=cj(T.a)*(u+w)+(8*(c2*T.nb))*T.a+T.q*(t1-t3)+T.p*t2;
  Cx dq=cj(T.b)*(w-u)+(8*(c2*T.na))*T.b+T.p*(t1+t3)-T.q*t2;
  out[0]=T.da.x;out[1]=T.da.y;out[2]=T.db.x;out[3]=T.db.y;out[4]=-dp.x;out[5]=-dp.y;out[6]=-dq.x;out[7]=-dq.y;
}
// vitesses radiales (au facteur positif pres) : rk' = 2 Re(conj(w) w')
inline Node dr1(const Tout&T){Cx d=T.a*T.da-T.b*T.db;return T.s.x*d.x+T.s.y*d.y;}   // r1'/4
inline Node dr2(const Tout&T){Cx d=T.a*T.db+T.b*T.da,w=T.a*T.b;return w.x*d.x+w.y*d.y;} // r2'/8
inline Node dr3(const Tout&T){Cx d=T.a*T.da+T.b*T.db;return T.g.x*d.x+T.g.y*d.y;}   // r3'/4
// observables : 0..2 = S1,S2,S3 (corps 1,2,3 au milieu), 3 = r1-r2, 4..6 = r1',r2',r3' (a un facteur pres), 7 = hamiltonien regularise, 8 = moment cinetique
inline void obs(Node,Node in[],int,Node out[],int,Node[],int){
  Tout T; base(in,T); const double m1=M2*M3,m2=M1*M3,m3=M1*M2;
  out[0]=T.a.x*T.b.x+T.a.y*T.b.y; out[1]=T.na-T.nb; out[2]=T.a.x*T.b.y-T.a.y*T.b.x; out[3]=T.r1-T.r2;
  out[4]=dr1(T);out[5]=dr2(T);out[6]=dr3(T);
  out[7]=(0.03125/M1)*(T.r1*n2(T.A1))+(0.03125/M2)*(T.r2*n2(T.A2))+(0.03125/M3)*(T.r3*n2(T.A3))-(m1*(T.r2*T.r3)+m2*(T.r1*T.r3)+m3*(T.r1*T.r2))+T.r1*T.r2*T.r3;
  out[8]=T.a.x*T.p.y-T.a.y*T.p.x+T.b.x*T.q.y-T.b.y*T.q.x;
  out[9]=T.da.x*T.b.x+T.da.y*T.b.y+T.a.x*T.db.x+T.a.y*T.db.y;               // S1'
  out[10]=2*(T.a.x*T.da.x+T.a.y*T.da.y-T.b.x*T.db.x-T.b.y*T.db.y);          // S2'
  out[11]=T.da.x*T.b.y-T.da.y*T.b.x+T.a.x*T.db.y-T.a.y*T.db.x;              // S3'
  out[12]=T.r1;out[13]=T.r2;out[14]=T.r3;
}
// depart E : corps 1 au milieu, parametres (x, L) : q3=-L, q1=Lx, q2=L (figure tournee d'un demi-tour), vitesses perpendiculaires, energie -1
inline void departE(Node,Node in[],int,Node out[],int,Node[],int){
  Node x=in[0],L=in[1]; const double m1=M2*M3,m2=M1*M3,m3=M1*M2;
  Node R=sqrt(2*L),Q=sqrt(L*(1-x)); Node al=sqrt(0.5*(R+Q)),be=sqrt(0.5*(R-Q));
  // U = (m1 m3/(1+x) + m1 m2/(1-x) + m2 m3/2)/L ; (c/2) v^2 = U - 1 ; v1=v, v2=-(x+1)v M1/(2 M2), v3=(x-1) v M1/(2 M3)
  Node U=(m2/(1+x)+m3/(1-x)+m1*0.5)/L; Node e=x+1,f=x-1; Node c=M1+(M1*M1/(4*M2))*(e^2)+(M1*M1/(4*M3))*(f^2);
  Node v=sqrt(2*(U-1)/c); Node v2=(-M1/(2*M2))*(e*v);
  // impulsions conjuguees de X1 = q3-q2 et X2 = q1-q3 : P1 = -m2 v2, P2 = m1 v1 (quantite de mouvement totale nulle) ; vitesses du corps j : -i v_j
  Node P1=(-M2)*v2,P2=M1*v;
  Node A=al^2,B=be^2,s=A+B;
  out[0]=al;out[1]=0*x;out[2]=0*x;out[3]=-be;
  out[4]=0*x;out[5]=-(4*(al*(s*P1))-8*(al*(B*P2)));
  out[6]=-4*(be*(s*P1))+8*(A*(be*P2));out[7]=0*x;
}
