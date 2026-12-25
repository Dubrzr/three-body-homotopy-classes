// Mouvement regularise des trois corps (a,b), dt=r12 r13 r23 dtau, integre d'un seul coup pour toute la fenetre : l'etat est un sextuplet d'elements de l'algebre.
#pragma once
#include "algebre.h"
// doubles : majorantes (reprises de cata/cycle_base.h, qui sont deja en service)
#include "cycle_base.h"
static const int NC=18,NP=8;               // ordres en temps : etat, pentes
struct JetA{Po a[3][NC+1],b[3][NC+1],A[3][NC+1],s[NC+1],r[3][NC+1],m[3][NC+1],Q[3][NC+1],c[3][NC+1],rs[3][NC+1],D[3][NC+1];};
static inline Po ech(double s,const Po&a){return s*a;}
static void jet(const Po*z,double h,int N,JetA&F){for(int p=0;p<3;p++){F.a[p][0]=z[p];F.b[p][0]=z[3+p];}
  for(int n=0;n<=N;n++){for(int p=0;p<3;p++){F.A[p][n]=dot(F.a[p],F.a[p],n);F.Q[p][n]=dot(F.b[p],F.b[p],n);}F.s[n]=F.A[0][n]+F.A[1][n]+F.A[2][n];Po S,d[3];
    for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;F.r[p][n]=F.A[i][n]+F.A[l][n];Acc M;M.init();for(int k=0;k<=n;k++){M.add(F.a[l][k],F.b[i][n-k]);M.add(F.a[i][k],F.b[l][n-k],-1);}F.m[p][n]=M.fin();}
    {Acc Z;Z.init();for(int p=0;p<3;p++){F.c[p][n]=.25*dot(F.r[p],F.m[p],n);F.rs[p][n]=dot(F.r[p],F.s,n);for(int k=0;k<=n;k++)Z.add(F.r[p][k],F.Q[p][n-k]);}S=.125*Z.fin();}
    for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;Acc Z;Z.init();for(int k=0;k<=n;k++){Z.add(F.m[p][k],F.m[p][n-k],.125);Z.add(F.s[k],F.Q[p][n-k],.125);Z.add(F.r[i][k],F.r[l][n-k]);}d[p]=Z.fin()-(F.r[i][n]+F.r[l][n]);}
    for(int p=0;p<3;p++)F.D[p][n]=d[(p+1)%3]+d[(p+2)%3]+S;if(n==N)break;double g=h/(n+1);
    for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;Acc X,Y;X.init();Y.init();for(int k=0;k<=n;k++){X.add(F.a[i][k],F.c[l][n-k]);X.add(F.a[l][k],F.c[i][n-k],-1);X.add(F.rs[p][k],F.b[p][n-k],.25);Y.add(F.a[p][k],F.D[p][n-k],2);Y.add(F.b[l][k],F.c[i][n-k]);Y.add(F.b[i][k],F.c[l][n-k],-1);}
      F.a[p][n+1]=g*X.fin();F.b[p][n+1]=(-g)*Y.fin();/* g=h/(n+1) : arrondi */F.a[p][n+1].e*=1+4*UU;F.a[p][n+1].e+=F.a[p][n+1].np()*2*UU;F.b[p][n+1].e*=1+4*UU;F.b[p][n+1].e+=F.b[p][n+1].np()*2*UU;}}}
// pentes dans une direction (da0,db0) le long du jet F
struct Pen{Po a[3][NP+1],b[3][NP+1];};
static void pentes(const JetA&F,const Po*d0,double h,int N,Pen&K){static thread_local Po dA[3][NP+1],dQ[3][NP+1],ds[NP+1],dr[3][NP+1],dm[3][NP+1],dc[3][NP+1],drs[3][NP+1],dD[3][NP+1];for(int p=0;p<3;p++){K.a[p][0]=d0[p];K.b[p][0]=d0[3+p];}
  auto D2=[&](Acc&Z,const Po*x,const Po*y,int n,double g){for(int k=0;k<=n;k++)Z.add(x[k],y[n-k],g);};
  for(int n=0;n<N;n++){for(int p=0;p<3;p++){dA[p][n]=2.*dot(K.a[p],F.a[p],n);dQ[p][n]=2.*dot(K.b[p],F.b[p],n);}ds[n]=dA[0][n]+dA[1][n]+dA[2][n];Po dd_[3],dS;
    for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;dr[p][n]=dA[i][n]+dA[l][n];Acc Z;Z.init();D2(Z,K.a[l],F.b[i],n,1);D2(Z,K.b[i],F.a[l],n,1);D2(Z,K.a[i],F.b[l],n,-1);D2(Z,K.b[l],F.a[i],n,-1);dm[p][n]=Z.fin();}
    Acc W;W.init();for(int p=0;p<3;p++){Acc Z;Z.init();D2(Z,dr[p],F.m[p],n,.25);D2(Z,dm[p],F.r[p],n,.25);dc[p][n]=Z.fin();Acc Y;Y.init();D2(Y,dr[p],F.s,n,1);D2(Y,ds,F.r[p],n,1);drs[p][n]=Y.fin();D2(W,dr[p],F.Q[p],n,.125);D2(W,dQ[p],F.r[p],n,.125);}dS=W.fin();
    for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;Acc Z;Z.init();D2(Z,dm[p],F.m[p],n,.25);D2(Z,ds,F.Q[p],n,.125);D2(Z,dQ[p],F.s,n,.125);D2(Z,dr[i],F.r[l],n,1);D2(Z,dr[l],F.r[i],n,1);dd_[p]=Z.fin()-(dr[i][n]+dr[l][n]);}
    for(int p=0;p<3;p++)dD[p][n]=dd_[(p+1)%3]+dd_[(p+2)%3]+dS;double g=h/(n+1);
    for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;Acc X,Y;X.init();Y.init();D2(X,K.a[i],F.c[l],n,1);D2(X,dc[l],F.a[i],n,1);D2(X,K.a[l],F.c[i],n,-1);D2(X,dc[i],F.a[l],n,-1);D2(X,drs[p],F.b[p],n,.25);D2(X,K.b[p],F.rs[p],n,.25);
      D2(Y,K.a[p],F.D[p],n,2);D2(Y,dD[p],F.a[p],n,2);D2(Y,K.b[l],F.c[i],n,1);D2(Y,dc[i],F.b[l],n,1);D2(Y,K.b[i],F.c[l],n,-1);D2(Y,dc[l],F.b[i],n,-1);K.a[p][n+1]=g*X.fin();K.b[p][n+1]=(-g)*Y.fin();for(Po*q:{&K.a[p][n+1],&K.b[p][n+1]}){q->e*=1+4*UU;q->e+=q->np()*2*UU;}}}}
// normes du champ et de sa derivee en z (pour les majorantes)
static Loc localA(const Po*z){Loc L;JetA*F=new JetA;Po u[6];jet(z,1.,1,*F);for(int p=0;p<3;p++){L.F0[p]=F->a[p][1].nr();L.F0[3+p]=F->b[p][1].nr();L.z[p]=z[p].nr();L.z[3+p]=z[3+p].nr();}static thread_local Pen K;for(int e=0;e<6;e++){for(int i=0;i<6;i++)u[i]=cst(i==e);pentes(*F,u,1.,1,K);for(int p=0;p<3;p++){L.F1[p][e]=K.a[p][1].nr();L.F1[3+p][e]=K.b[p][1].nr();}}delete F;return L;}
template<int N> static Po horner(const Po*c,const Po&x){Po r=c[N];for(int n=N-1;n>=0;n--)r=r*x+c[n];return r;}
