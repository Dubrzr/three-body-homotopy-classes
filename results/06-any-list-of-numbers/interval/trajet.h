// Suivi certifie d'une boite, d'un alignement au suivant.
//
// Section : a_k = 0 (corps k au milieu), niveau K = 0. Quatre coordonnees : u = (a_i, a_j, b_i, b_j), i<j les deux autres corps ;
// b_k est la racine de K = 0 de signe donne. Un « vol » va d'une section a la suivante ; les vols sont enchaines par une methode de Lohner.
#pragma once
#include "alpha.h"
#include <map>
#include <fstream>
#include <algorithm>
typedef vector<double> dv;
struct Preuve:runtime_error{using runtime_error::runtime_error;};       // une verification a echoue
inline void autres(int ax,int*c){int i=ax==0?1:0,j=ax==2?1:2;c[0]=i;c[1]=j;c[2]=3+i;c[3]=3+j;}
inline IVector boule(){IVector v(4);for(int i=0;i<4;i++)v[i]=interval(-1,1);return v;}
inline double borne(const interval&x){return fmax(fabs(x.leftBound()),fabs(x.rightBound()));}
inline IMatrix inverse(const IMatrix&M){return matrixAlgorithms::gaussInverseMatrix(M);}
// b_k tire de K=0 : b_k^2 = -c/q avec q>0
inline interval tire(const IVector&u,int sg){ interval A=sqr(u[0]),B=sqr(u[1]),s=A+B,m=u[1]*u[2]-u[0]*u[3];
  interval c=(s*sqr(m)+A*(s*sqr(u[3]))+B*(s*sqr(u[2])))/8-(A*B+s*B+s*A)+s*A*B, q=(sqr(s)+sqr(A)+sqr(B))/8, d=-c/q; if(!(d>0.))throw Preuve("b_k pourrait s'annuler"); return interval(double(sg))*sqrt(d); }
inline IVector place(int ax,const IVector&u,const interval&b){int c[4];autres(ax,c);IVector z(6);for(int k=0;k<4;k++)z[c[k]]=u[k];z[ax]=interval(0.);z[3+ax]=b;return z;}

struct Moteur{ IMap f,f2,o; IOdeSolver s; IC2OdeSolver s2; ICoordinateSection e1,e2,e3; IPoincareMap p1,p2,p3; IC2PoincareMap q1,q2,q3; double dmin=1e9,duree=0; long pas=0,vols=0; int morceaux=16;
  Moteur(int ordre,int ordre2):f(champ,6,6,0,1),f2(champ,6,6,0,2),o(obs,6,8,0,1),s(f,ordre),s2(f2,ordre2),e1(6,0),e2(6,1),e3(6,2),p1(s,e1),p2(s,e2),p3(s,e3),q1(s2,e1),q2(s2,e2),q3(s2,e3){}

  // b_k = pi(u) defini par K=0. Derivees premiere et seconde (fonction implicite), a partir du champ X=(dK/db,-dK/da) et de sa derivee DX :
  // pi_x = -K_x/K_b ; pi_xy = -( K_xy + K_xb pi_y + K_yb pi_x + K_bb pi_x pi_y )/K_b.
  void pidpi(int ax,const IVector&z,IVector&d1,IMatrix&d2){ int c[4];autres(ax,c); IMatrix DX(6,6); IVector X=f(z,DX); if(!(X[ax]>0.||X[ax]<0.))throw Preuve("section tangente");
    auto g=[&](int i){return i<3?-X[3+i]:X[i-3];}; auto H=[&](int i,int j){return i<3?-DX[3+i][j]:DX[i-3][j];}; interval Kb=X[ax]; int b=3+ax; d1=IVector(4); d2=IMatrix(4,4); for(int k=0;k<4;k++)d1[k]=-g(c[k])/Kb;
    for(int k=0;k<4;k++)for(int l=0;l<4;l++)d2[k][l]=-(H(c[k],c[l])+H(c[k],b)*d1[l]+H(c[l],b)*d1[k]+H(b,b)*d1[k]*d1[l])/Kb; }

  // Un vol : depart dans { c + W r } (c et W exacts) sur a_ax=0, arrivee au premier passage de a_ax1=0.
  // Rend P0 (image de c), J (derivee en c) et T2 tels que, pour tout c+du dans la boite,
  //     image(c+du) appartient a P0 + J du + somme_{k<=l} T2[.][k][l] du_k du_l        (Taylor, reste encadre sur toute la boite).
  // Verifie en route, pour toute la boite : aucun choc, le troisieme corps ne passe pas au milieu, le corps de depart n'y revient pas, un seul passage de ax1.
  void vol(int ax,int sg,const IVector&c,const IMatrix&W,const IVector&r,int ax1,int&sg1,IVector&P0,IMatrix&J,vector<IMatrix>&T2){ if(ax==ax1)throw Preuve("deux fois le meme corps : non prevu"); vols++;
    int c0[4],c1[4];autres(ax,c0);autres(ax1,c1); IVector dev=W*r,u=c+dev; interval b0=tire(c,sg),b=tire(u,sg); IVector z0=place(ax,c,b0),z=place(ax,u,b);
    IPoincareMap&pm=ax1==0?p1:ax1==1?p2:p3; IC2PoincareMap&qm=ax1==0?q1:ax1==1?q2:q3; interval rt; const int bb=3+ax;
    IVector g0,g; IMatrix h0,h; pidpi(ax,z0,g0,h0); pidpi(ax,z,g,h);
    { C1HORect2Set S(z0); IMatrix mon(6,6); interval rt0; IVector P=pm(S,mon,rt0,1); IMatrix DP=pm.computeDP(P,mon,rt0); P0=IVector(4); J=IMatrix(4,4); for(int a=0;a<4;a++){P0[a]=P[c1[a]];for(int k=0;k<4;k++)J[a][k]=DP[c1[a]][c0[k]]+DP[c1[a]][bb]*g0[k];} }
    // la boite en six coordonnees : z0 + C r0, colonnes 0..3 = deplacements, 4 = ecart sur b_ax, 5 = a_ax (nul)
    IVector gm=midVector(g); IMatrix C(6,6); IVector r0(6); interval e(0.); for(int k=0;k<4;k++)e+=(g[k]-gm[k])*dev[k];
    for(int j=0;j<4;j++){interval t(0.);for(int k=0;k<4;k++){C[c0[k]][j]=W[k][j];t+=gm[k]*W[k][j];}C[bb][j]=t.mid();e+=(t-t.mid())*r[j];r0[j]=r[j];} C[bb][4]=1.;C[ax][5]=1.;r0[4]=e;r0[5]=interval(0.);
    { C2Rect2Set S(z0,C,r0); IMatrix mon(6,6),DP(6,6); IHessian hs(6,6),D2(6,6); IVector P=qm(S,mon,hs,rt,1); qm.computeDP(P,mon,hs,DP,D2,rt); sg1=P[3+ax1]>0.?1:P[3+ax1]<0.?-1:0; if(!sg1)throw Preuve("sens de traversee indecis");
      // composition avec u -> (u,pi(u)) ; D2(i,j,k), j<=k, est le coefficient de Taylor du monome z_j z_k
      T2.assign(4,IMatrix(4,4)); for(int a=0;a<4;a++){ int i=c1[a]; auto q=[&](int x,int y){return x<=y?D2(i,x,y):D2(i,y,x);}; for(int k=0;k<4;k++)for(int l=k;l<4;l++){ int x=c0[k],y=c0[l];
        T2[a][k][l]= k==l ? q(x,x)+q(x,bb)*g[k]+q(bb,bb)*sqr(g[k])+DP[i][bb]*h[k][k]*interval(.5) : q(x,y)+q(x,bb)*g[l]+q(y,bb)*g[k]+interval(2.)*q(bb,bb)*g[k]*g[l]+DP[i][bb]*h[k][l]; } } }
    // controle en route
    IVector q0=o(z); int s3=3-ax-ax1; auto sgn=[](const interval&x){return x>0.?1:x<0.?-1:0;}; int sg3=sgn(z[s3]),sga=sgn(z[ax1]),sgd=sgn(q0[1+ax]); if(!sg3||!sga||!sgd)throw Preuve("signes de depart indecis");
    C0HORect2Set S(z0,C,r0); ITimeMap tm(s); tm.stopAfterStep(true); double Tf=rightBound(rt); interval Tp(0.); bool mono=true,zone=false;
    while(true){ interval av=S.getCurrentTime(); tm(interval(Tf),S); interval dt=s.getStep(); const auto&cu=s.getCurve(); int m=morceaux; pas++; for(int i=0;i<m;i++){ interval th=dt*interval(i,i+1)/m,tt=av+th; if(leftBound(tt)>rightBound(rt))break; IVector y=cu(th),q=o(y); Tp+=(dt/m)*q[7];
        for(int j=4;j<7;j++){dmin=fmin(dmin,q[j].leftBound());if(!(q[j]>0.))throw Preuve("distance non minoree");}
        if(sgn(y[s3])!=sg3)throw Preuve("le troisieme corps pourrait passer au milieu");
        mono=mono&&sgn(q[1+ax])==sgd;                                    // a_ax part de 0 : tant que sa derivee garde son signe, il ne peut pas y revenir
        if(sgn(y[ax])!=sgd&&!mono)throw Preuve("retour possible du corps de depart");
        if(sgn(y[ax1])!=sga)zone=true;                                   // des que a_ax1 peut s'annuler, sa derivee doit garder un signe fixe jusqu'au bout : un seul passage
        if(zone&&sgn(q[1+ax1])!=-sga)throw Preuve("arrivee non transverse"); }
      if(tm.completed())break; }
    duree+=Tp.mid().leftBound(); }
};

// donnees : doubles ecrits en hexadecimal (valeurs exactes)
struct Donnees{std::map<string,dv> d;Donnees(const char*f){ifstream i(f);string l;while(getline(i,l)){istringstream s(l);string n,x;s>>n;while(s>>x){double y=strtod(x.c_str(),0);if(!(fabs(y)<1e9))throw Preuve("donnee aberrante : "+n);d[n].push_back(y);}}}const dv&operator[](const string&n){if(!d.count(n))throw Preuve("donnee absente : "+n);return d[n];}};
