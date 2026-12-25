// Certification d'un « vol » : d'un alignement au suivant, trois masses egales, moment cinetique nul, energie -1 (G=1).
// Meme methode que le programme verifie par Coq (Code6.v) : equations de Newton en differences de positions, inverses des distances G=1/r en plus,
// series de Taylor, reste borne par une serie majorante (somme des |z_k|(8h)^k <= Z), pentes sur toute la boite. Ici en virgule flottante, arrondis bornes a chaque operation.
// Compilation SANS -ffast-math (les bornes d'arrondi supposent l'arithmetique IEEE, arrondi au plus pres).
#pragma once
#include <cmath>
#include <cstdio>
#include <vector>
#include <cstring>
#include <algorithm>
static const double U=0x1p-53, UP=1+0x1p-46, MIN=0x1p-1000;         // UP : absorbe les arrondis des calculs de rayons (quelques dizaines d'operations)
static inline double up(double x){return x*UP+MIN;}
// ---------- double-double (Joldes, Muller, Popescu 2017) : somme, erreur relative <= 3u^2+13u^3 ; produit <= 4u^2 (algorithmes 6 et 12)
struct dd{double h,l;};
static inline dd s2(double a,double b){double s=a+b,z=s-a;return {s,(a-(s-z))+(b-z)};}
static inline dd fs(double a,double b){double s=a+b;return {s,b-(s-a)};}
static inline dd operator+(dd x,dd y){dd s=s2(x.h,y.h),t=s2(x.l,y.l);double c=s.l+t.h;dd v=fs(s.h,c);double w=t.l+v.l;return fs(v.h,w);}
static inline dd operator-(dd x){return {-x.h,-x.l};} static inline dd operator-(dd x,dd y){return x+(-y);}
static inline dd operator*(dd x,dd y){double c=x.h*y.h,c1=std::fma(x.h,y.h,-c),t0=x.l*y.l,t1=std::fma(x.h,y.l,t0),c2=std::fma(x.l,y.h,t1);return fs(c,c1+c2);}
static inline double ab(dd x){return std::fabs(x.h)*(1+0x1p-50);}      // majorant de |x|
static const double U2=0x1p-106;
// ---------- boules : milieu et rayon
struct B{double m,e;}; struct D{dd m;double e;};
static inline B b_(double x){return {x,0};} static inline D d_(double x){return {{x,0},0};} static inline D d_(dd x){return {x,0};}
static inline B operator+(B a,B b){double m=a.m+b.m;return {m,up(a.e+b.e+std::fabs(m)*U)};} static inline B operator-(B a){return {-a.m,a.e};} static inline B operator-(B a,B b){return a+(-b);}
static inline B operator*(B a,B b){double m=a.m*b.m;return {m,up(std::fabs(a.m)*b.e+a.e*(std::fabs(b.m)+b.e)+std::fabs(m)*U)};} static inline B operator*(double c,B a){return b_(c)*a;}
static inline D operator+(D a,D b){dd m=a.m+b.m;return {m,up(a.e+b.e+ab(m)*4*U2)};} static inline D operator-(D a){return {-a.m,a.e};} static inline D operator-(D a,D b){return a+(-b);}
static inline D operator*(D a,D b){dd m=a.m*b.m;return {m,up(ab(a.m)*b.e+a.e*(ab(b.m)+b.e)+ab(m)*5*U2)};} static inline D operator*(double c,D a){return d_(c)*a;}
static inline B bd(D a){return {a.m.h,up(a.e+std::fabs(a.m.l))};}      // double-double -> double
struct Echec{const char*q;};
static B inv(B a){double c=std::fabs(a.m);if(!(c>a.e*1.0001))throw Echec{"inverse"};double r=1/a.m;return {r,up(a.e/(c*(c-a.e)*(1-1e-15))+std::fabs(r)*2*U)};}
static B rac(B a){if(!(a.m>a.e*1.0001))throw Echec{"racine"};double r=std::sqrt(a.m);return {r,up(a.e/(r*(1-1e-15))+r*2*U)};}
static D inv(D a){double c=std::fabs(a.m.h);if(!(c>a.e*1.0001))throw Echec{"inverse"};dd r={1/a.m.h,0};for(int i=0;i<2;i++)r=r+r*(dd{1,0}-a.m*r); D q=d_(1.0)-d_(a.m)*d_(r); double res=up(ab(q.m)+q.e); // |1/m - r| <= res/|m|
  return {r,up(res/(c*(1-1e-15))+a.e/(c*(1-1e-15)*(c*(1-1e-15)-a.e)))};}
static D rac(D a){if(!(a.m.h>a.e*1.0001))throw Echec{"racine"};dd r={std::sqrt(a.m.h),0};dd i2={.5/r.h,0};for(int i=0;i<3;i++)r=r+i2*(a.m-r*r);D q=d_(a.m)-d_(r)*d_(r);double res=up(ab(q.m)+q.e);return {r,up((res+a.e)/(r.h*(1-1e-15)))};}
static inline double hi(B a){return up(a.m+a.e+std::fabs(a.m)*4*U);} static inline double mg(B a){return up(std::fabs(a.m)+a.e);}
static inline int sg(B x){return x.m>x.e*(1+1e-14)?1:x.m<-x.e*(1+1e-14)?-1:0;}
// ---------- produits de series
static inline B dot(const B*a,const B*b,int n){double m=0,e=0,s=0;for(int i=0;i<=n;i++){double x=a[i].m,y=b[n-i].m,X=std::fabs(x),Y=std::fabs(y);m+=x*y;s+=X*Y;e+=X*b[n-i].e+a[i].e*(Y+b[n-i].e);}return {m,up((e+s*(n+3)*U)*(1+(3*n+9)*U))};}
static inline D dot(const D*a,const D*b,int n){dd m={0,0};double e=0,s=0;for(int i=0;i<=n;i++){dd x=a[i].m,y=b[n-i].m;m=m+x*y;double X=std::fabs(x.h),Y=std::fabs(y.h);s+=X*Y;e+=X*b[n-i].e+a[i].e*(Y+b[n-i].e);}return {m,up((e*(1+0x1p-49)+s*(4*n+10)*U2)*(1+(3*n+9)*U))};}
// c x / d avec c, d doubles exacts
static inline B divn(double c,int d,B x){B y=b_(c)*x;double m=y.m/d;return {m,up(y.e/d+std::fabs(m)*2*U)};}
static D INVD[64]; static bool initD=[]{for(int i=1;i<64;i++)INVD[i]=inv(d_((double)i));return true;}();
static inline D divn(double c,int d,D x){return (d_(c)*x)*INVD[d];}
// ---------- etat : trois paires p = 0 (1-3), 1 (2-1), 2 (2-3) ; composantes X, Y, U, V, G=1/r
typedef B E[3][5]; typedef D ED[3][5]; static const double M2[3][3]={{-4,2,-2},{2,-4,-2},{-2,-2,-4}};
template<class T,int N> struct Jet{T X[N+1],Y[N+1],U[N+1],V[N+1],G[N+1],G2[N+1],C[N+1],P[N+1];};
template<class T,int N> static void jets(const T st[3][5],double h,Jet<T,N>*J){for(int p=0;p<3;p++){J[p].X[0]=st[p][0];J[p].Y[0]=st[p][1];J[p].U[0]=st[p][2];J[p].V[0]=st[p][3];J[p].G[0]=st[p][4];}
  for(int n=0;n<=N;n++){T A[3][3];for(int p=0;p<3;p++){auto&j=J[p];j.G2[n]=dot(j.G,j.G,n);j.C[n]=dot(j.G2,j.G,n);j.P[n]=dot(j.U,j.X,n)+dot(j.V,j.Y,n);if(n<N){A[p][0]=dot(j.C,j.X,n);A[p][1]=dot(j.C,j.Y,n);A[p][2]=dot(j.C,j.P,n);}} if(n==N)break;
    for(int p=0;p<3;p++){auto&j=J[p];auto k=[&](double c,T x){return divn(c*h,n+1,x);};j.X[n+1]=k(1,j.U[n]);j.Y[n+1]=k(1,j.V[n]);T a=M2[p][0]*A[0][0]+M2[p][1]*A[1][0]+M2[p][2]*A[2][0],b=M2[p][0]*A[0][1]+M2[p][1]*A[1][1]+M2[p][2]*A[2][1];j.U[n+1]=k(.5,a);j.V[n+1]=k(.5,b);j.G[n+1]=k(-1,A[p][2]);}}}
template<int N> static void djets(const Jet<B,N>*F,const E d,double h,Jet<B,N>*K){for(int p=0;p<3;p++){K[p].X[0]=d[p][0];K[p].Y[0]=d[p][1];K[p].U[0]=d[p][2];K[p].V[0]=d[p][3];K[p].G[0]=d[p][4];}
  for(int n=0;n<N;n++){B A[3][3];for(int p=0;p<3;p++){auto&k=K[p];auto&f=F[p];B t=dot(k.G,f.G,n);k.G2[n]=t+t;k.C[n]=dot(k.G2,f.G,n)+dot(k.G,f.G2,n);k.P[n]=dot(k.U,f.X,n)+dot(k.X,f.U,n)+(dot(k.V,f.Y,n)+dot(k.Y,f.V,n));A[p][0]=dot(k.C,f.X,n)+dot(k.X,f.C,n);A[p][1]=dot(k.C,f.Y,n)+dot(k.Y,f.C,n);A[p][2]=dot(k.C,f.P,n)+dot(k.P,f.C,n);}
    for(int p=0;p<3;p++){auto&k=K[p];k.X[n+1]=divn(h,n+1,k.U[n]);k.Y[n+1]=divn(h,n+1,k.V[n]);B a=M2[p][0]*A[0][0]+M2[p][1]*A[1][0]+M2[p][2]*A[2][0],b=M2[p][0]*A[0][1]+M2[p][1]*A[1][1]+M2[p][2]*A[2][1];k.U[n+1]=divn(h/2,n+1,a);k.V[n+1]=divn(h/2,n+1,b);k.G[n+1]=divn(-h,n+1,A[p][2]);}}}
// somme de la serie en x (|x|<=1 ou |x|<=9/8), reste compris : Z x^(N+1)/8^(N+1)
template<class T,int N> static void val(const Jet<T,N>*J,T x,double rst,const double Z[3][5],T o[3][5]){for(int p=0;p<3;p++){const T*c[5]={J[p].X,J[p].Y,J[p].U,J[p].V,J[p].G};for(int q=0;q<5;q++){T r=c[q][N];for(int n=N-1;n>=0;n--)r=r*x+c[q][n];r.e=up(r.e+Z[p][q]*rst);o[p][q]=r;}}}
template<class T,int N> static void val1(const Jet<T,N>*J,double rst,const double Z[3][5],T o[3][5]){for(int p=0;p<3;p++){const T*c[5]={J[p].X,J[p].Y,J[p].U,J[p].V,J[p].G};for(int q=0;q<5;q++){T r=c[q][N];for(int n=N-1;n>=0;n--)r=r+c[q][n];r.e=up(r.e+Z[p][q]*rst);o[p][q]=r;}}}
// ---------- majorantes (toutes les quantites sont >= 0 ; chaque operation arrondie est compensee par le facteur final 1+1e-13)
static const double R1=1+1e-13;
static void rhs(const double B0[3][5],const double Z[3][5],double h8,double R[3][5]){double c[3],xc[3],yc[3];for(int p=0;p<3;p++){c[p]=Z[p][4]*Z[p][4]*Z[p][4];xc[p]=Z[p][0]*c[p];yc[p]=Z[p][1]*c[p];}
  for(int p=0;p<3;p++){double a=0,b=0;for(int q=0;q<3;q++){a+=std::fabs(M2[p][q])*xc[q];b+=std::fabs(M2[p][q])*yc[q];}R[p][0]=(B0[p][0]+h8*Z[p][2])*R1;R[p][1]=(B0[p][1]+h8*Z[p][3])*R1;R[p][2]=(B0[p][2]+h8*a/2)*R1;R[p][3]=(B0[p][3]+h8*b/2)*R1;R[p][4]=(B0[p][4]+h8*c[p]*(Z[p][0]*Z[p][2]+Z[p][1]*Z[p][3]))*R1;}}
static void rhsD(const double B0[3][5],const double Z[3][5],const double W[3][5],double h8,double R[3][5]){double g2[3],c[3],e[3],q[3],f[3],xc[3],yc[3];for(int p=0;p<3;p++){g2[p]=Z[p][4]*Z[p][4];c[p]=g2[p]*Z[p][4];e[p]=3*g2[p]*W[p][4];q[p]=Z[p][0]*Z[p][2]+Z[p][1]*Z[p][3];f[p]=Z[p][0]*W[p][2]+Z[p][2]*W[p][0]+Z[p][1]*W[p][3]+Z[p][3]*W[p][1];xc[p]=Z[p][0]*e[p]+c[p]*W[p][0];yc[p]=Z[p][1]*e[p]+c[p]*W[p][1];}
  for(int p=0;p<3;p++){double a=0,b=0;for(int r=0;r<3;r++){a+=std::fabs(M2[p][r])*xc[r];b+=std::fabs(M2[p][r])*yc[r];}R[p][0]=(B0[p][0]+h8*W[p][2])*R1;R[p][1]=(B0[p][1]+h8*W[p][3])*R1;R[p][2]=(B0[p][2]+h8*a/2)*R1;R[p][3]=(B0[p][3]+h8*b/2)*R1;R[p][4]=(B0[p][4]+h8*(q[p]*e[p]+c[p]*f[p]))*R1;}}
// Z tel que |st| + 8h P(Z) <= Z ; de plus Z_G <= 2 min G
static bool major(const E st,double h,double Z[3][5]){double B0[3][5],Bg[3][5],R[3][5];for(int p=0;p<3;p++)for(int c=0;c<5;c++){B0[p][c]=mg(st[p][c])+1e-14;Bg[p][c]=B0[p][c]*(1+1/64.)+1e-12;Z[p][c]=Bg[p][c];}
  for(int i=0;i<14;i++){rhs(Bg,Z,8*h*65/64,R);std::memcpy(Z,R,sizeof R);for(int p=0;p<3;p++)if(!(Z[p][4]<4*std::fabs(st[p][4].m)))return false;} rhs(B0,Z,8*h,R);
  for(int p=0;p<3;p++){for(int c=0;c<5;c++)if(!(R[p][c]*R1<=Z[p][c]))return false;if(!(Z[p][4]*R1<=2*(st[p][4].m-st[p][4].e)))return false;}return true;}
static bool majorD(const E d,const double Z[3][5],double h,double W[3][5]){double B0[3][5],Bg[3][5],R[3][5];double t=0;for(int p=0;p<3;p++)for(int c=0;c<5;c++)t=std::max(t,mg(d[p][c]));for(int p=0;p<3;p++)for(int c=0;c<5;c++){B0[p][c]=mg(d[p][c])+t*1e-9;Bg[p][c]=B0[p][c]*(1+1/64.);W[p][c]=Bg[p][c];}
  for(int i=0;i<60;i++){rhsD(Bg,Z,W,8*h*65/64,R);std::memcpy(W,R,sizeof R);if(i>=16&&i%6==4){rhsD(B0,Z,W,8*h,R);bool ok=true;for(int p=0;p<3&&ok;p++)for(int c=0;c<5;c++)if(!(R[p][c]*R1<=W[p][c])){ok=false;break;}if(ok)return true;}}return false;}
// tube : toutes les valeurs prises pour 0<=x<=f' (f=x_max/8) ; |z(x)-z(0)| <= x/8 (Z-|z(0)|)
static void tube(const E st,const double Z[3][5],double f,E o){for(int p=0;p<3;p++)for(int c=0;c<5;c++){double lo=std::max(0.,std::fabs(st[p][c].m)-st[p][c].e);o[p][c]={st[p][c].m,up(st[p][c].e+f*(Z[p][c]-lo*(1-1e-15))*R1)};}}
template<class T> static T aire(const T y[3][5]){return y[0][0]*y[1][1]-y[0][1]*y[1][0];}
template<class T> static T daire(const T y[3][5]){return (y[0][2]*y[1][1]+y[0][0]*y[1][3])-(y[0][3]*y[1][0]+y[0][1]*y[1][2]);}
