// SECOND PROGRAMME, independant du premier : equations de Newton telles quelles (coordonnees cartesiennes, sans regularisation), aucune bibliotheque de calcul certifie,
// intervalles maison (doubles, arrondi exterieur), series de Taylor en temps, derivees premieres et secondes propagees et bornees sur toute la boite.
// Il certifie les memes 69 recouvrements que preuve1.cpp, a partir du meme fichier de donnees.   Usage : ./preuve2 boites.txt
//
// Une boite se lit sur un alignement (corps k au milieu, corps i<j de part et d'autre) dans les quatre coordonnees
//     a_i = +-racine(r_ik), a_j = +-racine(r_jk), b_i = 2 a_i p_i.e_i, b_j = 2 a_j p_j.e_j     (e_i = direction de k vers i, p = vitesse dans le repere du centre de masse),
// l'energie valant -1, le moment cinetique et la quantite de mouvement 0. Le signe de a_k change a chaque passage du corps k au milieu, et seulement la.
#pragma STDC FENV_ACCESS ON
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cfenv>
#include <string>
#include <vector>
#include <map>
#include <fstream>
#include <sstream>
#include <stdexcept>
#include <algorithm>
using namespace std;
struct Echec:runtime_error{using runtime_error::runtime_error;};
// garde globale : aucune operation retenue n'a produit d'infini ni de NaN (drapeaux du processeur). Les essais de pas rejetes effacent leurs propres drapeaux.
static const int MAUVAIS=FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW; static inline void propre(){if(fetestexcept(MAUVAIS))throw Echec("operation flottante invalide");}
// ---- intervalles. dn(x) <= predecesseur de x, up(x) >= successeur de x (Rump, Zimmermann, Boldo, Melquiond, 2009 : c = |x| u(1+2u) + plus petit denormalise)
static inline double dn(double x){return x-(fabs(x)*0x1.0000000000001p-53+0x1p-1074);} static inline double up(double x){return x+(fabs(x)*0x1.0000000000001p-53+0x1p-1074);}
struct I{double l,u;I():l(0),u(0){}I(double x):l(x),u(x){}I(double a,double b):l(a),u(b){}};
static inline I operator+(I a,I b){return I(dn(a.l+b.l),up(a.u+b.u));}
static inline I operator-(I a,I b){return I(dn(a.l-b.u),up(a.u-b.l));}
static inline I operator-(I a){return I(-a.u,-a.l);}
static inline double mi_(double a,double b){return a<b?a:b;} static inline double ma_(double a,double b){return a>b?a:b;}
static inline I operator*(I a,I b){double p=a.l*b.l,q=a.l*b.u,r=a.u*b.l,s=a.u*b.u;return I(dn(mi_(mi_(p,q),mi_(r,s))),up(ma_(ma_(p,q),ma_(r,s))));}
static inline I inv(I a){if(!(a.l>0||a.u<0))throw Echec("division par un intervalle contenant 0");return I(dn(1/a.u),up(1/a.l));}
static inline I sqr(I a){double p=a.l*a.l,q=a.u*a.u;if(a.l>=0)return I(ma_(0.,dn(p)),up(q));if(a.u<=0)return I(ma_(0.,dn(q)),up(p));return I(0,up(ma_(p,q)));}
static inline I rac(I a){if(!(a.l>=0))throw Echec("racine d'un nombre peut-etre negatif");return I(ma_(0.,dn(sqrt(a.l))),up(sqrt(a.u)));}
static inline double mag(I a){return ma_(fabs(a.l),fabs(a.u));} static inline double mig(I a){return a.l>0?a.l:a.u<0?-a.u:0;}
static inline double mil(I a){return .5*(a.l+a.u);} static inline int sgn(I a){return a.l>0?1:a.u<0?-1:0;}
static inline bool dans(I a,I b){return b.l<a.l&&a.u<b.u;} static inline I hull(I a,I b){return I(mi_(a.l,b.l),ma_(a.u,b.u));}
static const I UN(-1,1);
// ---- jets : valeur, K derivees premieres et, si H>0, H=K(K+1)/2 derivees secondes (vraies derivees, sans le facteur 1/2)
template<int K,int H> struct Jet{I v,d[K],h[H];Jet(){}Jet(I x):v(x){}Jet(double x):v(x){}};
template<int K> using D1=Jet<K,0>; template<int K> using D2=Jet<K,K*(K+1)/2>;
#define TJ template<int K,int H> static inline
#define SUR_H int n=0;if(H)for(int i=0;i<K;i++)for(int j=i;j<K;j++,n++)
TJ Jet<K,H> operator+(const Jet<K,H>&a,const Jet<K,H>&b){Jet<K,H> r(a.v+b.v);for(int i=0;i<K;i++)r.d[i]=a.d[i]+b.d[i];for(int n=0;n<H;n++)r.h[n]=a.h[n]+b.h[n];return r;}
TJ Jet<K,H> operator-(const Jet<K,H>&a,const Jet<K,H>&b){Jet<K,H> r(a.v-b.v);for(int i=0;i<K;i++)r.d[i]=a.d[i]-b.d[i];for(int n=0;n<H;n++)r.h[n]=a.h[n]-b.h[n];return r;}
TJ Jet<K,H> operator*(I c,const Jet<K,H>&b){Jet<K,H> r(c*b.v);for(int i=0;i<K;i++)r.d[i]=c*b.d[i];for(int n=0;n<H;n++)r.h[n]=c*b.h[n];return r;}
TJ Jet<K,H> operator*(const Jet<K,H>&a,const Jet<K,H>&b){Jet<K,H> r(a.v*b.v);for(int i=0;i<K;i++)r.d[i]=a.v*b.d[i]+a.d[i]*b.v;SUR_H r.h[n]=(a.v*b.h[n]+a.h[n]*b.v)+(a.d[i]*b.d[j]+a.d[j]*b.d[i]);return r;}
// g(a) avec g, g', g'' connus en a.v
TJ Jet<K,H> comp(const Jet<K,H>&a,I g,I g1,I g2){Jet<K,H> r(g);for(int i=0;i<K;i++)r.d[i]=g1*a.d[i];SUR_H r.h[n]=g1*a.h[n]+g2*(a.d[i]*a.d[j]);return r;}
TJ Jet<K,H> sqr(const Jet<K,H>&a){return comp(a,sqr(a.v),I(2)*a.v,I(2));}
TJ Jet<K,H> inv(const Jet<K,H>&a){I q=inv(a.v),q2=sqr(q);return comp(a,q,-q2,I(2)*(q2*q));}
TJ Jet<K,H> rac(const Jet<K,H>&a){I q=rac(a.v),t=I(.5)*inv(q);return comp(a,q,t,-(I(.5)*(t*inv(a.v))));}
// ---- outils communs aux intervalles et aux jets
static inline I val_(I a){return a;} TJ I val_(const Jet<K,H>&a){return a.v;}
static inline I reunion(I a,I b){return hull(a,b);} TJ Jet<K,H> reunion(const Jet<K,H>&a,const Jet<K,H>&b){Jet<K,H> r(hull(a.v,b.v));for(int i=0;i<K;i++)r.d[i]=hull(a.d[i],b.d[i]);for(int n=0;n<H;n++)r.h[n]=hull(a.h[n],b.h[n]);return r;}
static inline I gonfle(I a){double r=1e-6*(1e-3+mag(a));return I(a.l-r,a.u+r);} TJ Jet<K,H> gonfle(const Jet<K,H>&a){Jet<K,H> r(gonfle(a.v));for(int i=0;i<K;i++)r.d[i]=gonfle(a.d[i]);for(int n=0;n<H;n++)r.h[n]=gonfle(a.h[n]);return r;}
static inline bool dedans(I a,I b){return dans(a,b);} TJ bool dedans(const Jet<K,H>&a,const Jet<K,H>&b){if(!dans(a.v,b.v))return false;for(int i=0;i<K;i++)if(!dans(a.d[i],b.d[i]))return false;for(int n=0;n<H;n++)if(!dans(a.h[n],b.h[n]))return false;return true;}
// chaque borne doit etre un nombre ordinaire, de taille < 1e140 (une comparaison avec NaN est toujours fausse, donc refusee) : ensuite, aucun produit ne deborde
static inline bool sain(I a){return a.l>-1e140&&a.u<1e140&&a.l<=a.u;} TJ bool sain(const Jet<K,H>&a){if(!sain(a.v))return false;for(int i=0;i<K;i++)if(!sain(a.d[i]))return false;for(int n=0;n<H;n++)if(!sain(a.h[n]))return false;return true;}
template<class T> static inline void raisonnable(const T&x){if(!sain(x))throw Echec("nombre trop grand ou indefini");}
static const int N=20;
// ---- series de Taylor en temps. etat : u = q0-q2, v = q1-q2, u', v'.  u'' = -2u/|u|^3 - v/|v|^3 - w/|w|^3 ; v'' = -2v/|v|^3 - u/|u|^3 + w/|w|^3 ; w = u-v
template<class T> struct Serie{ T c[8][N+2],w[2][N+2],s[3][N+2],f[3][N+2];
  void calc(const T*z,int M){ // coefficients 0..M ; s = carre de la distance, f = distance^-3, soit s f' = -3/2 s' f
    for(int j=0;j<8;j++){raisonnable(z[j]);c[j][0]=z[j];} static thread_local T is[3];
    for(int n=0;n<M;n++){ T g[3][2]; for(int e=0;e<2;e++)w[e][n]=c[e][n]-c[2+e][n];
      for(int p=0;p<3;p++){ const T*x=p==0?c[0]:p==1?c[2]:w[0],*y=p==0?c[1]:p==1?c[3]:w[1]; T a(0.); for(int i=0;2*i<n;i++)a=a+(x[i]*x[n-i]+y[i]*y[n-i]); a=I(2)*a; if(n%2==0)a=a+(sqr(x[n/2])+sqr(y[n/2])); s[p][n]=a; raisonnable(a);
        if(n==0){is[p]=inv(a);f[p][0]=is[p]*inv(rac(a));} else {T q(0.);for(int k=1;k<=n;k++)q=q+(I(n+.5*k)*(s[p][k]*f[p][n-k]));f[p][n]=(-inv(I(n)))*(q*is[p]);} raisonnable(f[p][n]);
        T X(0.),Y(0.);for(int i=0;i<=n;i++){X=X+x[i]*f[p][n-i];Y=Y+y[i]*f[p][n-i];}g[p][0]=X;g[p][1]=Y; }
      I r=inv(I(n+1)); for(int e=0;e<2;e++){ c[4+e][n+1]=r*(T(0.)-(I(2)*g[0][e]+g[1][e]+g[2][e])); c[6+e][n+1]=r*(g[2][e]-(I(2)*g[1][e]+g[0][e])); c[e][n+1]=r*c[4+e][n]; c[2+e][n+1]=r*c[6+e][n]; } for(int j=0;j<8;j++)raisonnable(c[j][n+1]); } }
};
template<class T> static inline T horner(const T*c,I t){T r=c[N];for(int n=N-1;n>=0;n--)r=t*r+c[n];return r;}
template<class T> static inline I hornerv(const T*c,I t){I r=val_(c[N]);for(int n=N-1;n>=0;n--)r=t*r+val_(c[n]);return r;}
static inline I puis(I t,int n){I r(1);for(int i=0;i<n;i++)r=r*t;return r;}
// un pas de duree h. Y contient la solution (et ses derivees) sur [0,h] des que  somme_{n<=N} c_n [0,h]^n + c_{N+1}(Y) [0,h]^{N+1}  est dans l'interieur de Y ; alors z(t) = somme c_n t^n + R t^{N+1}, R = c_{N+1}(Y).
template<class T> struct Pas{ Serie<T> S,Q; T R[8],Y[8],P[8];
  bool essaie(double hh,double tv){ propre(); if(tente(hh,tv))return true; feclearexcept(MAUVAIS); return false; }
  bool tente(double hh,double tv){ for(int j=0;j<8;j++){for(int q=0;q<8;q++){T u=horner(S.c[j],I(hh*q/8,q==7?hh:hh*(q+1)/8));P[j]=q?reunion(P[j],u):u;}Y[j]=gonfle(P[j]);} try{Q.calc(Y,N+1);}catch(Echec&){return false;} I tp=I(0,puis(I(hh),N+1).u); for(int j=0;j<8;j++){R[j]=Q.c[j][N+1];T w=tp*R[j];if(!(mag(val_(w))<tv)||!dedans(P[j]+w,Y[j]))return false;} return true; }
  T val(int j,I t)const{return horner(S.c[j],t)+puis(t,N+1)*R[j];} I valv(int j,I t)const{return hornerv(S.c[j],t)+puis(t,N+1)*val_(R[j]);} };
typedef D1<8> C8; typedef D2<8> E8; typedef D1<5> C5; typedef D2<5> E5;
static inline int ij4(int i,int j){if(i>j)swap(i,j);return i*4-i*(i-1)/2+(j-i);} static inline int ij5(int i,int j){if(i>j)swap(i,j);return i*5-i*(i-1)/2+(j-i);}
// ---- de l'alignement vers l'espace cartesien : corps i en -a_i^2 sur l'axe, k en 0, j en +a_j^2 ; vitesses : le long de l'axe -b_i/(2a_i) et b_j/(2a_j) ;
// en travers (r_jk, r_ik, -(r_ik+r_jk)) fois une constante, seule possibilite a moment cinetique et quantite de mouvement nuls ; la constante (positive) vient de l'energie.
template<class T> static void entre(int k,const T*x,T*z){ int i=k==0?1:0,j=k==2?1:2; T ri=sqr(x[0]),rj=sqr(x[1]),s=ri+rj; T pi=I(-.5)*(x[2]*inv(x[0])),pj=I(.5)*(x[3]*inv(x[1])),pk=T(0.)-(pi+pj);
  T U=inv(ri)+inv(rj)+inv(s); T c2=(I(2)*(U-T(1.))-(sqr(pi)+sqr(pj)+sqr(pk)))*inv(sqr(ri)+sqr(rj)+sqr(s)),c=rac(c2);
  T q[3][2],v[3][2]; q[i][0]=T(0.)-ri;q[j][0]=rj;q[k][0]=T(0.);for(int e=0;e<3;e++)q[e][1]=T(0.); v[i][0]=pi;v[j][0]=pj;v[k][0]=pk; v[i][1]=rj*c;v[j][1]=ri*c;v[k][1]=T(0.)-s*c;
  for(int e=0;e<2;e++){z[e]=q[0][e]-q[2][e];z[2+e]=q[1][e]-q[2][e];z[4+e]=v[0][e]-v[2][e];z[6+e]=v[1][e]-v[2][e];} }
// ---- retour : coordonnees sur l'alignement d'arrivee, corps k au milieu, signes si, sj de a_i et a_j
template<class T> static void sors(int k,int si,int sj,const T*z,T*x){ int i=k==0?1:0,j=k==2?1:2; T q[3][2],p[3][2]; I t=inv(I(3)); for(int e=0;e<2;e++){q[0][e]=z[e];q[1][e]=z[2+e];q[2][e]=T(0.);p[0][e]=t*(I(2)*z[4+e]-z[6+e]);p[1][e]=t*(I(2)*z[6+e]-z[4+e]);p[2][e]=T(0.)-t*(z[4+e]+z[6+e]);}
  int o[2]={i,j},s[2]={si,sj}; for(int m=0;m<2;m++){int b=o[m]; T dx=q[b][0]-q[k][0],dy=q[b][1]-q[k][1],r=rac(sqr(dx)+sqr(dy)),a=I(s[m])*rac(r); x[m]=a; x[2+m]=I(2)*(a*((p[b][0]*dx+p[b][1]*dy)*inv(r)));} }
template<class T> static T aire(const T*z){return z[0]*z[3]-z[1]*z[2];} static I daire(const I*z){return z[4]*z[3]+z[0]*z[7]-z[5]*z[2]-z[1]*z[6];}
static void dists(const I*z,I*r){r[0]=rac(sqr(z[0])+sqr(z[1]));r[1]=rac(sqr(z[2])+sqr(z[3]));r[2]=rac(sqr(z[0]-z[2])+sqr(z[1]-z[3]));}
// inverse d'une matrice reelle W : G inverse approche, E = I - G W petit (norme e), W^-1 = somme E^n G, donc |W^-1 - G| <= K g e/(1-e) coefficient par coefficient (g = plus grand coefficient de G)
template<int K> static void inverse(const double W[K][K],I R[K][K]){ double A[K][2*K];for(int i=0;i<K;i++)for(int j=0;j<2*K;j++)A[i][j]=j<K?W[i][j]:(i==j-K);
  for(int c=0;c<K;c++){int p=c;for(int r=c;r<K;r++)if(fabs(A[r][c])>fabs(A[p][c]))p=r;for(int j=0;j<2*K;j++)swap(A[c][j],A[p][j]);double q=A[c][c];for(int j=0;j<2*K;j++)A[c][j]/=q;for(int r=0;r<K;r++)if(r!=c){double f=A[r][c];for(int j=0;j<2*K;j++)A[r][j]-=f*A[c][j];}}
  double e=0;for(int i=0;i<K;i++){double t=0;for(int j=0;j<K;j++){I x(i==j?1.:0.);for(int k=0;k<K;k++)x=x-I(A[i][K+k])*I(W[k][j]);t=up(t+mag(x));}e=ma_(e,t);} if(!(e<1e-3))throw Echec("base mal conditionnee"); double g=0;for(int k=0;k<K;k++)for(int j=0;j<K;j++)g=ma_(g,fabs(A[k][K+j]));
  double r=up(up(up(K*g)*e)/dn(1-e)); if(!(r<1e-3))throw Echec("base mal conditionnee"); for(int i=0;i<K;i++)for(int j=0;j<K;j++)R[i][j]=I(dn(A[i][K+j]-r),up(A[i][K+j]+r)); }

struct Boite{int k,sg;double c[4],W[4][4];};
struct Vol{I F0[4],J[4][4],H[4][10];double dmin;int pas;double T;};
// vol de la boite { c + W diag(t) x , x dans [-1,1]^4 } jusqu'a l'alignement suivant, qui doit etre celui du corps k1.
// F0 = image du centre, J = derivee au centre, H = derivees secondes encadrees sur toute la boite. L'ensemble est porte sous la forme :
//   centre dans zc + B e ; derivee au centre dans Mc + B R ; derivees secondes, sur toute la boite, dans Nc + B S   (zc, Mc, Nc, B exacts ; e, R, S intervalles ; B redressee a chaque pas : Lohner).
static Vol vol(const Boite&B0,const I*c,const double*t,int k1){ static thread_local Pas<I> pi; static thread_local Pas<C8> pc; static thread_local Pas<E8> pe;
  Vol V; V.dmin=1e9;V.pas=0;V.T=0; int k=B0.k,i=k==0?1:0,j=k==2?1:2; double zc[8],Mc[8][4],Nc[8][10],B[8][8]; I e[8],R[8][4],S[8][10];
  { D1<4> x[4],z[8]; D2<4> X[4],Z[8]; for(int a=0;a<4;a++){I s=c[a];for(int m=0;m<4;m++){I g=I(B0.W[a][m])*I(t[m]);x[a].d[m]=X[a].d[m]=g;s=s+g*UN;}x[a].v=c[a];X[a].v=s;} entre(k,x,z);entre(k,X,Z);
    for(int a=0;a<8;a++){ zc[a]=mil(z[a].v);e[a]=z[a].v-I(zc[a]); for(int m=0;m<4;m++){Mc[a][m]=mil(z[a].d[m]);R[a][m]=z[a].d[m]-I(Mc[a][m]);} for(int m=0;m<10;m++){Nc[a][m]=mil(Z[a].h[m]);S[a][m]=Z[a].h[m]-I(Nc[a][m]);} for(int b=0;b<8;b++)B[a][b]=a==b; } }
  int sig=0; bool mono=true;
  for(;;){ if(++V.pas>400)throw Echec("trop de pas");
    // la boite entiere : centre Zc, derivee au centre J0, derivees secondes N0, derivee partout M0, positions X
    I Zc[8],J0[8][4],N0[8][10],M0[8][4],X[8]; for(int a=0;a<8;a++){ I q(zc[a]);for(int b=0;b<8;b++)q=q+I(B[a][b])*e[b];Zc[a]=q; for(int m=0;m<4;m++){I r(Mc[a][m]);for(int b=0;b<8;b++)r=r+I(B[a][b])*R[b][m];J0[a][m]=r;} for(int m=0;m<10;m++){I r(Nc[a][m]);for(int b=0;b<8;b++)r=r+I(B[a][b])*S[b][m];N0[a][m]=r;} }
    auto plein=[&](const I*z,const I D[8][4],const I H[8][10],I*x,I M[8][4]){ for(int a=0;a<8;a++){ x[a]=z[a]; for(int m=0;m<4;m++){x[a]=x[a]+D[a][m]*UN;I r=D[a][m];for(int l=0;l<4;l++)r=r+H[a][ij4(m,l)]*UN;M[a][m]=r;} for(int m=0;m<4;m++)for(int l=m;l<4;l++)x[a]=x[a]+H[a][ij4(m,l)]*(l==m?I(0,.5):UN); } };
    plein(Zc,J0,N0,X,M0);
    { I z[8];for(int a=0;a<8;a++)z[a]=I(zc[a]);pi.S.calc(z,N); C8 x[8];for(int a=0;a<8;a++){x[a].v=Zc[a];x[a].d[a]=I(1);}pc.S.calc(x,N); E8 y[8];for(int a=0;a<8;a++){y[a].v=X[a];y[a].d[a]=I(1);}pe.S.calc(y,N); }
    double h=1e9; for(int a=0;a<8;a++)for(int n=N-1;n<=N;n++){double m=mag(pi.S.c[a][n]);if(m>0)h=mi_(h,pow(1e-17/m,1./n));}
    // passage du centre dans ce pas, ou peu apres ?
    auto A=[&](double s){double y[4];for(int a=0;a<4;a++){double r=0;for(int n=N;n>=0;n--)r=r*s+mil(pi.S.c[a][n]);y[a]=r;}return y[0]*y[3]-y[1]*y[2];};
    double t0=-1; if(sig){ double av=0;for(int m=1;m<=56;m++){double s=h*m/40;if(A(s)*sig<0){double lo=av,hi=s;for(int q=0;q<60;q++){double c=.5*(lo+hi);if(A(c)*sig>0)lo=c;else hi=c;}t0=.5*(lo+hi);break;}av=s;} }
    bool fin=false; if(t0>=0){ if(t0>.7*h)h=.5*t0; else fin=true; }
    int ess=0; while(!(pi.essaie(h,1e-15)&&pc.essaie(h,1e-15)&&pe.essaie(h,1e-9))){h*=.8;if(fin&&t0>.7*h){h=.5*t0;fin=false;}if(++ess>60)throw Echec("pas trop petit");}
    // a l'instant s : image z du centre, derivee D au centre, derivees secondes H sur la boite ; version « decomposee » pour le pas suivant : y0 = image de zc, GB = Dc B, GM = Dc Mc, KB = Dx B, KN = Dx Nc + D2x(M0,M0)
    struct Etat{I y0[8],GB[8][8],GM[8][4],KB[8][8],KN[8][10],z[8],D[8][4],H[8][10];}; static thread_local Etat E;
    auto etat=[&](I s){ for(int a=0;a<8;a++){ E.y0[a]=pi.val(a,s); C8 u=pc.val(a,s); E8 w=pe.val(a,s); for(int m=0;m<8;m++){I p(0),q(0);for(int b=0;b<8;b++){p=p+u.d[b]*I(B[b][m]);q=q+w.d[b]*I(B[b][m]);}E.GB[a][m]=p;E.KB[a][m]=q;} for(int m=0;m<4;m++){I p(0);for(int b=0;b<8;b++)p=p+u.d[b]*I(Mc[b][m]);E.GM[a][m]=p;}
        for(int m=0;m<4;m++)for(int l=m;l<4;l++){ I q(0); for(int b=0;b<8;b++)q=q+w.d[b]*I(Nc[b][ij4(m,l)]); int n=0; for(int b=0;b<8;b++)for(int g=b;g<8;g++,n++)q=q+w.h[n]*(b==g?M0[b][m]*M0[b][l]:M0[b][m]*M0[g][l]+M0[g][m]*M0[b][l]); E.KN[a][ij4(m,l)]=q; }
        I z=E.y0[a];for(int b=0;b<8;b++)z=z+E.GB[a][b]*e[b];E.z[a]=z; for(int m=0;m<4;m++){I q=E.GM[a][m];for(int b=0;b<8;b++)q=q+E.GB[a][b]*R[b][m];E.D[a][m]=q;} for(int m=0;m<10;m++){I q=E.KN[a][m];for(int b=0;b<8;b++)q=q+E.KB[a][b]*S[b][m];E.H[a][m]=q;} } };
    auto partout=[&](I s,I*x,I M[8][4]){ etat(s); plein(E.z,E.D,E.H,x,M); };
    I y[8],M[8][4],r[3]; double ta=h,tb=h; if(fin){ partout(I(t0),y,M); double w=1.5*mag(aire(y))/ma_(1e-300,mig(daire(y))); if(!(t0-w>0&&t0+w<h))throw Echec("instant d'arrivee mal cerne"); ta=t0-w;tb=t0+w; }
    // sur 24 morceaux du pas : les distances restent > 0, et l'aire garde son signe. Trois raisons possibles, morceau par morceau : l'aire est encadree d'un seul cote de 0 ;
    // ou elle s'eloigne de 0 depuis le depart (derivee du bon signe sans interruption) ; ou elle s'approche de 0 jusqu'a la fin du pas, ou elle a encore le bon signe.
    double bout=fin?ta:h; const int m24=24; int sb[24]; bool net[24]; for(int q=0;q<m24;q++){ I s(bout*q/m24,q==m24-1?bout:bout*(q+1)/m24); for(int a=0;a<8;a++)y[a]=pe.valv(a,s); dists(y,r); for(int p=0;p<3;p++){V.dmin=mi_(V.dmin,r[p].l);if(!(r[p].l>0))throw Echec("choc possible");} sb[q]=sgn(daire(y)); if(!sig){sig=sb[0];if(!sig)throw Echec("depart tangent");} net[q]=sgn(aire(y))==sig; if(!net[q]&&sb[q]==0){partout(s,y,M);net[q]=sgn(aire(y))==sig;} }
    { partout(I(bout),y,M); if(sgn(aire(y))!=sig)throw Echec("alignement avant la fin du pas"); int q0=0,q1=m24; while(mono&&q0<m24&&sb[q0]==sig)q0++; mono=mono&&q0==m24; while(q1>q0&&sb[q1-1]==-sig)q1--; for(int q=q0;q<q1;q++)if(!net[q])throw Echec("alignement non prevu"); }
    if(fin){ I T(ta,tb); partout(I(tb),y,M); if(sgn(aire(y))!=-sig)throw Echec("arrivee trop tard"); partout(T,y,M); dists(y,r); for(int p=0;p<3;p++){V.dmin=mi_(V.dmin,r[p].l);if(!(r[p].l>0))throw Echec("choc a l'arrivee");} if(sgn(daire(y))!=-sig)throw Echec("arrivee non transverse");
      // corps du milieu : produit scalaire negatif des deux ecarts
      I q3[3][2];for(int a=0;a<2;a++){q3[0][a]=y[a];q3[1][a]=y[2+a];q3[2][a]=I(0);} int i1=k1==0?1:0,j1=k1==2?1:2; I ps=(q3[i1][0]-q3[k1][0])*(q3[j1][0]-q3[k1][0])+(q3[i1][1]-q3[k1][1])*(q3[j1][1]-q3[k1][1]); if(!(ps.u<0))throw Echec("un autre corps est au milieu a l'arrivee");
      // signes a l'arrivee : a_k vient de prendre le signe de b_k (B0.sg), les deux autres n'ont pas change
      int si[3]; si[k]=B0.sg; si[i]=sgn(c[0]); si[j]=sgn(c[1]); if(!si[i]||!si[j])throw Echec("signes");
      // passage : jets en (t,x1..x4) de l'etat ; T(x) = instant ou l'aire s'annule ; image = sortie(T(x),x)
      { E5 z[8],xf[4]; static thread_local Serie<C8> s1; C8 u[8];for(int a=0;a<8;a++){u[a].v=y[a];u[a].d[a]=I(1);} s1.calc(u,1); for(int a=0;a<8;a++){ z[a].v=y[a]; z[a].d[0]=s1.c[a][1].v; I q(0);for(int b=0;b<8;b++)q=q+s1.c[a][1].d[b]*s1.c[b][1].v; z[a].h[ij5(0,0)]=q; for(int m=0;m<4;m++){z[a].d[1+m]=M[a][m];I p(0);for(int b=0;b<8;b++)p=p+s1.c[a][1].d[b]*M[b][m];z[a].h[ij5(0,1+m)]=p;for(int l=m;l<4;l++)z[a].h[ij5(1+m,1+l)]=E.H[a][ij4(m,l)];} }
        E5 ar=aire(z); I it=-inv(ar.d[0]),t1[4],t2[10]; for(int m=0;m<4;m++)t1[m]=ar.d[1+m]*it; auto der=[&](const E5&f,int m,int l){return f.h[ij5(1+m,1+l)]+f.h[ij5(0,1+m)]*t1[l]+f.h[ij5(0,1+l)]*t1[m]+f.h[ij5(0,0)]*(t1[m]*t1[l]);}; for(int m=0;m<4;m++)for(int l=m;l<4;l++)t2[ij4(m,l)]=der(ar,m,l)*it;
        sors(k1,si[i1],si[j1],z,xf); for(int a=0;a<4;a++)for(int m=0;m<4;m++)for(int l=m;l<4;l++)V.H[a][ij4(m,l)]=der(xf[a],m,l)+xf[a].d[0]*t2[ij4(m,l)]; }
      // le centre : instant d'arrivee [a0,b0], image, derivee
      { double w=1e-13,a0=ma_(ta,t0-w),b0=mi_(tb,t0+w); for(int g=0;;g++){ etat(I(a0));bool ok1=sgn(aire(E.z))==sig;etat(I(b0));bool ok2=sgn(aire(E.z))==-sig;if(ok1&&ok2)break;if(g==40)throw Echec("instant d'arrivee du centre");double d=b0-a0;if(!ok1)a0=ma_(ta,a0-2*d);if(!ok2)b0=mi_(tb,b0+2*d); }
        etat(I(a0,b0)); C5 z[8],xf[4]; static thread_local Serie<I> s1; s1.calc(E.z,1); for(int a=0;a<8;a++){z[a].v=E.z[a];z[a].d[0]=s1.c[a][1];for(int m=0;m<4;m++)z[a].d[1+m]=E.D[a][m];} C5 ar=aire(z); I it=-inv(ar.d[0]); sors(k1,si[i1],si[j1],z,xf); for(int a=0;a<4;a++){V.F0[a]=xf[a].v;for(int m=0;m<4;m++)V.J[a][m]=xf[a].d[1+m]+xf[a].d[0]*(ar.d[1+m]*it);} }
      V.T+=t0; return V; }
    // pas suivant : nouvelle base = colonnes de Dc B redressees, les plus lourdes d'abord
    etat(I(h)); double P[8]; int o[8]; for(int b=0;b<8;b++){double n=0,l=0;for(int a=0;a<8;a++)n+=mil(E.GB[a][b])*mil(E.GB[a][b]);for(int q=0;q<4;q++)l+=mag(R[b][q]);for(int q=0;q<10;q++)l+=mag(S[b][q]);l+=mag(e[b]);P[b]=sqrt(n)*(l+1e-300);o[b]=b;} sort(o,o+8,[&](int a,int b){return P[a]>P[b];});
    double Q[8][8]; for(int b=0;b<8;b++){double x[8];for(int a=0;a<8;a++)x[a]=mil(E.GB[a][o[b]]);double n0=0;for(double u:x)n0+=u*u;for(int g=0;g<2;g++)for(int p=0;p<b;p++){double d=0;for(int a=0;a<8;a++)d+=x[a]*Q[a][p];for(int a=0;a<8;a++)x[a]-=d*Q[a][p];}double n=0;for(double u:x)n+=u*u;if(!(n>1e-24*n0))throw Echec("base degeneree");for(int a=0;a<8;a++)Q[a][b]=x[a]/sqrt(n);}
    I Qi[8][8],G[8][8],K[8][8]; inverse<8>(Q,Qi); for(int a=0;a<8;a++)for(int b=0;b<8;b++){I p(0),q(0);for(int g=0;g<8;g++){p=p+Qi[a][g]*E.GB[g][b];q=q+Qi[a][g]*E.KB[g][b];}G[a][b]=p;K[a][b]=q;}
    I e1[8],R1[8][4],S1[8][10],dz[8],dM[8][4],dN[8][10]; for(int a=0;a<8;a++){zc[a]=mil(E.y0[a]);dz[a]=E.y0[a]-I(zc[a]);for(int m=0;m<4;m++){Mc[a][m]=mil(E.GM[a][m]);dM[a][m]=E.GM[a][m]-I(Mc[a][m]);}for(int m=0;m<10;m++){Nc[a][m]=mil(E.KN[a][m]);dN[a][m]=E.KN[a][m]-I(Nc[a][m]);}}
    for(int a=0;a<8;a++){ I q(0);for(int b=0;b<8;b++)q=q+G[a][b]*e[b]+Qi[a][b]*dz[b];e1[a]=q; for(int m=0;m<4;m++){I p(0);for(int b=0;b<8;b++)p=p+G[a][b]*R[b][m]+Qi[a][b]*dM[b][m];R1[a][m]=p;} for(int m=0;m<10;m++){I p(0);for(int b=0;b<8;b++)p=p+K[a][b]*S[b][m]+Qi[a][b]*dN[b][m];S1[a][m]=p;} }
    for(int a=0;a<8;a++){e[a]=e1[a];for(int m=0;m<4;m++)R[a][m]=R1[a][m];for(int m=0;m<10;m++)S[a][m]=S1[a][m];for(int b=0;b<8;b++)B[a][b]=Q[a][b];} V.T+=h; } }
// ---- donnees et enchainement
struct Donnees{map<string,vector<double>> d;Donnees(const char*f){ifstream i(f);string l;while(getline(i,l)){istringstream s(l);string n,x;s>>n;while(s>>x){double y=strtod(x.c_str(),0);if(!(fabs(y)<1e9))throw Echec("donnee aberrante : "+n);d[n].push_back(y);}}}const vector<double>&operator[](const string&n){if(!d.count(n))throw Echec("donnee absente : "+n);return d[n];}};
static Boite lit(Donnees&d,const string&n){Boite b;auto s=d[n+"_s"],c=d[n+"_c"],w=d[n+"_W"];if(s.size()!=2||c.size()!=4||w.size()!=16)throw Echec("donnee mal formee : "+n);b.k=int(s[0]);b.sg=int(s[1]);for(int e=0;e<4;e++){b.c[e]=c[e];for(int j=0;j<4;j++)b.W[e][j]=w[4*j+e];}return b;}
struct Reglages{double p1,p2,mx,my;};
static double pire1=0,pire2=0,dmin=1e9;static int npas=0,nvols=0;
// recouvrement A => M : F(x) = image de { c + W diag(t) x } lue dans M, F(x) = f0 + L x + 1/2 H(x,x). On choisit les tailles t1 de M et des seuils d1, d2 < 1 avec
//   (1) |x1| >= d1 : F1 du signe de x1 L11, |F1| > t1[0] ;  (2) |x1| <= d1, |x2| >= d2 : F2 du signe de x2 L22, |F2| > t1[1] ;  (3) |x1| <= d1, |x2| <= d2 : |F3| < t1[2], |F4| < t1[3].
static void maillon(const Boite&A,const I*c,const double*t,const Boite&M,double*t1,const Reglages&R,bool parle){ if(M.k==A.k)throw Echec("deux fois le meme corps"); Vol V=vol(A,c,t,M.k); nvols++;npas+=V.pas;dmin=mi_(dmin,V.dmin);
  int sk=M.k==(A.k==0?1:0)?sgn(c[0]):sgn(c[1]); if(M.sg!=-sk)throw Echec("sens de traversee"); // a_k1 change de signe
  I Wi[4][4],f0[4],L[4][4],H[4][10];inverse<4>(M.W,Wi);for(int a=0;a<4;a++){I s(0);for(int e=0;e<4;e++)s=s+Wi[a][e]*(V.F0[e]-I(M.c[e]));f0[a]=s;for(int j=0;j<4;j++){I q(0);for(int e=0;e<4;e++)q=q+Wi[a][e]*V.J[e][j];L[a][j]=q;}for(int j=0;j<10;j++){I q(0);for(int e=0;e<4;e++)q=q+Wi[a][e]*V.H[e][j];H[a][j]=q;}}
  auto Q=[&](int a,const double*x){I s(0);for(int i=0;i<4;i++)for(int j=i;j<4;j++)s=s+I(i==j?.5:1.)*I(mag(H[a][ij4(i,j)]))*(I(x[i])*I(x[j]));return s;};
  double x[4]={1,1,1,1}; I g1(mig(L[0][0])),g2(mig(L[1][1]));
  I E1=I(mag(f0[0]))+I(mag(L[0][1]))+I(mag(L[0][2]))+I(mag(L[0][3]))+Q(0,x); t1[0]=mi_(R.p1,((g1-E1)*inv(I(1+R.mx))).l); if(!(t1[0]>0))throw Echec("pas de place dans la direction 1"); double d1=((I(t1[0])+E1)*inv(g1)).u*(1+1e-12); if(!(d1<1)||!((g1*I(d1)-E1).l>t1[0]))throw Echec("(1)");
  x[0]=d1; I E2=I(mag(f0[1]))+I(mag(L[1][0]))*I(d1)+I(mag(L[1][2]))+I(mag(L[1][3]))+Q(1,x); t1[1]=mi_(R.p2,((g2-E2)*inv(I(1+R.mx))).l); if(!(t1[1]>0))throw Echec("pas de place dans la direction 2"); double d2=((I(t1[1])+E2)*inv(g2)).u*(1+1e-12); if(!(d2<1)||!((g2*I(d2)-E2).l>t1[1]))throw Echec("(2)");
  x[1]=d2; for(int a=2;a<4;a++){I E=I(mag(f0[a]))+Q(a,x);for(int j=0;j<4;j++)E=E+I(mag(L[a][j]))*I(x[j]);t1[a]=E.u*(1+R.my);if(!(E.u<t1[a]))throw Echec("(3)");}
  pire1=ma_(pire1,d1);pire2=ma_(pire2,d2); if(parle){printf("   corps %d -> %d  d1=%.3f d2=%.3f  tailles x %.2e %.2e  y %.2e %.2e  (%d pas)\n",A.k+1,M.k+1,d1,d2,t1[0],t1[1],t1[2],t1[3],V.pas);fflush(stdout);} }
// les boites de B, A et K doivent etre exactement symetriques : le renversement du temps, compose avec l'echange des corps i et j, s'ecrit
// (a_i,a_j,b_i,b_j) -> (s a_j, s a_i, -s b_j, -s b_i), s = signe de a_i a_j ; il doit fixer le centre et echanger chaque direction etiree avec la direction contractee de meme rang.
// le corps du milieu doit etre le 3 en B et en A, le 2 en K
static void symetrique(const Boite&B,const string&n,int milieu){ if(B.k!=milieu-1)throw Echec("mauvais corps au milieu : "+n); double s=B.c[0]*B.c[1]>0?1:-1; bool ok=B.c[0]==s*B.c[1]&&B.c[2]==-s*B.c[3]&&B.c[0]!=0; for(int j=0;j<2;j++)ok=ok&&B.W[0][2+j]==s*B.W[1][j]&&B.W[1][2+j]==s*B.W[0][j]&&B.W[2][2+j]==-s*B.W[3][j]&&B.W[3][2+j]==-s*B.W[2][j]; if(!ok)throw Echec("boite non symetrique : "+n); }
int main(int c,char**v){ string ou="lecture"; try{ Donnees d(c>1?v[1]:"boites.txt"); feclearexcept(FE_ALL_EXCEPT); const vector<double>&T=d["tailles"]; if(T.size()!=8)throw Echec("tailles"); const double r1=T[0],r2=T[1],a1=T[2],a2=T[3]; const int bascule=int(T[6]); vector<double> mots[2]={d["P_mot"],d["Q_mot"]}; const Boite B0=lit(d,"P0");
  symetrique(B0,"B",3);symetrique(lit(d,"P"+to_string(mots[0].size())),"A",3);symetrique(lit(d,"Q"+to_string(mots[1].size())),"K",2); printf("boites de B, A et K : symetriques\n");
  for(int ch=0;ch<2;ch++){ string nom=ch?"Q":"P"; printf("%s\n",ch?"Q : de la porte de sortie (boite de B) a K":"P : de B a A"); int n=mots[ch].size(); Boite A=B0; I cc[4]; for(int e=0;e<4;e++)cc[e]=I(A.c[e]); double t[4]={r1,r2,r1,r2};
    if(ch){ const vector<double>&xq=d["xq"]; if(xq.size()!=2)throw Echec("xq"); if(!((I(fabs(xq[0]))+I(a1)).u<r1&&(I(fabs(xq[1]))+I(a2)).u<r2))throw Echec("la porte de sortie deborde de la boite de B"); for(int e=0;e<4;e++)cc[e]=I(B0.c[e])+I(B0.W[e][0])*I(xq[0])+I(B0.W[e][1])*I(xq[1]); t[0]=a1;t[1]=a2; }
    for(int k=1;k<=n;k++){ ou=nom+to_string(k); Boite M=lit(d,nom+to_string(k)); if(M.k!=int(mots[ch][k-1])-1)throw Echec("mot"); double t1[4]; Reglages R{ch&&k>=bascule?T[7]:T[4],T[5],.1,.05}; maillon(A,cc,t,M,t1,R,true); propre(); A=M; for(int e=0;e<4;e++){t[e]=t1[e];cc[e]=I(M.c[e]);} }
    printf("  arrivee en %s : etirees >= %.3g %.3g ; contractees <= %.3g %.3g\n",ch?"K":"A",t[0],t[1],t[2],t[3]); if(!(t[0]>t[2]&&t[1]>t[3]))throw Echec("pas de taille commune a l'arrivee"); }
  printf("PROUVE ; %d vols, %d pas, distances > %.4f, pires d1 d2 %.3f %.3f\n",nvols,npas,dmin,pire1,pire2); return 0; }catch(exception&e){printf("ECHEC en %s : %s\n",ou.c_str(),e.what());return 1;} }
