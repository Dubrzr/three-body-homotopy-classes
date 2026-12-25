// Algebre des series entieres en 4 variables y=(y1,y2,y3,y4), |y|<=1, norme = somme des valeurs absolues des coefficients (algebre de Banach).
// Un element = polynome (coefficients doubles, poids i+j+POI*(k+l) <= DEG) + erreur e (norme) : arrondis et termes tronques sont tous dans e.
#pragma once
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
#ifndef DEG
#define DEG 7
#endif
#ifndef POI
#define POI 2
#endif
constexpr int compte_(int d,int w){int c=0;for(int q=0;w*q<=d;q++){int s=d-w*q;c+=(q+1)*(s+1)*(s+2)/2;}return c;}
static const int NM=compte_(DEG,POI);
static const double UU=0x1p-53,SU=1+1e-12;              // SU couvre jusqu'a 9000 arrondis relatifs dans les calculs de rayons (quantites positives)
struct Mono{int i,j,k,l,w;};struct Run{int off,len,w,k,l,s;};struct Ax{short src,len,dst;};
static Mono MO[NM];static std::vector<Run> RU;static std::vector<Ax> AX[NM];static double KM[DEG+1];   // KM[m] : nombre maximal de termes sommes dans un coefficient de poids m
static int idx(int i,int j,int k,int l){int s=i+j;for(auto&r:RU)if(r.k==k&&r.l==l&&r.s==s)return r.off+i;return -1;}
static bool initA=[]{int o=0;for(int q=0;POI*q<=DEG;q++)for(int k=0;k<=q;k++)for(int s=0;s<=DEG-POI*q;s++){RU.push_back({o,s+1,s+POI*q,k,q-k,s});for(int i=0;i<=s;i++)MO[o++]={i,s-i,k,q-k,s+POI*q};}
  int cnt[NM]={0};for(int a=0;a<NM;a++)for(auto&r:RU)if(r.w+MO[a].w<=DEG){int d=idx(MO[a].i,MO[a].j+r.s,MO[a].k+r.k,MO[a].l+r.l);AX[a].push_back({(short)r.off,(short)r.len,(short)d});for(int t=0;t<r.len;t++)cnt[d+t]++;}
  for(int m=0;m<=DEG;m++)KM[m]=0;for(int a=0;a<NM;a++)KM[MO[a].w]=std::max(KM[MO[a].w],(double)cnt[a]);return true;}();
struct Po{double c[NM];double e;double n[DEG+1];
  double nr()const{double s=e;for(int m=0;m<=DEG;m++)s+=n[m];return s*SU;}     // norme (majorant)
  double np()const{double s=0;for(int m=0;m<=DEG;m++)s+=n[m];return s*SU;}
  double dev()const{double s=e;for(int m=0;m<=DEG;m++)s+=n[m];return std::max(0.,s*SU-std::fabs(c[0])*(1-1e-14));}   // ecart maximal a c[0]
  void fin(){for(int m=0;m<=DEG;m++)n[m]=0;for(auto&r:RU){double s=0;for(int t=0;t<r.len;t++)s+=std::fabs(c[r.off+t]);n[r.w]+=s;}for(int m=0;m<=DEG;m++)n[m]*=SU;}};
static Po zero(){Po r;std::memset(&r,0,sizeof r);return r;} static Po cst(double x){Po r=zero();r.c[0]=x;r.n[0]=std::fabs(x);return r;} static Po var(int v){Po r=zero();int a=v==0?idx(1,0,0,0):v==1?idx(0,1,0,0):v==2?idx(0,0,1,0):idx(0,0,0,1);r.c[a]=1;r.n[MO[a].w]=1;return r;}
static inline Po operator+(const Po&a,const Po&b){Po r;for(int i=0;i<NM;i++)r.c[i]=a.c[i]+b.c[i];r.fin();r.e=(a.e+b.e+r.np()*UU)*SU;return r;}
static inline Po operator-(const Po&a,const Po&b){Po r;for(int i=0;i<NM;i++)r.c[i]=a.c[i]-b.c[i];r.fin();r.e=(a.e+b.e+r.np()*UU)*SU;return r;}
static inline Po operator-(const Po&a){Po r=a;for(int i=0;i<NM;i++)r.c[i]=-r.c[i];return r;}
static inline Po operator*(double s,const Po&a){Po r;for(int i=0;i<NM;i++)r.c[i]=s*a.c[i];r.fin();r.e=(std::fabs(s)*a.e+r.np()*UU)*SU;return r;}
// somme de produits a[i]*b[n-i]
struct Acc{double c[NM];double S[DEG+1];double t,er;int nb;void init(){std::memset(this,0,sizeof *this);}
  void add(const Po&a,const Po&b,double sg=1){nb++;for(int q=0;q<NM;q++){double f=sg*a.c[q];if(f==0)continue;for(auto&x:AX[q]){double*d=c+x.dst;const double*s=b.c+x.src;for(int u=0;u<x.len;u++)d[u]+=f*s[u];}}
    double as=std::fabs(sg);for(int m=0;m<=DEG;m++){double x=as*a.n[m];for(int k=0;k<=DEG;k++)if(m+k<=DEG)S[m+k]+=x*b.n[k];else t+=x*b.n[k];}er+=as*(a.np()*b.e+a.e*b.nr());}
  Po fin()const{Po r;std::memcpy(r.c,c,sizeof c);r.fin();double s=0;for(int m=0;m<=DEG;m++)s+=(KM[m]*nb+2)*S[m];r.e=(er+t+s*UU)*SU*SU;return r;}};
static inline Po operator*(const Po&a,const Po&b){Acc A;A.init();A.add(a,b);return A.fin();}
static inline Po dot(const Po*a,const Po*b,int n){Acc A;A.init();for(int i=0;i<=n;i++)A.add(a[i],b[n-i]);return A.fin();}
struct EchecA{const char*q;double x;};
static Po invP(const Po&g){Po h=cst(1/g.c[0]);Po g0=g;g0.e=0;for(int it=0;it<6;it++){Po t=cst(2)-g0*h;t.e=0;h=h*t;h.e=0;}Po d=cst(1)-g*h;double q=d.nr();if(!(q<.5))throw EchecA{"inverse",q};h.e=h.np()*q/(1-q)*SU;return h;}
static Po racP(const Po&g){if(!(g.c[0]>0))throw EchecA{"racine",g.c[0]};Po h=cst(std::sqrt(g.c[0])),g0=g;g0.e=0;for(int it=0;it<7;it++){Po i=invP(h);i.e=0;h=.5*(h+g0*i);h.e=0;}Po i=invP(h),d=(g-h*h)*(i*i);double q=d.nr();if(!(q<.5))throw EchecA{"racine",q};h.e=h.np()*q*SU;return h;}
