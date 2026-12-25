// Noyaux vectorises (AVX2) : memes calculs que cert.h, quatre voies a la fois (voies = paires de corps pour le centre, voies = directions pour les pentes).
#pragma once
#include "cert.h"
#include <immintrin.h>
typedef double v4 __attribute__((vector_size(32)));
static inline v4 va(v4 x){return (v4)_mm256_andnot_pd(_mm256_set1_pd(-0.0),(__m256d)x);} static inline v4 v1_(double x){return (v4)_mm256_set1_pd(x);} static inline v4 vfma(v4 a,v4 b,v4 c){return (v4)_mm256_fmadd_pd((__m256d)a,(__m256d)b,(__m256d)c);} static inline v4 vfms(v4 a,v4 b,v4 c){return (v4)_mm256_fmsub_pd((__m256d)a,(__m256d)b,(__m256d)c);}
static inline v4 rot1(v4 x){return (v4)_mm256_permute4x64_pd((__m256d)x,0xC9);} static inline v4 rot2(v4 x){return (v4)_mm256_permute4x64_pd((__m256d)x,0xD2);} // voies (1,2,0,3) et (2,0,1,3)
struct Dv{v4 h,l,e;}; struct Bv{v4 m,e;};
static inline v4 upv(v4 x){return x*v1_(UP)+v1_(MIN);}
static inline void ts(v4 a,v4 b,v4&s,v4&e){s=a+b;v4 z=s-a;e=(a-(s-z))+(b-z);} static inline void qs(v4 a,v4 b,v4&s,v4&e){s=a+b;e=b-(s-a);}
static inline void addv(v4 ah,v4 al,v4 bh,v4 bl,v4&h,v4&l){v4 s,se,t,te,v,ve;ts(ah,bh,s,se);ts(al,bl,t,te);v4 c=se+t;qs(s,c,v,ve);v4 w=te+ve;qs(v,w,h,l);}
static inline void mulv(v4 ah,v4 al,v4 bh,v4 bl,v4&h,v4&l){v4 c=ah*bh,c1=vfms(ah,bh,c),t0=al*bl,t1=vfma(ah,bl,t0),c2=vfma(al,bh,t1);qs(c,c1+c2,h,l);}
static inline Dv operator+(Dv a,Dv b){Dv r;addv(a.h,a.l,b.h,b.l,r.h,r.l);r.e=upv(a.e+b.e+va(r.h)*v1_(4*(1+0x1p-50)*U2));return r;}
static inline Dv operator*(Dv a,Dv b){Dv r;mulv(a.h,a.l,b.h,b.l,r.h,r.l);v4 A=va(a.h)*v1_(1+0x1p-50),B_=va(b.h)*v1_(1+0x1p-50);r.e=upv(A*b.e+a.e*(B_+b.e)+va(r.h)*v1_(5*(1+0x1p-50)*U2));return r;}
static inline Dv ex2(v4 c,Dv a){return {c*a.h,c*a.l,va(c)*a.e};}   // c : puissances de deux au signe pres, produit exact
static inline Bv operator+(Bv a,Bv b){v4 m=a.m+b.m;return {m,upv(a.e+b.e+va(m)*v1_(U))};} static inline Bv operator*(Bv a,Bv b){v4 m=a.m*b.m;return {m,upv(va(a.m)*b.e+a.e*(va(b.m)+b.e)+va(m)*v1_(U))};} static inline Bv ex2(v4 c,Bv a){return {c*a.m,va(c)*a.e};}
static inline Dv dot(const Dv*a,const Dv*b,int n){v4 mh=v1_(0),ml=mh,e=mh,s=mh;const v4 f=v1_(1+0x1p-49);for(int i=0;i<=n;i++){const Dv&x=a[i],&y=b[n-i];v4 h,l;mulv(x.h,x.l,y.h,y.l,h,l);v4 X=va(x.h),Y=va(y.h);s+=X*Y;e+=X*y.e+x.e*(Y+y.e);addv(mh,ml,h,l,mh,ml);}return {mh,ml,upv((e*f+s*v1_((4*n+10)*U2))*v1_(1+(3*n+9)*U))};}
static inline Bv dot(const Bv*a,const Bv*b,int n){v4 m=v1_(0),e=m,s=m;for(int i=0;i<=n;i++){const Bv&x=a[i],&y=b[n-i];v4 X=va(x.m),Y=va(y.m);m+=x.m*y.m;s+=X*Y;e+=X*y.e+x.e*(Y+y.e);}return {m,upv((e+s*v1_((n+3)*U))*v1_(1+(3*n+9)*U))};}
// serie a quatre voies fois serie scalaire (y : milieu, |milieu|, rayon)
struct Sc{const double*m,*a,*e;}; static inline Bv dots(const Bv*a,Sc y,int n){v4 m=v1_(0),e=m,s=m;for(int i=0;i<=n;i++){const Bv&x=a[i];v4 X=va(x.m);int j=n-i;v4 ya=v1_(y.a[j]),ye=v1_(y.e[j]);m+=x.m*v1_(y.m[j]);s+=X*ya;e+=X*ye+x.e*(ya+ye);}return {m,upv((e+s*v1_((n+3)*U))*v1_(1+(3*n+9)*U))};}
template<class T,int N> struct JV{T X[N+1],Y[N+1],U_[N+1],V_[N+1],G[N+1],G2[N+1],C[N+1],P[N+1];};
static const v4 M0={-4,-4,-4,0},M1_={2,-2,-2,0},M2_={-2,2,-2,0};
static inline Dv rot1(Dv a){return {rot1(a.h),rot1(a.l),rot1(a.e)};} static inline Dv rot2(Dv a){return {rot2(a.h),rot2(a.l),rot2(a.e)};} static inline Bv rot1(Bv a){return {rot1(a.m),rot1(a.e)};} static inline Bv rot2(Bv a){return {rot2(a.m),rot2(a.e)};}
template<class T> static inline T acc(T A){return ex2(M0,A)+ex2(M1_,rot1(A))+ex2(M2_,rot2(A));}
static inline Dv lge(D x){return {v1_(x.m.h),v1_(x.m.l),v1_(x.e)};} static inline Bv lge(B x){return {v1_(x.m),v1_(x.e)};}
template<class T,int N> static void jetv(const T st[5],const T*hk,JV<T,N>&j){j.X[0]=st[0];j.Y[0]=st[1];j.U_[0]=st[2];j.V_[0]=st[3];j.G[0]=st[4];const v4 de=v1_(.5),mu=v1_(-1.);
  for(int n=0;n<=N;n++){j.G2[n]=dot(j.G,j.G,n);j.C[n]=dot(j.G2,j.G,n);j.P[n]=dot(j.U_,j.X,n)+dot(j.V_,j.Y,n);if(n==N)break;T a=acc(dot(j.C,j.X,n)),b=acc(dot(j.C,j.Y,n)),g=dot(j.C,j.P,n);const T&k=hk[n+1];
    j.X[n+1]=k*j.U_[n];j.Y[n+1]=k*j.V_[n];j.U_[n+1]=ex2(de,k*a);j.V_[n+1]=ex2(de,k*b);j.G[n+1]=ex2(mu,k*g);}}
// pentes : voies = quatre directions
template<int N> struct Fs{double m[3][8][N+1],a[3][8][N+1],e[3][8][N+1];Sc s(int p,int c)const{return {m[p][c],a[p][c],e[p][c]};}};
template<int N> static void etale(const JV<Bv,N>&j,Fs<N>&f){const Bv*t[8]={j.X,j.Y,j.U_,j.V_,j.G,j.G2,j.C,j.P};for(int c=0;c<8;c++)for(int n=0;n<=N;n++)for(int p=0;p<3;p++){f.m[p][c][n]=t[c][n].m[p];f.a[p][c][n]=std::fabs(t[c][n].m[p]);f.e[p][c][n]=t[c][n].e[p];}}
template<int N> static void djetv(const Fs<N>&F,const Bv d[3][5],const B*hk,JV<Bv,N>*K){for(int p=0;p<3;p++){K[p].X[0]=d[p][0];K[p].Y[0]=d[p][1];K[p].U_[0]=d[p][2];K[p].V_[0]=d[p][3];K[p].G[0]=d[p][4];}const v4 de=v1_(.5),mu=v1_(-1.),two=v1_(2.);
  for(int n=0;n<N;n++){Bv A[3][3];for(int p=0;p<3;p++){auto&k=K[p];auto f=[&](int c){return F.s(p,c);};k.G2[n]=ex2(two,dots(k.G,f(4),n));k.C[n]=dots(k.G2,f(4),n)+dots(k.G,f(5),n);k.P[n]=(dots(k.U_,f(0),n)+dots(k.X,f(2),n))+(dots(k.V_,f(1),n)+dots(k.Y,f(3),n));A[p][0]=dots(k.C,f(0),n)+dots(k.X,f(6),n);A[p][1]=dots(k.C,f(1),n)+dots(k.Y,f(6),n);A[p][2]=dots(k.C,f(7),n)+dots(k.P,f(6),n);}
    Bv k=lge(hk[n+1]);for(int p=0;p<3;p++){auto&q=K[p];q.X[n+1]=k*q.U_[n];q.Y[n+1]=k*q.V_[n];Bv a=ex2(v1_(M2[p][0]),A[0][0])+ex2(v1_(M2[p][1]),A[1][0])+ex2(v1_(M2[p][2]),A[2][0]),b=ex2(v1_(M2[p][0]),A[0][1])+ex2(v1_(M2[p][1]),A[1][1])+ex2(v1_(M2[p][2]),A[2][1]);q.U_[n+1]=ex2(de,k*a);q.V_[n+1]=ex2(de,k*b);q.G[n+1]=ex2(mu,k*A[p][2]);}}}
template<class T> static inline T hor(const T*c,int N,T x){T r=c[N];for(int n=N-1;n>=0;n--)r=r*x+c[n];return r;} template<class T> static inline T som(const T*c,int N){T r=c[N];for(int n=N-1;n>=0;n--)r=r+c[n];return r;}
// majorante des pentes, quatre directions a la fois
static bool majorDv(const Bv d[3][5],const double Z[3][5],double h,v4 W[3][5]){v4 B0[3][5],Bg[3][5],R[3][5],t=v1_(0);for(int p=0;p<3;p++)for(int c=0;c<5;c++)t=(v4)_mm256_max_pd((__m256d)t,(__m256d)upv(va(d[p][c].m)+d[p][c].e));for(int p=0;p<3;p++)for(int c=0;c<5;c++){B0[p][c]=upv(va(d[p][c].m)+d[p][c].e)+t*v1_(1e-9);Bg[p][c]=B0[p][c]*v1_(1+1/64.);W[p][c]=Bg[p][c];}
  double g2[3],c[3],q[3];for(int p=0;p<3;p++){g2[p]=Z[p][4]*Z[p][4];c[p]=g2[p]*Z[p][4];q[p]=Z[p][0]*Z[p][2]+Z[p][1]*Z[p][3];}
  auto rh=[&](const v4 (*B_)[5],double h8,v4 (*R)[5]){v4 e[3],f[3],xc[3],yc[3];for(int p=0;p<3;p++){e[p]=v1_(3*g2[p])*W[p][4];f[p]=v1_(Z[p][0])*W[p][2]+v1_(Z[p][2])*W[p][0]+v1_(Z[p][1])*W[p][3]+v1_(Z[p][3])*W[p][1];xc[p]=v1_(Z[p][0])*e[p]+v1_(c[p])*W[p][0];yc[p]=v1_(Z[p][1])*e[p]+v1_(c[p])*W[p][1];}v4 H=v1_(h8),H2=v1_(h8/2),r=v1_(R1);
    for(int p=0;p<3;p++){v4 a=v1_(0),b=a;for(int s=0;s<3;s++){v4 m=v1_(std::fabs(M2[p][s]));a+=m*xc[s];b+=m*yc[s];}R[p][0]=(B_[p][0]+H*W[p][2])*r;R[p][1]=(B_[p][1]+H*W[p][3])*r;R[p][2]=(B_[p][2]+H2*a)*r;R[p][3]=(B_[p][3]+H2*b)*r;R[p][4]=(B_[p][4]+H*(v1_(q[p])*e[p]+v1_(c[p])*f[p]))*r;}};
  for(int i=0;i<100;i++){rh(Bg,8*h*65/64,R);std::memcpy(W,R,sizeof R);if(i>=16&&i%6==4){rh(B0,8*h,R);bool ok=true;for(int p=0;p<3&&ok;p++)for(int c=0;c<5;c++)if(_mm256_movemask_pd(_mm256_cmp_pd((__m256d)(R[p][c]*v1_(R1)),(__m256d)W[p][c],_CMP_LE_OQ))!=15){ok=false;break;}if(ok)return true;}}return false;}
