// Simulation directe du ballet n = 0 en quadruple precision (33 chiffres), sans aucune boite et sans rien certifier : controle du theoreme A.
// g++ -std=gnu++17 -O3 -march=native -o simulation simulation.cpp -lquadmath
// ./simulation 0.617817778573466091154118395048438 0.331482256129202932085363532623313 61
// Depart : corps 1 en -1, corps 2 en +1, corps 3 au centre, vitesses (p,q), (p,q), (-2p,-2q), puis mise a l'echelle pour que l'energie vaille -1.
// Les deux nombres ont ete trouves pour que le 61e alignement soit de nouveau symetrique. Le programme suit le mouvement pendant un tiers de periode,
// verifie que les trois corps ont echange leurs places en cercle, et ecrit la suite des alignements.
#include <quadmath.h>
#include <algorithm>
#include <cstdio>
#include <string>
#include <vector>
typedef __float128 Q;
static inline Q fabs(Q x){return fabsq(x);} static inline Q sqrt(Q x){return sqrtq(x);} static inline Q exp(Q x){return expq(x);} static inline Q log(Q x){return logq(x);}
// ---- integrateur de Taylor
// integrateur de Taylor, trois masses egales a 1, G=1, coordonnees relatives (chaine o0->o1->o2)
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <algorithm>
#include <vector>
#include <cstdint>
using namespace std;
template<class R,int OR> struct Tay{
 R CU[4][OR+1],CV[4][OR+1],Z[2][OR+1],CS[3][OR+1],CF[3][OR+1]; R X[4],W[4];int o[3];R t; R tol;
 inline void serie(){for(int n=0;n<OR;n++){R G[3][2];Z[0][n]=CU[0][n]+CU[2][n];Z[1][n]=CU[1][n]+CU[3][n];
  for(int p=0;p<3;p++){R*dx=p==0?CU[0]:p==1?CU[2]:Z[0],*dy=p==0?CU[1]:p==1?CU[3]:Z[1],*s=CS[p],*f=CF[p];R a=0;for(int i=0;i<=n;i++)a+=dx[i]*dx[n-i]+dy[i]*dy[n-i];s[n]=a;
   if(!n)f[0]=1/(a*sqrt(a));else{R q=0;for(int k=1;k<=n;k++)q+=(n+(R).5*k)*s[k]*f[n-k];f[n]=-q/(n*s[0]);}
   R gx=0,gy=0;for(int i=0;i<=n;i++){gx+=dx[i]*f[n-i];gy+=dy[i]*f[n-i];}G[p][0]=gx;G[p][1]=gy;}
  R c=(R)1/(n+1);for(int j=0;j<2;j++){CV[j][n+1]=(G[1][j]-2*G[0][j]-G[2][j])*c;CV[2+j][n+1]=(G[0][j]-2*G[1][j]-G[2][j])*c;}
  for(int j=0;j<4;j++)CU[j][n+1]=CV[j][n]*c;}}
 static inline R hor(const R*c,R h){R r=c[OR];for(int n=OR-1;n>=0;n--)r=r*h+c[n];return r;}
 R pas(){R zx=X[0]+X[2],zy=X[1]+X[3],z=zx*zx+zy*zy;if(z<X[0]*X[0]+X[1]*X[1]&&z<X[2]*X[2]+X[3]*X[3]){R x[4]={-zx,-zy,X[0],X[1]},w[4]={-W[0]-W[2],-W[1]-W[3],W[0],W[1]};int q[3]={o[2],o[0],o[1]};copy(x,x+4,X);copy(w,w+4,W);copy(q,q+3,o);}
  for(int j=0;j<4;j++){CU[j][0]=X[j];CV[j][0]=W[j];}serie();R a=1e-300,b=1e-300;for(int j=0;j<4;j++){a=max(a,max(fabs(CV[j][OR]),fabs(CU[j][OR])));b=max(b,max(fabs(CV[j][OR-1]),fabs(CU[j][OR-1])));}
  return min(exp(log(tol/a)/OR),exp(log(tol/b)/(OR-1)));}
 inline void etat(R h,R*x,R*w)const{for(int j=0;j<4;j++){x[j]=hor(CU[j],h);w[j]=hor(CV[j],h);}}
 void va(R h){R x[4],w[4];etat(h,x,w);copy(x,x+4,X);copy(w,w+4,W);t+=h;}
 // positions et vitesses des trois corps dans le repere du centre de masse, a l'instant h du pas courant
 void corps(R h,R q[3][2],R v[3][2])const{R x[4],w[4];etat(h,x,w);for(int i=0;i<2;i++){R a=x[i],b=x[2+i];q[o[0]][i]=-(2*a+b)/3;q[o[1]][i]=(a-b)/3;q[o[2]][i]=(a+2*b)/3;a=w[i];b=w[2+i];v[o[0]][i]=-(2*a+b)/3;v[o[1]][i]=(a-b)/3;v[o[2]][i]=(a+2*b)/3;}}
 inline R aire(R h)const{return hor(CU[0],h)*hor(CU[3],h)-hor(CU[1],h)*hor(CU[2],h);}
 void pose(R q[3][2],R v[3][2]){o[0]=0;o[1]=1;o[2]=2;for(int i=0;i<2;i++){X[i]=q[1][i]-q[0][i];X[2+i]=q[2][i]-q[1][i];W[i]=v[1][i]-v[0][i];W[2+i]=v[2][i]-v[1][i];}t=0;}
};
// evenements : type 1,2,3 = alignement (le corps k au milieu) ; type 4 = isocele de sommet le corps 3
template<class R> struct Ev{int type;bool bon;uint64_t h;R f1,f2,t;int n;unsigned __int128 w;};
// depart E : ligne, corps 3 en -1, corps 1 en x, corps 2 en +1, vitesses perpendiculaires ; depart M : isocele de sommet 3
template<class R> void depart(int sorte,R a,R k,R q[3][2],R v[3][2]){R U;
 if(sorte==0){R x=a;q[2][0]=-1;q[0][0]=x;q[1][0]=1;q[0][1]=q[1][1]=q[2][1]=0;U=1/(1+x)+1/(1-x)+(R).5;R c=((x-1)*(x-1)+(x+1)*(x+1))/4+1,w=sqrt(2*k*U/c);v[0][0]=v[1][0]=v[2][0]=0;v[0][1]=w;v[2][1]=(x-1)/2*w;v[1][1]=-(x+1)/2*w;}
 else{R h=a;q[0][0]=-1;q[1][0]=1;q[2][0]=0;q[0][1]=q[1][1]=0;q[2][1]=h;U=(R).5+2/sqrt(1+h*h);R w=sqrt(k*U/(3+h*h));v[0][0]=w;v[0][1]=w*h;v[1][0]=w;v[1][1]=-w*h;v[2][0]=-2*w;v[2][1]=0;}
 // energie ramenee a -1 : longueurs * |E|, vitesses / racine(|E|)
 R e=(1-k)*U,r=sqrt(e);for(int i=0;i<3;i++)for(int j=0;j<2;j++){q[i][j]*=e;v[i][j]/=r;}}

typedef Tay<Q,36> T;
static void depR(Q p,Q q,Q*x){Q E=3*(p*p+q*q)-2.5Q,e=-E,r=sqrtq(e);Q y[8]={2*e,0,-1*e,0,0,0,-3*p/r,-3*q/r};copy(y,y+8,x);}
struct Al{Q t;int c;Q f1,f2;};
static bool suis(T&s,const Q*x0,int n,vector<Al>&A,Q&dm){Q q[3][2],v[3][2];for(int i=0;i<2;i++){Q a=x0[i],b=x0[2+i];q[0][i]=-(2*a+b)/3;q[1][i]=(a-b)/3;q[2][i]=(a+2*b)/3;a=x0[4+i];b=x0[6+i];v[0][i]=-(2*a+b)/3;v[1][i]=(a-b)/3;v[2][i]=(a+2*b)/3;}s.pose(q,v);A.clear();dm=9;bool prem=true;int np=0;
 while((int)A.size()<n){if(++np>20000)return false;Q h=s.pas();const int M=5;Q x0=prem?h/M/64:0,a0=s.aire(x0);prem=false;
  for(int m=1;m<=M;m++){Q x=h*m/M,a1=s.aire(x);if((a0<0)!=(a1<0)){Q lo=x0,hi=x,fl=a0,fh=a1;/* Illinois */int cote=0;for(int i=0;i<200;i++){Q c=(lo*fh-hi*fl)/(fh-fl);Q f=s.aire(c);if(f==0){lo=hi=c;break;}if((f<0)==(fl<0)){lo=c;fl=f;if(cote==1)fh/=2;cote=1;}else{hi=c;fh=f;if(cote==2)fl/=2;cote=2;}if(fabsq(hi-lo)<1e-33Q)break;}Q z=(lo+hi)/2;s.corps(z,q,v);Q d[3];for(int c=0;c<3;c++){int i=(c+1)%3,j=(c+2)%3;d[c]=hypotq(q[i][0]-q[j][0],q[i][1]-q[j][1]);if(d[c]<dm)dm=d[c];}
     int c=d[0]>=d[1]&&d[0]>=d[2]?0:d[1]>=d[2]?1:2,i=(c+1)%3,j=(c+2)%3;Q ex=(q[j][0]-q[i][0])/d[c],ey=(q[j][1]-q[i][1])/d[c];Al a;a.t=s.t+z;a.c=c+1;a.f1=(d[j]-d[i])/d[c];a.f2=((v[j][0]-v[i][0])*ex+(v[j][1]-v[i][1])*ey)*sqrtq(d[c]);A.push_back(a);if((int)A.size()==n)return true;}
   a0=a1;x0=x;s.corps(x,q,v);for(int c=0;c<3;c++){int i=(c+1)%3,j=(c+2)%3;Q d=hypotq(q[i][0]-q[j][0],q[i][1]-q[j][1]);if(d<dm)dm=d;}}
  s.va(h);}
 return true;}
static T s;
static Q lit(const char*a){return strtoflt128(a,0);} static string ecr(Q x){char b[64];quadmath_snprintf(b,64,"%.33Qg",x);return b;}

// bloc complet : depart symetrique (p,q), demi-mot de m lettres. Verifie q1(t+tau)=q3(t), q3(t+tau)=q2(t), q2(t+tau)=q1(t), tau = deux demi-blocs ; ecrit les positions
int main(int c,char**a){ s.tol=1e-33Q; Q p=lit(a[1]),q=lit(a[2]); int m=atoi(a[3]); double pasech=c>4?atof(a[4]):0; vector<Al> A; Q dm,x[8]; depR(p,q,x); if(!suis(s,x,2*m,A,dm)){puts("non");return 1;} string w; for(auto&z:A)w+=char('0'+z.c); Q tau=2*A[m-1].t;
  Q q3[3][2],v3[3][2],q0[3][2],v0[3][2]; for(int i=0;i<2;i++){Q u=x[i],b=x[2+i];q0[0][i]=-(2*u+b)/3;q0[1][i]=(u-b)/3;q0[2][i]=(u+2*b)/3;u=x[4+i];b=x[6+i];v0[0][i]=-(2*u+b)/3;v0[1][i]=(u-b)/3;v0[2][i]=(u+2*b)/3;} s.pose(q0,v0);
  FILE*f=pasech>0?fopen(a[5],"w"):0; Q prochain=0; for(;;){ Q h=s.pas(); while(f&&prochain<=s.t+h&&prochain<tau){ s.corps(prochain-s.t,q3,v3); fprintf(f,"%.9f",(double)prochain); for(int b=0;b<3;b++)fprintf(f," %.9f %.9f",(double)q3[b][0],(double)q3[b][1]); fprintf(f,"\n"); prochain+=pasech; } if(s.t+h>=tau){s.corps(tau-s.t,q3,v3);break;} s.va(h); } if(f)fclose(f);
  int de[3]={2,0,1}; double e=0; for(int b=0;b<3;b++)for(int i=0;i<2;i++){e=max(e,(double)fabsq(q3[b][i]-q0[de[b]][i]));e=max(e,(double)fabsq(v3[b][i]-v0[de[b]][i]));}
  printf("tau=%.10f  3 tau=%.10f  dernier alignement=%.10f  ecart apres tau (corps permutes en cercle) = %.2e  dmin=%.4f  mot %s\n",(double)tau,(double)(3*tau),(double)A[2*m-1].t,e,(double)dm,w.c_str()); }
