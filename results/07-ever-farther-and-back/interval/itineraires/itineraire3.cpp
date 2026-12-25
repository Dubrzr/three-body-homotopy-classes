// Cherche une orbite periodique (a rotation et renumerotation pres) d'itineraire donne : m_k impair = meme partenaire, m_k pair = l'autre. NON RIGOUREUX.
// ./itineraire centres.txt m1 ... mK   (centres : To Ti u0..u3 ..., une ligne par passage)
#define SANSMAIN
#include "itin.cpp"
static bool eqh(const V4&u,R ho,R hi,R To,R Ti,R*f,D4&o,D4&i){if(!eqs(u,To,Ti,f,o,i))return false;f[0]-=ho;f[1]-=hi;return true;}
static bool viseh(V4&u,R ho,R hi,R To,R Ti){D4 o,i;R f[4];for(int it=0;it<40;it++){if(!eqh(u,ho,hi,To,Ti,f,o,i))return false;R n=0;for(R x:f)n=std::max(n,std::fabs(x));if(n<1e-9)return true;R A[4][5];for(int j=0;j<4;j++){V4 a=u,b=u;R e=1e-6;a[j]+=e;b[j]-=e;R fa[4],fb[4];D4 p,q;if(!eqh(a,ho,hi,To,Ti,fa,p,q)||!eqh(b,ho,hi,To,Ti,fb,p,q))return false;for(int r=0;r<4;r++)A[r][j]=(fa[r]-fb[r])/(2*e);}for(int r=0;r<4;r++)A[r][4]=-f[r];if(!resout4(A))return false;R s=1,m=0;for(int j=0;j<4;j++)m=std::max(m,std::fabs(A[j][4]));if(m>.03)s=.03/m;for(int j=0;j<4;j++)u[j]+=s*A[j][4];}return false;}
// ./itineraire3 centres.txt m1..mK / n1..nK : resout pour m, puis va vers n en changeant les nombres peu a peu
static std::vector<R> To,Ti,h;static int K;
static bool etats(std::vector<V4>&x){for(int k=0;k<K;k++){V4 y=x[k];R ho=h[k],hi=h[(k+K-1)%K];bool b=viseh(y,ho,hi,To[k],Ti[k]);if(!b){y=x[k];b=true;for(int s=1;s<=6&&b;s++)b=viseh(y,ho*s/6,hi*s/6,To[k],Ti[k]);}if(!b)return false;x[k]=y;}return true;}
static bool essai(const std::vector<int>&m,std::vector<V4>&x){ // h ajustes, puis Newton
  for(int k=0;k<K;k++)for(int it=0;it<8;it++){Tir o;cible=m[k]+600;V4 y=x[k];R hi=h[(k+K-1)%K];if(!viseh(y,h[k],hi,To[k],Ti[k])||!tir(y,o))break;x[k]=y;if(std::abs(o.m-m[k])<=1)break;h[k]*=std::pow(R(o.m)/m[k],2./3);}
  if(!etats(x))return false;
  for(int tour=0;tour<3;tour++){for(int k=0;k<K;k++){R best=1e9,hb=h[k],h0=h[k];int n0=0;V4 yb=x[k];for(int s=-24;s<=24;s++){R hh=h0*(1+(tour?.025:.09)*s*(2./3)/m[k]);V4 y=x[k];if(!viseh(y,hh,h[(k+K-1)%K],To[k],Ti[k]))continue;Tir o;cible=m[k]+50;if(!tir(y,o))continue;if(o.m!=m[k])continue;n0++;R d=0;for(int i=0;i<4;i++)d=std::max(d,std::fabs(o.u[i]-x[(k+1)%K][i]));if(d<best){best=d;hb=hh;yb=y;}}if(!n0)return false;h[k]=hb;x[k]=yb;}
    if(!etats(x))return false;std::vector<V4> y=x;if(newton(m,y,false)){x=y;for(int k=0;k<K;k++){D4 o,i;if(!sortie(x[k],o)||!sortie(Rv(x[k]),i))return false;To[k]=std::atan2(o.w,o.g);Ti[k]=std::atan2(i.w,i.g);if(To[k]<0)To[k]+=2*M_PI;if(Ti[k]<0)Ti[k]+=2*M_PI;h[k]=o.h;}return true;}}return false;}
int main(int nc,char**a){RM=atof(getenv("RM"));K=(nc-3)/2;std::vector<int> m(K),n(K);for(int k=0;k<K;k++){m[k]=atoi(a[2+k]);n[k]=atoi(a[3+K+k]);}std::vector<V4> x(K);To.resize(K);Ti.resize(K);h.resize(K);FILE*f=fopen(a[1],"r");char L[1000];for(int k=0;k<K;k++){if(!fgets(L,1000,f))return 1;sscanf(L,"%lf %lf %lf %lf %lf %lf",&To[k],&Ti[k],&x[k][0],&x[k][1],&x[k][2],&x[k][3]);h[k]=-.5*std::pow(6*M_PI/(M_PI/4*(m[k]-2)),2./3);}
  if(!essai(m,x)){puts("depart refuse");return 1;}printf("depart resolu\n");fflush(stdout);int pas=8;
  while(m!=n){std::vector<int> p=m;for(int k=0;k<K;k++){int d=n[k]-m[k];p[k]+=std::max(-pas,std::min(pas,d));}std::vector<V4> y=x;auto T0=To,T1=Ti,H=h;for(int k=0;k<K;k++)h[k]*=std::pow(R(m[k])/p[k],2./3);if(essai(p,y)){x=y;m=p;for(int v:m)printf("%d ",v);puts("resolu");fflush(stdout);if(pas<16)pas*=2;}else{To=T0;Ti=T1;h=H;if(pas==2){puts("bloque");break;}pas/=2;}}
  puts("ETATS");for(int k=0;k<K;k++)printf("%d %.17g %.17g %.17g %.17g\n",m[k],x[k][0],x[k][1],x[k][2],x[k][3]);}
