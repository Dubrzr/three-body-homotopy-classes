// Cherche une orbite periodique (a rotation et renumerotation pres) d'itineraire donne : m_k impair = meme partenaire, m_k pair = l'autre. NON RIGOUREUX.
// ./itineraire centres.txt m1 ... mK   (centres : To Ti u0..u3 ..., une ligne par passage)
#define SANSMAIN
#include "itin.cpp"
static bool eqh(const V4&u,R ho,R hi,R To,R Ti,R*f,D4&o,D4&i){if(!eqs(u,To,Ti,f,o,i))return false;f[0]-=ho;f[1]-=hi;return true;}
static bool viseh(V4&u,R ho,R hi,R To,R Ti){D4 o,i;R f[4];for(int it=0;it<40;it++){if(!eqh(u,ho,hi,To,Ti,f,o,i))return false;R n=0;for(R x:f)n=std::max(n,std::fabs(x));if(n<1e-9)return true;R A[4][5];for(int j=0;j<4;j++){V4 a=u,b=u;R e=1e-6;a[j]+=e;b[j]-=e;R fa[4],fb[4];D4 p,q;if(!eqh(a,ho,hi,To,Ti,fa,p,q)||!eqh(b,ho,hi,To,Ti,fb,p,q))return false;for(int r=0;r<4;r++)A[r][j]=(fa[r]-fb[r])/(2*e);}for(int r=0;r<4;r++)A[r][4]=-f[r];if(!resout4(A))return false;R s=1,m=0;for(int j=0;j<4;j++)m=std::max(m,std::fabs(A[j][4]));if(m>.03)s=.03/m;for(int j=0;j<4;j++)u[j]+=s*A[j][4];}return false;}
int main(int nc,char**a){RM=12;int K=nc-2;std::vector<int> m(K);for(int k=0;k<K;k++)m[k]=atoi(a[2+k]);std::vector<V4> x(K);std::vector<R> To(K),Ti(K),h(K);FILE*f=fopen(a[1],"r");char L[1000];for(int k=0;k<K;k++){if(!fgets(L,1000,f))return 1;sscanf(L,"%lf %lf %lf %lf %lf %lf",&To[k],&Ti[k],&x[k][0],&x[k][1],&x[k][2],&x[k][3]);}
  for(int k=0;k<K;k++)h[k]=-.5*std::pow(6*M_PI/(M_PI/4*(m[k]-2)),2./3);
  auto etats=[&](){for(int k=0;k<K;k++){V4 y=x[k];R ho=h[k],hi=h[(k+K-1)%K];bool b=false;if(viseh(y,ho,hi,To[k],Ti[k]))b=true;else{y=x[k];b=true;for(int s=1;s<=6&&b;s++)b=viseh(y,ho*s/6,hi*s/6,To[k],Ti[k]);}if(!b){printf("passage %d refuse (h %.4f %.4f)\n",k,ho,hi);return false;}x[k]=y;}return true;};
  if(!etats())return 1;
  // h donnant a peu pres le bon nombre d'alignements
  for(int k=0;k<K;k++)for(int it=0;it<6;it++){Tir o;cible=m[k]+600;V4 y=x[k];R hi=h[(k+K-1)%K];if(!viseh(y,h[k],hi,To[k],Ti[k])||!tir(y,o))break;x[k]=y;if(std::abs(o.m-m[k])<=1)break;h[k]*=std::pow(R(o.m)/m[k],2./3);}
  if(!etats())return 1;
  for(int tour=0;tour<4;tour++){for(int k=0;k<K;k++){
      R best=1e9,hb=h[k],h0=h[k];int n0=0;V4 yb=x[k];for(int s=-30;s<=30;s++){R hh=h0*(1+(tour?.02:.08)*s*(2./3)/m[k]);V4 y=x[k];if(!viseh(y,hh,h[(k+K-1)%K],To[k],Ti[k]))continue;Tir o;cible=m[k]+50;if(!tir(y,o))continue;if(o.m!=m[k])continue;n0++;R d=0;for(int i=0;i<4;i++)d=std::max(d,std::fabs(o.u[i]-x[(k+1)%K][i]));if(d<best){best=d;hb=hh;yb=y;}}
      if(!n0){printf("tour %d, k=%d : aucun h ne donne m=%d ;",tour,k,m[k]);Tir o;cible=m[k]+50;if(tir(x[k],o))printf("   m obtenu %d\n",o.m);return 1;}h[k]=hb;x[k]=yb;printf("tour %d k=%d m=%d h=%.6f ecart %.3f (%d essais)\n",tour,k,m[k],hb,best,n0);fflush(stdout);}
    if(!etats())return 1;std::vector<V4> y=x;if(newton(m,y,true)){puts("CONVERGE");for(auto&u:y)printf("%.17g %.17g %.17g %.17g\n",u[0],u[1],u[2],u[3]);return 0;}puts("newton echoue");}
}
