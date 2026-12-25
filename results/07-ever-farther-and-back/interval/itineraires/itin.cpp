// Passages paraboliques non symetriques entre les deux types de noeuds. NON RIGOUREUX. etat=(al,ga,si,ze) sur la section isocele (message_lib)
#include "message_lib.h"
struct D4{R h,c,g,w,dmin;int k;std::string m;};
static R RM=30;static bool sortie(const V4&u,D4&o){E6 z;Elt e;if(!etat(u,z)||!fuite(z,RM,40000,e,.004))return false;o={e.ho,e.c,e.e*std::cos(e.th),e.e*std::sin(e.th),e.dmin,e.k+1,e.mot.substr(0,12)};return true;}
static V4 Rv(const V4&u){return {u[0],u[1],-u[2],-u[3]};}
// equations : h_out=0, h_in=0, angle_out = To, angle_in = Ti (angles de (g,w), l'entree etant lue sur R z)
static bool eqs(const V4&u,R To,R Ti,R*f,D4&o,D4&i){if(!sortie(u,o)||!sortie(Rv(u),i))return false;f[0]=o.h;f[1]=i.h;f[2]=o.w*std::cos(To)-o.g*std::sin(To);f[3]=i.w*std::cos(Ti)-i.g*std::sin(Ti);return true;}
static bool trouve(V4&u,R To,R Ti,D4&o,D4&i){R f[4];for(int it=0;it<40;it++){if(!eqs(u,To,Ti,f,o,i))return false;R n=0;for(R x:f)n=std::max(n,std::fabs(x));if(n<1e-11)return true;R A[4][5];for(int j=0;j<4;j++){V4 a=u,b=u;R e=1e-6;a[j]+=e;b[j]-=e;R fa[4],fb[4];D4 p,q;if(!eqs(a,To,Ti,fa,p,q)||!eqs(b,To,Ti,fb,p,q))return false;for(int r=0;r<4;r++)A[r][j]=(fa[r]-fb[r])/(2*e);}for(int r=0;r<4;r++)A[r][4]=-f[r];if(!resout4(A))return false;R s=1,m=0;for(int j=0;j<4;j++)m=std::max(m,std::fabs(A[j][4]));if(m>.05)s=.05/m;for(int j=0;j<4;j++)u[j]+=s*A[j][4];}return false;}
#ifndef SANSMAIN
int main(int nc,char**a){V4 u={std::sqrt(.2231162670372),.6484138614676,0,0};D4 o,i;const R P=M_PI;
  auto montre=[&](const char*n){printf("%s u=(%.15f,%.15f,%.15f,%.15f) out c=%.5f g=%.5f w=%.5f k=%d %s | in c=%.5f g=%.5f w=%.5f %s | dmin %.4f %.4f\n",n,u[0],u[1],u[2],u[3],o.c,o.g,o.w,o.k,o.m.c_str(),i.c,i.g,i.w,i.m.c_str(),o.dmin,i.dmin);fflush(stdout);};
  if(!trouve(u,P,P,o,i)){puts("depart refuse");return 1;}montre("ss");V4 us=u;
  for(int k=1;k<=16;k++){R T=P-P/2*k/16;if(!trouve(u,P,T,o,i)){printf("perdu a %d\n",k);break;}if(k%4==0)montre("  entree tournee");}V4 usd=u;
  // de la, on tourne aussi la sortie
  for(int k=1;k<=16;k++){R T=P-P/2*k/16;if(!trouve(u,T,P/2,o,i)){printf("perdu a %d\n",k);break;}if(k%4==0)montre("  les deux");}
}
#endif
