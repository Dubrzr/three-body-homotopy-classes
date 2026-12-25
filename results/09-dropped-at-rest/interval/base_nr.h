// Orbites paraboliques symetriques (masses 1,1,1 ; L=0 ; E=-1) et application de diffusion a l'infini. NON RIGOUREUX (exploration).
// ./homoc type[M|E|e] p0 p1 np q0 q1 nq Rmax tmax [seuil dmin]
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <array>
#include <vector>
#include <string>
#include <algorithm>
#include <cstring>
typedef double R;static const int P=22;typedef std::array<R,6> E6;
static inline R dtt(const R*x,const R*y,int n){R s=0;for(int i=0;i<=n;i++)s+=x[i]*y[n-i];return s;}
struct Se{R a[3][P+1],b[3][P+1];};
static void tay(const E6&z,Se&S){R A[3][P+1],s[P+1],r[3][P+1],m[3][P+1],Q[3][P+1],c[3][P+1],rs[3][P+1],Dd[3][P+1];for(int p=0;p<3;p++){S.a[p][0]=z[p];S.b[p][0]=z[3+p];}
  for(int n=0;n<P;n++){for(int p=0;p<3;p++){A[p][n]=dtt(S.a[p],S.a[p],n);Q[p][n]=dtt(S.b[p],S.b[p],n);}s[n]=A[0][n]+A[1][n]+A[2][n];for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;r[p][n]=A[i][n]+A[l][n];m[p][n]=dtt(S.a[l],S.b[i],n)-dtt(S.a[i],S.b[l],n);}R d[3],St=0;for(int p=0;p<3;p++){c[p][n]=.25*dtt(r[p],m[p],n);rs[p][n]=dtt(r[p],s,n);St+=dtt(r[p],Q[p],n);}St*=.125;
    for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;d[p]=.125*(dtt(m[p],m[p],n)+dtt(s,Q[p],n))-(r[i][n]+r[l][n])+dtt(r[i],r[l],n);}for(int p=0;p<3;p++)Dd[p][n]=d[(p+1)%3]+d[(p+2)%3]+St;R h=1./(n+1);for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;S.a[p][n+1]=h*(dtt(S.a[i],c[l],n)-dtt(S.a[l],c[i],n)+.25*dtt(rs[p],S.b[p],n));S.b[p][n+1]=-h*(2*dtt(S.a[p],Dd[p],n)+dtt(S.b[l],c[i],n)-dtt(S.b[i],c[l],n));}}}
static inline R ho(const R*c,R x){R r=c[P];for(int n=P-1;n>=0;n--)r=r*x+c[n];return r;}
static R Kf(const E6&z){const R*a=&z[0],*b=&z[3];R A[3],r[3],s=0,k=0;for(int p=0;p<3;p++){A[p]=a[p]*a[p];s+=A[p];}for(int p=0;p<3;p++)r[p]=s-A[p];for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;R m=a[l]*b[i]-a[i]*b[l];k+=r[p]*(m*m+s*b[p]*b[p])/8;}return k-(r[0]*r[1]+r[1]*r[2]+r[2]*r[0])+r[0]*r[1]*r[2];}
// ramene sur K=0 en dilatant b
static bool niveau(E6&z){E6 w=z;for(int i=3;i<6;i++)w[i]=0;R V=Kf(w),T=Kf(z)-V;if(!(T>0)||!(V<0))return false;R l=std::sqrt(-V/T);for(int i=3;i<6;i++)z[i]*=l;return true;}
struct Elt{int k;R hi,c,e,ho,co,eo,th,t,dmin,R_;int n;std::string mot;E6 z;};
static void elements(const E6&z,int k,Elt&o){Se S;tay(z,S);R A[3],r[3],s=0;for(int p=0;p<3;p++){A[p]=z[p]*z[p];s+=A[p];}for(int p=0;p<3;p++)r[p]=s-A[p];R J=r[0]*r[1]*r[2],rd[3],Ad[3];for(int p=0;p<3;p++)Ad[p]=2*z[p]*S.a[p][1]/J;for(int p=0;p<3;p++)rd[p]=Ad[(p+1)%3]+Ad[(p+2)%3];int i=(k+1)%3,j=(k+2)%3;
  R rx=r[k],X2=rx*rx,R2=(r[i]*r[i]+r[j]*r[j])/2-X2/4,Q=std::sqrt(R2),xe=(r[j]*r[j]-r[i]*r[i])/2,ar=std::sqrt(s)*z[0]*z[1]*z[2],xc=2*ar;R dX2=2*rx*rd[k],dR2=r[i]*rd[i]+r[j]*rd[j]-dX2/4,dxe=r[j]*rd[j]-r[i]*rd[i];R sd=Ad[0]+Ad[1]+Ad[2];R ard=ar*sd/(2*s)+std::sqrt(s)*(S.a[0][1]*z[1]*z[2]+z[0]*S.a[1][1]*z[2]+z[0]*z[1]*S.a[2][1])/J,dxc=2*ard;
  R psd=(xe*dxc-xc*dxe)/(xe*xe+xc*xc);R c=-psd/(1/X2+.75/R2),co=-.75*c;R Rd=dR2/(2*Q);R vx=rd[k],vy=c/rx;R ex=vy*c/2-1,ey=-vx*c/2;o.hi=(vx*vx+vy*vy)/2-2/rx;o.c=c;o.e=std::hypot(ex,ey);R nx=xe/rx/Q,ny=xc/rx/Q;R U=Rd*nx-co/Q*ny,W=Rd*ny+co/Q*nx;R fx=W*co/3-nx,fy=-U*co/3-ny;o.ho=(U*U+W*W)/2-3/Q;o.co=co;o.eo=std::hypot(fx,fy);o.th=std::atan2(ex*fy-ey*fx,ex*fx+ey*fy);o.k=k;o.R_=Q;o.z=z;}
static bool fuite(const E6&z0,R Rm,int pmax,Elt&o,R lim=1e-3){E6 z=z0;Se S;o.t=0;o.dmin=1e9;o.mot="";o.n=0;for(int np=0;np<pmax;np++){tay(z,S);R mx=0;for(int p=0;p<3;p++)mx=std::max(mx,std::max(std::fabs(S.a[p][P]),std::fabs(S.b[p][P])));R h=std::pow(1e-17/(mx+1e-300),1./P);E6 y;for(int p=0;p<3;p++){y[p]=ho(S.a[p],h);y[3+p]=ho(S.b[p],h);}
    for(int p=0;p<3;p++)if((y[p]>0)!=(z[p]>0)&&z[p]!=0)o.mot+=char('1'+p);
    R A[3],s=0;for(int p=0;p<3;p++){A[p]=y[p]*y[p];s+=A[p];}for(int p=0;p<3;p++)o.dmin=std::min(o.dmin,s-A[p]);if(o.dmin<lim)return false;
    z=y;o.n=np;for(int k=0;k<3;k++)if(s-A[(k+1)%3]>Rm&&s-A[(k+2)%3]>Rm){elements(z,k,o);if(!(o.ho>-1))return false;return true;}}return false;}
static bool depart(char ty,R p,R q,E6&z){if(ty=='M'){R A=p,G=q*q,s=2*A+G,r=A+G,k=A*A+.25*r*(G+s),w=(r*r+4*A*r-2*A*r*r)/k;if(!(p>0)||!(w>0))return false;R b=std::sqrt(w),a=std::sqrt(p);z={a,a,q,b,-b,0};return true;}
  if(ty=='E'){z={p,q,0,0,0,1};return p!=0&&q!=0&&niveau(z);}   // aligne, vitesses perpendiculaires
  if(ty=='e'){ // aligne, corps 3 au milieu exact : a1=a2=p, b1=-b2=q
    z={p,p,0,q,-q,0};E6 w=z;R K0=Kf(w);w[5]=1;R K1=Kf(w)-K0;R b2=-K0/K1;if(!(b2>0))return false;z[5]=std::sqrt(b2);return p!=0;}
  return false;}
