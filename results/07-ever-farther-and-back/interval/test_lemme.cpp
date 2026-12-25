// Controle independant de fenalg : trajectoires directes (Newton, coordonnees cartesiennes, long double) pour des points y au hasard dans la fenetre ; comparaison aux polynomes certifies p,U,s,c,w.
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <array>
#include <vector>
#include <string>
#include <random>
#include <algorithm>
typedef long double R;static const int P=24;typedef std::array<R,12> Y;
static void serie(const Y&y,R S[12][P+1]){for(int i=0;i<12;i++)S[i][0]=y[i];R dx[3][P+1],dy[3][P+1],r2[3][P+1],g[3][P+1];static const int I[3]={0,0,1},J[3]={1,2,2};for(int n=0;n<P;n++){R ax[3]={0,0,0},ay[3]={0,0,0};for(int p=0;p<3;p++){dx[p][n]=S[2*J[p]][n]-S[2*I[p]][n];dy[p][n]=S[2*J[p]+1][n]-S[2*I[p]+1][n];R s=0;for(int k=0;k<=n;k++)s+=dx[p][k]*dx[p][n-k]+dy[p][k]*dy[p][n-k];r2[p][n]=s;if(n==0)g[p][0]=1/(s*sqrtl(s));else{R t=0;for(int k=1;k<=n;k++)t+=(-1.5L*k-(n-k))*r2[p][k]*g[p][n-k];g[p][n]=t/(n*r2[p][0]);}R u=0,v=0;for(int k=0;k<=n;k++){u+=dx[p][k]*g[p][n-k];v+=dy[p][k]*g[p][n-k];}ax[I[p]]+=u;ay[I[p]]+=v;ax[J[p]]-=u;ay[J[p]]-=v;}
    for(int i=0;i<3;i++){S[2*i][n+1]=S[6+2*i][n]/(n+1);S[2*i+1][n+1]=S[7+2*i][n]/(n+1);S[6+2*i][n+1]=ax[i]/(n+1);S[7+2*i][n+1]=ay[i]/(n+1);}}}
struct M{int i,j,k,l;};static std::vector<M> mo;static std::vector<double> co[7];static double er[7];
static R ev(int q,const R*y){R s=0;for(size_t a=0;a<mo.size();a++)s+=co[q][a]*powl(y[0],mo[a].i)*powl(y[1],mo[a].j)*powl(y[2],mo[a].k)*powl(y[3],mo[a].l);return s;}

struct El{R c,ex,ey,fx,fy,ho,Q,Qp,r;};
static El elem(const Y&z){int k0=1,i=2,j=0;R x=z[2*j]-z[2*i],Yy=z[2*j+1]-z[2*i+1],p=z[6+2*j]-z[6+2*i],qv=z[7+2*j]-z[7+2*i],X_=1.5L*z[2*k0],Z=1.5L*z[2*k0+1],U=1.5L*z[6+2*k0],W=1.5L*z[7+2*k0];El e;e.c=x*qv-Yy*p;e.r=hypotl(x,Yy);e.ex=qv*e.c/2-x/e.r;e.ey=-p*e.c/2-Yy/e.r;R C=X_*W-Z*U;e.Q=hypotl(X_,Z);e.fx=W*C/3-X_/e.Q;e.fy=-U*C/3-Z/e.Q;e.ho=(U*U+W*W)/2-3/e.Q;e.Qp=(X_*U+Z*W)/e.Q;return e;}
int main(int c,char**a){double Um=atof(a[1]),pm=atof(a[2]),pc=atof(a[3]),qa=3.172,qb=1.0126,qc=.8441;R y[4];for(int i=0;i<4;i++)y[i]=atof(a[4+i]);R R1=25;double AL=0.47243015141,GA=.6483976737507,cu[4]={-0.302920,0.062263,0.573529,-0.872853},cp[4]={-0.1265250,-0.0980250,-0.0557000,-1.4984500};
  R X1=Um*y[0],X2=Um*y[1];auto dp=[&](R s,R t){return qa*(s*s)+qb*(s*t)+qc*(t*t);};R X3=pc+pm*y[2]+dp(X1,X2),X4=pc+pm*y[3]+dp(X2,X1),v[4];for(int i=0;i<4;i++){int sg=i<2?1:-1;v[i]=cu[i]*(X1+sg*X2)+cp[i]*(X3+sg*X4);}
    R al=AL+v[0],ga=GA+v[1],si=v[2],ze=v[3],A=al*al,G=ga*ga,s=2*A+G,r=A+G,X=ga*si-al*ze,k=A*A+.25L*r*(G+s),n=r*r+4*A*r-2*A*r*r-.25L*(r*(X*X+s*si*si)+A*s*ze*ze),be=sqrtl(n/k);R aa[3]={al,al,ga},b[3]={be+si,si-be,ze};
    // derivees des distances : d(a_p)/dtau
    R AA[3],rr[3],m[3],cc[3],da[3];for(int p=0;p<3;p++)AA[p]=aa[p]*aa[p];for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;rr[p]=AA[i]+AA[l];m[p]=aa[l]*b[i]-aa[i]*b[l];cc[p]=.25L*rr[p]*m[p];}for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;da[p]=aa[i]*cc[l]-aa[l]*cc[i]+.25L*rr[p]*s*b[p];}R Jc=rr[0]*rr[1]*rr[2],Ad[3],rd[3];for(int p=0;p<3;p++)Ad[p]=2*aa[p]*da[p]/Jc;for(int p=0;p<3;p++)rd[p]=Ad[(p+1)%3]+Ad[(p+2)%3];
    // place 1=(0,0), 2=(d,0), 3 au-dessus (signe de a1a2a3) ; vitesses relatives : distances donnent radial ; rotation d'ensemble fixee par L=0
    R d12=rr[2],d13=rr[1],d23=rr[0];R x3=(d13*d13-d23*d23+d12*d12)/(2*d12),h2=d13*d13-x3*x3,y3=sqrtl(h2)*(aa[0]*aa[1]*aa[2]>0?1:-1);
    // vitesses dans le repere tournant avec 12 : 1 fixe, 2 = d12', 3 = (x3',y3')
    R xd=(2*d13*rd[1]-2*d23*rd[0]+2*d12*rd[2])/(2*d12)-(d13*d13-d23*d23+d12*d12)*rd[2]/(2*d12*d12),yd=(2*d13*rd[1]-2*x3*xd)/(2*y3);
    R q[6]={0,0,d12,0,x3,y3},w[6]={0,0,rd[2],0,xd,yd};R cx=(q[0]+q[2]+q[4])/3,cy=(q[1]+q[3]+q[5])/3,wx=(w[0]+w[2]+w[4])/3,wy=(w[1]+w[3]+w[5])/3;for(int i=0;i<3;i++){q[2*i]-=cx;q[2*i+1]-=cy;w[2*i]-=wx;w[2*i+1]-=wy;}R L=0,In=0;for(int i=0;i<3;i++){L+=q[2*i]*w[2*i+1]-q[2*i+1]*w[2*i];In+=q[2*i]*q[2*i]+q[2*i+1]*q[2*i+1];}R om=-L/In;for(int i=0;i<3;i++){w[2*i]-=om*q[2*i+1];w[2*i+1]+=om*q[2*i];}
    Y z;for(int i=0;i<6;i++){z[i]=q[i];z[6+i]=w[i];}R E=0;for(int i=6;i<12;i++)E+=z[i]*z[i]/2;E-=1/d12+1/d13+1/d23;

  R S[12][P+1];R tt=0;bool dehors=false;El e0;R t0=0,AA_=0,J2=0,mv[4]={0,0,0,0},rmin=9,rmax=0,Qmax=0;long nsy=0,pas=0;R aire0=0;(void)E;
  while(true){serie(z,S);R mm=0;for(int i=0;i<12;i++)mm=std::max(mm,fabsl(S[i][P]));R h=powl(1e-19L/mm,1.0L/P);Y zz;for(int i=0;i<12;i++){R s_=S[i][P];for(int n=P-1;n>=0;n--)s_=s_*h+S[i][n];zz[i]=s_;}El o=elem(z);z=zz;tt+=h;pas++;El e=elem(z);R ai=(z[2]-z[0])*(z[5]-z[1])-(z[3]-z[1])*(z[4]-z[0]);if(dehors&&(ai>0)!=(aire0>0))nsy++;aire0=ai;
    if(!dehors&&e.Q>=R1){dehors=true;e0=e;t0=tt;}
    if(dehors){AA_+=h/2*(1/(o.Q*o.Q*o.Q)+1/(e.Q*e.Q*e.Q));J2+=h/2*(1/(o.Q*o.Q)+1/(e.Q*e.Q));mv[0]=std::max(mv[0],fabsl(e.c-e0.c));mv[1]=std::max(mv[1],hypotl(e.ex-e0.ex,e.ey-e0.ey));mv[2]=std::max(mv[2],hypotl(e.fx-e0.fx,e.fy-e0.fy));mv[3]=std::max(mv[3],fabsl(e.ho-e0.ho));rmin=std::min(rmin,e.r);rmax=std::max(rmax,e.r);Qmax=std::max(Qmax,e.Q);if(e.Q<R1&&e.Qp<0)break;}
    if(tt>4e5||pas>200000000)break;}
  printf("p=%.6Lf : duree %.1Lf, distance max %.1Lf, alignements %ld, pas %ld ; A=%.6Lf J2=%.5Lf ; variation max c %.6Lf e %.6Lf f %.6Lf ho %.3Le ; r dans [%.4Lf, %.4Lf] ; tour moyen %.4Lf\n",e0.ho,tt-t0,Qmax,nsy,pas,AA_,J2,mv[0],mv[1],mv[2],mv[3],rmin,rmax,2*(tt-t0)/nsy);}
