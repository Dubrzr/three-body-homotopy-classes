// reperage (double precision, sans garantie) : points symetriques, derivees, directions instables, point de sortie, retour
#include "alpha.h"
static int AX=2; void section(Node,Node in[],int,Node out[],int,Node[],int){out[0]=in[AX];}
typedef DVector V; typedef DMatrix Mx;
static DMap*F,*O; static DOdeSolver*S;
// le point (racine(e),racine(e),0,-2p,2p,b3) : b3 tire de K=0, signe donne
static V plonge(int ax,double x0,double x1,double y0,double y1,int sg){ // coordonnees sur la section a[ax]=0 : les deux autres a puis les deux autres b (ordre croissant)
  int i=ax==0?1:0,j=ax==2?1:2; V z(6); z[ax]=0;z[i]=x0;z[j]=x1;z[3+i]=y0;z[3+j]=y1; double A=x0*x0,B=x1*x1,s=A+B; // r_ij=s, r_i,ax=A, r_j,ax=B
  double m=x1*y0-x0*y1; double c=(s*(m*m)+A*(s*y1*y1)+B*(s*y0*y0))/8-(A*B+s*B+s*A)+s*A*B, q=(s*s+A*A+B*B)/8; z[3+ax]=sg*sqrt(-c/q); return z; }
static Mx dplonge(int ax,const V&z){ // derivee 6x4 : db_ax = -(dK/du)/(dK/db_ax) du
  int i=ax==0?1:0,j=ax==2?1:2; Mx D(6,4); V g=(*F)(z); // F = (dK/db, -dK/da)
  int c[4]={i,j,3+i,3+j}; for(int k=0;k<4;k++){D[c[k]][k]=1; double dK=c[k]<3?-g[3+c[k]]:g[c[k]-3]; D[3+ax][k]=-dK/g[ax];} return D;}
static V coord(int ax,const V&z){int i=ax==0?1:0,j=ax==2?1:2;V c(4);c[0]=z[i];c[1]=z[j];c[2]=z[3+i];c[3]=z[3+j];return c;}
// vole de la section ax0 jusqu'au n-ieme passage de la section ax1 ; renvoie le point et la derivee 4x4
static V vole(const V&z0,int ax0,int ax1,int n,Mx&D,double*tps=0){ AX=ax1; DNonlinearSection sec(section,6,0); DPoincareMap pm(*S,sec); V z=z0; Mx DP=Mx::Identity(6); double T=0; for(int k=0;k<n;k++){Mx mon(6,6);double r=0;V P=pm(z,mon,r);DP=pm.computeDP(P,mon,r)*DP;z=P;T+=r;} int i=ax1==0?1:0,j=ax1==2?1:2; int c[4]={i,j,3+i,3+j}; Mx E=DP*dplonge(ax0,z0); D=Mx(4,4); for(int a=0;a<4;a++)for(int b=0;b<4;b++)D[a][b]=E[c[a]][b]; if(tps)*tps=T; return z; }
static string mot(const V&z0,double tau,double*rmin,double*temps){ DTimeMap tm(*S); tm.stopAfterStep(true); V z=z0; string m; int sg[3]; V f=(*F)(z); for(int k=0;k<3;k++)sg[k]=fabs(z[k])<1e-9?(f[k]>0?1:-1):(z[k]>0?1:-1); double T=0; *rmin=1e9; while(true){ tm(tau,z); double h=S->getStep(); const auto&cu=S->getCurve(); for(int i=1;i<=16;i++){V e=cu(i==16?h:h*i/16.);V o=(*O)(cu(h*(i-.5)/16)); T+=o[7]*h/16; for(int k=0;k<3;k++){int s=e[k]>0?1:-1;if(s!=sg[k]&&fabs(e[k])>1e-12){sg[k]=s;m+=char('1'+k);}} for(int k=4;k<7;k++)*rmin=fmin(*rmin,o[k]);} if(tm.completed())break;} *temps=T; return m; }
static V inv4(const Mx&A,const V&b){return matrixAlgorithms::gauss(A,b);}
int main(){ cout.precision(17); DMap f(champ,6,6,0),o(obs,6,8,0); F=&f;O=&o; DOdeSolver s(f,25); s.setAbsoluteTolerance(1e-17); s.setRelativeTolerance(1e-17); S=&s;
  // lignes : ax0 u0 u1 u2 u3 signe ax1 n  -> temps, rmin, mot, point (6), derivee 4x4
  int ax0,ax1,n,sg; double u[4]; while(cin>>ax0>>u[0]>>u[1]>>u[2]>>u[3]>>sg>>ax1>>n){ try{ V z=plonge(ax0,u[0],u[1],u[2],u[3],sg); Mx D; double t; V w=vole(z,ax0,ax1,n,D,&t); double rm,T; string m=mot(z,t,&rm,&T); cout<<t<<" "<<T<<" "<<rm<<" "<<m<<"-"<<ax1+1; for(int i=0;i<6;i++)cout<<" "<<w[i]; for(int a=0;a<4;a++)for(int b=0;b<4;b++)cout<<" "<<D[a][b]; cout<<endl; }catch(exception&e){cerr<<e.what()<<endl;cout<<"erreur"<<endl;} } }
