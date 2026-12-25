// Controle independant de fenalgF et fen2 (chute libre) : trajectoires directes (Newton, coordonnees cartesiennes, long double) pour des points y au hasard dans la fenetre ; comparaison aux polynomes certifies p,U,s,c,w.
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
static void place(const R*aa,const R*b,Y&z){R AA[3],rr[3],m[3],cc[3],da[3],s=0;for(int p=0;p<3;p++){AA[p]=aa[p]*aa[p];s+=AA[p];}for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;rr[p]=AA[i]+AA[l];m[p]=aa[l]*b[i]-aa[i]*b[l];cc[p]=.25L*rr[p]*m[p];}for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;da[p]=aa[i]*cc[l]-aa[l]*cc[i]+.25L*rr[p]*s*b[p];}R Jc=rr[0]*rr[1]*rr[2],Ad[3],rd[3];for(int p=0;p<3;p++)Ad[p]=2*aa[p]*da[p]/Jc;for(int p=0;p<3;p++)rd[p]=Ad[(p+1)%3]+Ad[(p+2)%3];
    R d12=rr[2],d13=rr[1],d23=rr[0];R x3=(d13*d13-d23*d23+d12*d12)/(2*d12),h2=d13*d13-x3*x3,y3=sqrtl(h2)*(aa[0]*aa[1]*aa[2]>0?1:-1);
    R xd=(2*d13*rd[1]-2*d23*rd[0]+2*d12*rd[2])/(2*d12)-(d13*d13-d23*d23+d12*d12)*rd[2]/(2*d12*d12),yd=(2*d13*rd[1]-2*x3*xd)/(2*y3);
    R q[6]={0,0,d12,0,x3,y3},w[6]={0,0,rd[2],0,xd,yd};R cx=(q[0]+q[2]+q[4])/3,cy=(q[1]+q[3]+q[5])/3,wx=(w[0]+w[2]+w[4])/3,wy=(w[1]+w[3]+w[5])/3;for(int i=0;i<3;i++){q[2*i]-=cx;q[2*i+1]-=cy;w[2*i]-=wx;w[2*i+1]-=wy;}R L=0,In=0;for(int i=0;i<3;i++){L+=q[2*i]*w[2*i+1]-q[2*i+1]*w[2*i];In+=q[2*i]*q[2*i]+q[2*i+1]*q[2*i+1];}R om=-L/In;for(int i=0;i<3;i++){w[2*i]-=om*q[2*i+1];w[2*i+1]+=om*q[2*i];}for(int i=0;i<6;i++){z[i]=q[i];z[6+i]=w[i];}}
int main(int c,char**a){ // ./verifF 4|2 sortie.txt carte.txt points
  bool quatre=a[1][0]=='4';FILE*f=fopen(a[2],"r"),*g_=fopen(a[3],"r");int nb=atoi(a[4]),d,p_,nm;if(!f||!g_||fscanf(f,"%d %d %d",&d,&p_,&nm)!=3)return 1;const char*n4[7]={"p","U","s","c","w","R","R'"},*n2[6]={"h","w","c","g","R","R'"};int NQ=quatre?7:6;
  for(int q=0;q<NQ;q++){char t[9];if(!quatre&&fscanf(f,"%8s",t)!=1)return 1;if(fscanf(f,"%la",&er[q])!=1)return 1;for(int i=0;i<nm;i++){M m={0,0,0,0};double x;if(quatre?fscanf(f,"%d %d %d %d %la",&m.i,&m.j,&m.k,&m.l,&x)!=5:fscanf(f,"%d %d %la",&m.i,&m.j,&x)!=3)return 1;if(q==0)mo.push_back(m);co[q].push_back(x);}}
  int D;double cs,kp,e1[3],e2[3];if(fscanf(g_,"%d",&D)!=1)return 1;if(quatre)if(fscanf(g_,"%lf %lf %lf %lf %lf %lf %lf %lf",&cs,&kp,e1,e1+1,e1+2,e2,e2+1,e2+2)!=8)return 1;struct T{int m[4];double x;};std::vector<T> ca[4];for(int v=0;v<(quatre?4:2);v++){int n=0;for(int i=0;i<=D;i++)for(int j=0;i+j<=D;j++){if(!quatre)n++;else for(int k=0;i+j+k<=D;k++)n+=D-i-j-k+1;}for(int q=0;q<n;q++){T t={{0,0,0,0},0};if(quatre?fscanf(g_,"%d %d %d %d %la",t.m,t.m+1,t.m+2,t.m+3,&t.x)!=5:fscanf(g_,"%d %d %la",t.m,t.m+1,&t.x)!=3)return 1;ca[v].push_back(t);}}
  std::mt19937 g(7);std::uniform_real_distribution<double> un(-1,1);const double KAP=1.142061,CET=.909969;double mx[7]={0};R dmin=1e9;
  for(int t=0;t<nb;t++){R y[4]={0,0,0,0};int nv=quatre?4:2;for(int i=0;i<nv;i++)y[i]=t<(1<<nv)?((t>>i)&1?1:-1):un(g);R x[4]={0,0,0,0};for(int v=0;v<nv;v++)for(auto&q:ca[v])x[v]+=q.x*powl(y[0],q.m[0])*powl(y[1],q.m[1])*powl(y[2],q.m[2])*powl(y[3],q.m[3]);
    R u=x[0],v=x[1],gg=1-1/u,r13=1/(gg*v),r23=1/(gg*(1-v));Y z;R tt=0;
    if(!quatre){ // directement : triangle de cotes u, r13, r23, vitesses nulles
      R x3=(r13*r13-r23*r23+u*u)/(2*u),y3=sqrtl(r13*r13-x3*x3);R q[6]={0,0,u,0,x3,y3};R cx=(q[2]+q[4])/3,cy=q[5]/3;for(int i=0;i<3;i++){z[2*i]=q[2*i]-cx;z[2*i+1]=q[2*i+1]-cy;}for(int i=6;i<12;i++)z[i]=0;}
    else{R A[3]={sqrtl((u+r13-r23)/2),sqrtl((u+r23-r13)/2),sqrtl((r13+r23-u)/2)},b[3];for(int i=0;i<3;i++)b[i]=e1[i]*x[2]+e2[i]*x[3];R rr[3],s=0,K=0;for(int p=0;p<3;p++)s+=A[p]*A[p];for(int p=0;p<3;p++)rr[p]=s-A[p]*A[p];for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;R m=A[l]*b[i]-A[i]*b[l];K+=rr[p]*(m*m+s*b[p]*b[p])/8;}K/=rr[0]*rr[1]*rr[2];R sg=sqrtl(1-K);R aa[3]={sg*A[0],sg*A[1],-sg*A[2]},bb[3]={b[0],b[1],-b[2]};place(aa,bb,z);}
    R E=0;for(int i=6;i<12;i++)E+=z[i]*z[i]/2;E-=1/hypotl(z[0]-z[2],z[1]-z[3])+1/hypotl(z[0]-z[4],z[1]-z[5])+1/hypotl(z[2]-z[4],z[3]-z[5]);
    R S[12][P+1];int k0=2;R val[7];R Rc=ev(quatre?5:4,y);while(tt<1000){serie(z,S);R mm=0;for(int i=0;i<12;i++)mm=std::max(mm,fabsl(S[i][P]));R h=powl(1e-19L/mm,1.0L/P);
        auto ext=[&](R x){R a_=0,b_=0;for(int n=P;n>=0;n--){a_=a_*x+S[2*k0][n];b_=b_*x+S[2*k0+1][n];}return hypotl(1.5L*a_,1.5L*b_);};bool fin=false;if(ext(h)>=Rc&&ext(0)<Rc){R lo=0,hi=h;for(int it=0;it<80;it++){R mi=(lo+hi)/2;(ext(mi)<Rc?lo:hi)=mi;}h=(lo+hi)/2;fin=true;}Y zz;for(int i=0;i<12;i++){R s_=S[i][P];for(int n=P-1;n>=0;n--)s_=s_*h+S[i][n];zz[i]=s_;}z=zz;tt+=h;for(int p=0;p<3;p++){int i=p==2?1:0,j=p==0?1:2;dmin=std::min(dmin,hypotl(z[2*i]-z[2*j],z[2*i+1]-z[2*j+1]));}if(fin)break;}
    int i=0,j=1;R X=z[2*j]-z[2*i],Yy=z[2*j+1]-z[2*i+1],p=z[6+2*j]-z[6+2*i],qv=z[7+2*j]-z[7+2*i],X_=1.5L*z[2*k0],Z=1.5L*z[2*k0+1],U=1.5L*z[6+2*k0],W=1.5L*z[7+2*k0];R cb=X*qv-Yy*p,rb=hypotl(X,Yy),ex=qv*cb/2-X/rb,ey=-p*cb/2-Yy/rb,C=X_*W-Z*U,Q=hypotl(X_,Z),fx=W*C/3-X_/Q,fy=-U*C/3-Z/Q;R ho=(U*U+W*W)/2-3/Q,ww=ex*fy-ey*fx,gd=ex*fx+ey*fy,Rp=(X_*U+Z*W)/Q;
    if(quatre){if(t==0&&cb<0)puts("attention : c<0");val[0]=ho;val[1]=.5L*(cb-CET)+ww/(2*KAP);val[2]=.5L*(cb-CET)-ww/(2*KAP);val[3]=cb;val[4]=ww;val[5]=Q;val[6]=Rp;}else{val[0]=ho;val[1]=ww;val[2]=cb;val[3]=gd;val[4]=Q;val[5]=Rp;}
    for(int u_=0;u_<NQ;u_++)mx[u_]=std::max(mx[u_],(double)fabsl(val[u_]-ev(u_,y)));if(t<3||t==nb-1){printf("y=(%.2Lf %.2Lf %.2Lf %.2Lf) t=%.3Lf E+1=%.1Le ;",y[0],y[1],y[2],y[3],tt,E+1);for(int u_=0;u_<NQ;u_++)printf(" %s %.8Lf (%.0Le)",quatre?n4[u_]:n2[u_],val[u_],fabsl(val[u_]-ev(u_,y)));puts("");}}
  for(int q=0;q<NQ;q++)printf("%s : ecart maximal sur %d points %.2e ; erreur annoncee %.2e %s\n",quatre?n4[q]:n2[q],nb,mx[q],er[q],mx[q]<=er[q]?"OK":"*** DEPASSE");printf("plus petite distance vue aux pas de temps : %.5Lf\n",dmin);}
