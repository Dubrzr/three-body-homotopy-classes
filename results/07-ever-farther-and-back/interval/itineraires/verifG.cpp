// Controle independant de fenalgG : trajectoires directes (Newton, coordonnees cartesiennes, precision etendue) pour des points y des fenetres d'itineraire, coins compris ; comparaison aux polynomes certifies.
// ./verifG sortie.txt carte.txt N|R points
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <array>
#include <vector>
#include <string>
#include <random>
#include <algorithm>
#include <cstring>
typedef long double R;static const int P=24;typedef std::array<R,12> Y;
static void serie(const Y&y,R S[12][P+1]){for(int i=0;i<12;i++)S[i][0]=y[i];R dx[3][P+1],dy[3][P+1],r2[3][P+1],g[3][P+1];static const int I[3]={0,0,1},J[3]={1,2,2};for(int n=0;n<P;n++){R ax[3]={0,0,0},ay[3]={0,0,0};for(int p=0;p<3;p++){dx[p][n]=S[2*J[p]][n]-S[2*I[p]][n];dy[p][n]=S[2*J[p]+1][n]-S[2*I[p]+1][n];R s=0;for(int k=0;k<=n;k++)s+=dx[p][k]*dx[p][n-k]+dy[p][k]*dy[p][n-k];r2[p][n]=s;if(n==0)g[p][0]=1/(s*sqrtl(s));else{R t=0;for(int k=1;k<=n;k++)t+=(-1.5L*k-(n-k))*r2[p][k]*g[p][n-k];g[p][n]=t/(n*r2[p][0]);}R u=0,v=0;for(int k=0;k<=n;k++){u+=dx[p][k]*g[p][n-k];v+=dy[p][k]*g[p][n-k];}ax[I[p]]+=u;ay[I[p]]+=v;ax[J[p]]-=u;ay[J[p]]-=v;}
    for(int i=0;i<3;i++){S[2*i][n+1]=S[6+2*i][n]/(n+1);S[2*i+1][n+1]=S[7+2*i][n]/(n+1);S[6+2*i][n+1]=ax[i]/(n+1);S[7+2*i][n+1]=ay[i]/(n+1);}}}

static void fenetre(const R*u,Y&z){R al=u[0],ga=u[1],si=u[2],ze=u[3],A=al*al,G=ga*ga,s=2*A+G,r=A+G,X=ga*si-al*ze,k=A*A+.25L*r*(G+s),n=r*r+4*A*r-2*A*r*r-.25L*(r*(X*X+s*si*si)+A*s*ze*ze),be=sqrtl(n/k);R aa[3]={al,al,ga},b[3]={be+si,si-be,ze};R AA[3],rr[3],m[3],cc[3],da[3];for(int p=0;p<3;p++)AA[p]=aa[p]*aa[p];for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;rr[p]=AA[i]+AA[l];m[p]=aa[l]*b[i]-aa[i]*b[l];cc[p]=.25L*rr[p]*m[p];}for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;da[p]=aa[i]*cc[l]-aa[l]*cc[i]+.25L*rr[p]*s*b[p];}R Jc=rr[0]*rr[1]*rr[2],Ad[3],rd[3];for(int p=0;p<3;p++)Ad[p]=2*aa[p]*da[p]/Jc;for(int p=0;p<3;p++)rd[p]=Ad[(p+1)%3]+Ad[(p+2)%3];
  R d12=rr[2],d13=rr[1],d23=rr[0];R x3=(d13*d13-d23*d23+d12*d12)/(2*d12),h2=d13*d13-x3*x3,y3=sqrtl(h2)*(aa[0]*aa[1]*aa[2]>0?1:-1);R xd=(2*d13*rd[1]-2*d23*rd[0]+2*d12*rd[2])/(2*d12)-(d13*d13-d23*d23+d12*d12)*rd[2]/(2*d12*d12),yd=(2*d13*rd[1]-2*x3*xd)/(2*y3);
  R q[6]={0,0,d12,0,x3,y3},w[6]={0,0,rd[2],0,xd,yd};R cx=(q[0]+q[2]+q[4])/3,cy=(q[1]+q[3]+q[5])/3,wx=(w[0]+w[2]+w[4])/3,wy=(w[1]+w[3]+w[5])/3;for(int i=0;i<3;i++){q[2*i]-=cx;q[2*i+1]-=cy;w[2*i]-=wx;w[2*i+1]-=wy;}R L=0,In=0;for(int i=0;i<3;i++){L+=q[2*i]*w[2*i+1]-q[2*i+1]*w[2*i];In+=q[2*i]*q[2*i]+q[2*i+1]*q[2*i+1];}R om=-L/In;for(int i=0;i<3;i++){w[2*i]-=om*q[2*i+1];w[2*i+1]+=om*q[2*i];}for(int i=0;i<6;i++){z[i]=q[i];z[6+i]=w[i];}}

struct M{int i,j,k,l;};static std::vector<M> mo;static std::vector<double> co[6];static double er[6];
static R ev(int q,const R*y){R s=0;for(size_t a=0;a<mo.size();a++)s+=co[q][a]*powl(y[0],mo[a].i)*powl(y[1],mo[a].j)*powl(y[2],mo[a].k)*powl(y[3],mo[a].l);return s;}
int main(int c,char**a){FILE*f=fopen(a[1],"r"),*g_=fopen(a[2],"r");bool renv=a[3][0]=='R';int nb=atoi(a[4]),d,p_,nm,k0;char mot[4000];if(!f||!g_||fscanf(f,"%d %d %d %d %3999s",&d,&p_,&nm,&k0,mot)!=5)return 1;k0--;const char*nom[6]={"h","c","w","g","R","R'"};
  for(int q=0;q<6;q++){if(fscanf(f,"%la",&er[q])!=1)return 1;for(int i=0;i<nm;i++){M m;double x;if(fscanf(f,"%d %d %d %d %la",&m.i,&m.j,&m.k,&m.l,&x)!=5)return 1;if(q==0)mo.push_back(m);co[q].push_back(x);}}
  struct T{int m[4];double x[4];};std::vector<T> ca;int n;if(fscanf(g_,"%d",&n)!=1)return 1;for(int q=0;q<n;q++){T t;if(fscanf(g_,"%d %d %d %d %la %la %la %la",t.m,t.m+1,t.m+2,t.m+3,t.x,t.x+1,t.x+2,t.x+3)!=8)return 1;ca.push_back(t);}
  std::mt19937 g(11);std::uniform_real_distribution<double> un(-1,1);double mx[6]={0};R dmin=1e9;bool motok=true;
  for(int t=0;t<nb;t++){R y[4];for(int i=0;i<4;i++)y[i]=t<16?((t>>i)&1?1:-1):un(g);
    // fenetre renversee : etat = R(carte(y2,y1,y4,y3)) ; R change le signe de si et ze
    R Yy_[4]={y[0],y[1],y[2],y[3]};if(renv){std::swap(Yy_[0],Yy_[1]);std::swap(Yy_[2],Yy_[3]);}R x[4]={0,0,0,0};for(auto&q:ca)for(int v=0;v<4;v++)x[v]+=q.x[v]*powl(Yy_[0],q.m[0])*powl(Yy_[1],q.m[1])*powl(Yy_[2],q.m[2])*powl(Yy_[3],q.m[3]);if(renv){x[2]=-x[2];x[3]=-x[3];}
    Y z;fenetre(x,z);R S[12][P+1],tt=0,Rc=ev(4,y);int nl=0,sg0=0;auto air=[](const Y&y){return (y[2]-y[0])*(y[5]-y[1])-(y[3]-y[1])*(y[4]-y[0]);};sg0=air(z)>0?1:-1;
    while(tt<2000){serie(z,S);R mm=0;for(int i=0;i<12;i++)mm=std::max(mm,fabsl(S[i][P]));R h=powl(1e-19L/mm,1.0L/P);auto ext=[&](R x){R a_=0,b_=0;for(int n=P;n>=0;n--){a_=a_*x+S[2*k0][n];b_=b_*x+S[2*k0+1][n];}return hypotl(1.5L*a_,1.5L*b_);};bool fin=false;if(ext(h)>=Rc&&ext(0)<Rc){R lo=0,hi=h;for(int it=0;it<80;it++){R mi=(lo+hi)/2;(ext(mi)<Rc?lo:hi)=mi;}h=(lo+hi)/2;fin=true;}
      Y zz;for(int i=0;i<12;i++){R s_=S[i][P];for(int n=P-1;n>=0;n--)s_=s_*h+S[i][n];zz[i]=s_;}z=zz;tt+=h;for(int p=0;p<3;p++){int i=p==2?1:0,j=p==0?1:2;dmin=std::min(dmin,hypotl(z[2*i]-z[2*j],z[2*i+1]-z[2*j+1]));}
      int s1=air(z)>0?1:-1;if(s1!=sg0){R d[3]={hypotl(z[2]-z[4],z[3]-z[5]),hypotl(z[0]-z[4],z[1]-z[5]),hypotl(z[0]-z[2],z[1]-z[3])};int q=d[0]>d[1]&&d[0]>d[2]?0:d[1]>d[2]?1:2;if(mot[nl]!=char('1'+q))motok=false;nl++;sg0=s1;}if(fin)break;}
    if(nl!=(int)strlen(mot))motok=false;
    int i=(k0+1)%3,j=(k0+2)%3;R X=z[2*j]-z[2*i],Yb=z[2*j+1]-z[2*i+1],p=z[6+2*j]-z[6+2*i],qv=z[7+2*j]-z[7+2*i],X_=1.5L*z[2*k0],Z=1.5L*z[2*k0+1],U=1.5L*z[6+2*k0],W=1.5L*z[7+2*k0];R cb=X*qv-Yb*p,rb=hypotl(X,Yb),ex=qv*cb/2-X/rb,ey=-p*cb/2-Yb/rb,C=X_*W-Z*U,Q=hypotl(X_,Z),fx=W*C/3-X_/Q,fy=-U*C/3-Z/Q;
    R val[6]={(U*U+W*W)/2-3/Q,cb,ex*fy-ey*fx,ex*fx+ey*fy,Q,(X_*U+Z*W)/Q};for(int u=0;u<6;u++)mx[u]=std::max(mx[u],(double)fabsl(val[u]-ev(u,y)));
    if(t==0||t==nb-1){printf("y=(%.2Lf %.2Lf %.2Lf %.2Lf) t=%.3Lf ;",y[0],y[1],y[2],y[3],tt);for(int u=0;u<6;u++)printf(" %s %.7Lf (%.0Le)",nom[u],val[u],fabsl(val[u]-ev(u,y)));puts("");}}
  bool ok=motok;for(int q=0;q<6;q++){ok=ok&&mx[q]<=er[q];printf("%s : ecart %.1e, erreur annoncee %.1e ; ",nom[q],mx[q],er[q]);}printf("\n%d points, mots %s, plus petite distance %.4Lf : %s\n",nb,motok?"identiques":"*** DIFFERENTS",dmin,ok?"OK":"*** ECHEC");}
