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
int main(int c,char**a){FILE*f=fopen(a[1],"r");double Um=atof(a[2]),pm=atof(a[3]),qa=atof(a[4]),qb=atof(a[5]),qc=atof(a[6]);int nb=atoi(a[7]);int d,p_,nm;if(fscanf(f,"%d %d %d",&d,&p_,&nm)!=3)return 1;for(int q=0;q<7;q++){if(fscanf(f,"%la",&er[q])!=1)return 1;for(int i=0;i<nm;i++){M m;double x;if(fscanf(f,"%d %d %d %d %la",&m.i,&m.j,&m.k,&m.l,&x)!=5)return 1;if(q==0)mo.push_back(m);co[q].push_back(x);}}
  std::mt19937 g(7);std::uniform_real_distribution<double> u(-1,1);const double KAP=1.935251,CET=.829176667;double AL=0.47243015141,GA=.6483976737507,cu[4]={-0.302920,0.062263,0.573529,-0.872853},cp[4]={-0.1265250,-0.0980250,-0.0557000,-1.4984500};double mx[7]={0};
  for(int t=0;t<nb;t++){R y[4];for(int i=0;i<4;i++)y[i]=t<16?((t>>i)&1?1:-1):u(g);R X1=Um*y[0],X2=Um*y[1];auto dp=[&](R s,R t){return qa*(s*s)+qb*(s*t)+qc*(t*t);};R X3=pm*y[2]+dp(X1,X2),X4=pm*y[3]+dp(X2,X1),v[4];for(int i=0;i<4;i++){int sg=i<2?1:-1;v[i]=cu[i]*(X1+sg*X2)+cp[i]*(X3+sg*X4);}
    // etat isocele general : distances r13=r23=A+G, r12=2A ; vitesses par les b
    R al=AL+v[0],ga=GA+v[1],si=v[2],ze=v[3],A=al*al,G=ga*ga,s=2*A+G,r=A+G,X=ga*si-al*ze,k=A*A+.25L*r*(G+s),n=r*r+4*A*r-2*A*r*r-.25L*(r*(X*X+s*si*si)+A*s*ze*ze),be=sqrtl(n/k);R aa[3]={al,al,ga},b[3]={be+si,si-be,ze};
    // derivees des distances : d(a_p)/dtau
    R AA[3],rr[3],m[3],cc[3],da[3];for(int p=0;p<3;p++)AA[p]=aa[p]*aa[p];for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;rr[p]=AA[i]+AA[l];m[p]=aa[l]*b[i]-aa[i]*b[l];cc[p]=.25L*rr[p]*m[p];}for(int p=0;p<3;p++){int i=(p+1)%3,l=(p+2)%3;da[p]=aa[i]*cc[l]-aa[l]*cc[i]+.25L*rr[p]*s*b[p];}R Jc=rr[0]*rr[1]*rr[2],Ad[3],rd[3];for(int p=0;p<3;p++)Ad[p]=2*aa[p]*da[p]/Jc;for(int p=0;p<3;p++)rd[p]=Ad[(p+1)%3]+Ad[(p+2)%3];
    // place 1=(0,0), 2=(d,0), 3 au-dessus (signe de a1a2a3) ; vitesses relatives : distances donnent radial ; rotation d'ensemble fixee par L=0
    R d12=rr[2],d13=rr[1],d23=rr[0];R x3=(d13*d13-d23*d23+d12*d12)/(2*d12),h2=d13*d13-x3*x3,y3=sqrtl(h2)*(aa[0]*aa[1]*aa[2]>0?1:-1);
    // vitesses dans le repere tournant avec 12 : 1 fixe, 2 = d12', 3 = (x3',y3')
    R xd=(2*d13*rd[1]-2*d23*rd[0]+2*d12*rd[2])/(2*d12)-(d13*d13-d23*d23+d12*d12)*rd[2]/(2*d12*d12),yd=(2*d13*rd[1]-2*x3*xd)/(2*y3);
    R q[6]={0,0,d12,0,x3,y3},w[6]={0,0,rd[2],0,xd,yd};R cx=(q[0]+q[2]+q[4])/3,cy=(q[1]+q[3]+q[5])/3,wx=(w[0]+w[2]+w[4])/3,wy=(w[1]+w[3]+w[5])/3;for(int i=0;i<3;i++){q[2*i]-=cx;q[2*i+1]-=cy;w[2*i]-=wx;w[2*i+1]-=wy;}R L=0,In=0;for(int i=0;i<3;i++){L+=q[2*i]*w[2*i+1]-q[2*i+1]*w[2*i];In+=q[2*i]*q[2*i]+q[2*i+1]*q[2*i+1];}R om=-L/In;for(int i=0;i<3;i++){w[2*i]-=om*q[2*i+1];w[2*i+1]+=om*q[2*i];}
    Y z;for(int i=0;i<6;i++){z[i]=q[i];z[6+i]=w[i];}R E=0;for(int i=6;i<12;i++)E+=z[i]*z[i]/2;E-=1/d12+1/d13+1/d23;
    R S[12][P+1];int k0=1;/* corps 2 s'eloigne */R val[7];R tt=0;R Rc=ev(5,y);while(tt<400){serie(z,S);R mm=0;for(int i=0;i<12;i++)mm=std::max(mm,fabsl(S[i][P]));R h=powl(1e-19L/mm,1.0L/P);
        // arret quand la distance exterieure vaut celle du polynome
        auto ext=[&](R x){R X_=0,Y_=0;R a_=0,b_=0;for(int n=P;n>=0;n--){a_=a_*x+S[2*k0][n];b_=b_*x+S[2*k0+1][n];}X_=1.5L*a_;Y_=1.5L*b_;return hypotl(X_,Y_);};bool fin=false;if(ext(h)>=Rc&&ext(0)<Rc){R lo=0,hi=h;for(int it=0;it<80;it++){R mi=(lo+hi)/2;(ext(mi)<Rc?lo:hi)=mi;}h=(lo+hi)/2;fin=true;}Y zz;for(int i=0;i<12;i++){R s_=S[i][P];for(int n=P-1;n>=0;n--)s_=s_*h+S[i][n];zz[i]=s_;}z=zz;tt+=h;if(fin)break;}
    int i=(k0+1)%3,j=(k0+2)%3;R x=z[2*j]-z[2*i],Yy=z[2*j+1]-z[2*i+1],p=z[6+2*j]-z[6+2*i],qv=z[7+2*j]-z[7+2*i],X_=1.5L*z[2*k0],Z=1.5L*z[2*k0+1],U=1.5L*z[6+2*k0],W=1.5L*z[7+2*k0];R cb=x*qv-Yy*p,rb=hypotl(x,Yy),ex=qv*cb/2-x/rb,ey=-p*cb/2-Yy/rb,C=X_*W-Z*U,Q=hypotl(X_,Z),fx=W*C/3-X_/Q,fy=-U*C/3-Z/Q;R ho=(U*U+W*W)/2-3/Q,ww=ex*fy-ey*fx;if(cb<0){cb=-cb;ww=-ww;}
    val[0]=ho;val[1]=.5L*(cb-CET)+ww/(2*KAP);val[2]=.5L*(cb-CET)-ww/(2*KAP);val[3]=cb;val[4]=ww;val[5]=Q;val[6]=(X_*U+Z*W)/Q;R e_[7];for(int u_=0;u_<7;u_++){e_[u_]=fabsl(val[u_]-ev(u_,y));mx[u_]=std::max(mx[u_],(double)e_[u_]);}if(t<3||t==nb-1)printf("y=(%.2Lf %.2Lf %.2Lf %.2Lf) t=%.3Lf E+1=%.1Le ; p %.9Lf ecart %.1Le ; U %.9Lf ecart %.1Le ; s %.9Lf ecart %.1Le ; R %.6Lf\n",y[0],y[1],y[2],y[3],tt,E+1,val[0],e_[0],val[1],e_[1],val[2],e_[2],val[5]);}
  const char*nn[7]={"p","U","s","c","w","R","R'"};for(int q=0;q<7;q++)printf("%s : ecart maximal sur %d points %.2e ; erreur annoncee %.2e %s\n",nn[q],nb,mx[q],er[q],mx[q]<=er[q]?"OK":"*** DEPASSE");}
