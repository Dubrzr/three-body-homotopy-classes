// Preuve d'existence par CAPD (intervalles en double precision, ensembles de Lohner C1, application de Poincare) sur les equations regularisees.
// usage : preuve_capd x k duree arrivee(1|2|3|M) [demi-largeur eps] ; masses (1,1,M3) par la variable d'environnement M3 (dyadique)
#include "regul.h"
static int AR=2;
void section(Node,Node in[],int,Node out[],int,Node[],int){
  Node a1=in[0],a2=in[1],b1=in[2],b2=in[3];
  if(AR==1) out[0]=a1*b1+a2*b2; else if(AR==2) out[0]=(a1^2)+(a2^2)-(b1^2)-(b2^2); else if(AR==3) out[0]=a1*b2-a2*b1;
  else {Cx a{a1,a2},b{b1,b2};Cx s=carre(a)-carre(b);out[0]=n2(s)-4*(n2(a)*n2(b));}
}
// conditions d'arrivee : E : r1'=r2'=0 (alignement deja assure par la section) ; M : r3'=0 et r1'+r2'=0
void cond(Node,Node in[],int,Node out[],int,Node[],int){ Tout T; base(in,T); if(AR<4){ // on choisit les deux couples les mieux conditionnes : les deux distances courtes
    if(AR==1){out[0]=dr2(T);out[1]=dr3(T);} else if(AR==2){out[0]=dr1(T);out[1]=dr3(T);} else {out[0]=dr1(T);out[1]=dr2(T);} } else {out[0]=dr3(T);out[1]=dr1(T)+2*dr2(T);} }
template<class M> struct Trait;
int main(int c,char**v){ cout.precision(12); if(getenv("M3"))M3=atof(getenv("M3")); double x=atof(v[1]),k=atof(v[2]),t=atof(v[3]); AR=v[4][0]=='M'?4:v[4][0]-'0'; double eps=c>5?atof(v[5]):1e-11;
 try{
 double U1=M1*M3/(1+x)+M1*M2/(1-x)+M2*M3/2, L=U1*(1-k);
 // ---- approche non rigoureuse : Newton en double sur l'application de Poincare
 DMap df(champ,8,8,0),dobs(obs,8,15,0),dd(departE,2,8,0),dg(cond,8,2,0); DOdeSolver ds(df,20); DNonlinearSection dsec(section,8,0); DPoincareMap dpm(ds,dsec); int n=0; double T=0;
 { DTimeMap tm(ds); tm.stopAfterStep(true); DVector p(2);p[0]=x;p[1]=L; DVector z=dd(p); double deb=0; double S=dsec(z); int cr=0; while(T<t*1.02){ tm(1e9,z,deb); double h=ds.getStep(); const auto&cu=ds.getCurve(); int m=40; for(int i=0;i<m;i++){DVector q=dobs(cu(h*(i+0.5)/m)); T+=h/m*q[12]*q[13]*q[14]; DVector e=cu(h*(i+1.)/m); double Sn=dsec(e); if((S>0)!=(Sn>0)&&fabs(S)>1e-13){cr++; if(fabs(T-t)<0.02*t)n=cr; } S=Sn; } } }
 cout<<"arrivee "<<v[4]<<" : passage numero "<<n<<" de la section"<<endl; if(AR==1)cout<<"(le depart est sur la meme section)"<<endl;
 DVector p(2);p[0]=x;p[1]=L; DMatrix DF(2,2); 
 for(int it=0;it<8;it++){ DMatrix Di(8,2); DVector z=dd(p,Di); double rt=0; DVector P(8); DMatrix DP=DMatrix::Identity(8); for(int i=0;i<n;i++){DMatrix mon(8,8);double r=0;P=dpm(z,mon,r);DP=dpm.computeDP(P,mon,r)*DP;rt+=r;z=P;} DMatrix Dg(2,8); DVector g=dg(P,Dg); DF=Dg*DP*Di; double de=DF[0][0]*DF[1][1]-DF[0][1]*DF[1][0]; double a=(g[0]*DF[1][1]-g[1]*DF[0][1])/de,b=(g[1]*DF[0][0]-g[0]*DF[1][0])/de; p[0]-=a;p[1]-=b; cout<<"newton "<<it<<" "<<a<<" "<<b<<" temps regularise "<<rt<<endl; if(fabs(a)+fabs(b)<1e-15)break; }
 cout.precision(18); cout<<"x="<<p[0]<<" L="<<p[1]<<" k="<<1-p[1]/(M1*M3/(1+p[0])+M1*M2/(1-p[0])+M2*M3/2)<<endl; cout.precision(6);
 // ---- partie rigoureuse
 IMap f(champ,8,8,0),o(obs,8,15,0),d(departE,2,8,0),g(cond,8,2,0); IOdeSolver s(f,24); INonlinearSection sec(section,8,0); IPoincareMap pm(s,sec);
 double de=DF[0][0]*DF[1][1]-DF[0][1]*DF[1][0]; IMatrix C(2,2); C[0][0]=DF[1][1]/de;C[0][1]=-DF[0][1]/de;C[1][0]=-DF[1][0]/de;C[1][1]=DF[0][0]/de;
 C=midMatrix(C);
 IVector p0(2);p0[0]=interval(p[0]);p0[1]=interval(p[1]); IVector y0=d(p0); double ex=eps*fmax(fabs(1-fabs(p[0])),1e-3); double el=eps*p[1]; IVector bo(2);bo[0]=interval(-ex,ex);bo[1]=interval(-el,el); IVector pb=p0+bo;
 // image du centre
 interval rt0; IVector F0; { C0HOTripletonSet S(y0); IVector P=pm(S,rt0,n); F0=g(P); cout<<"centre : conditions d'arrivee "<<F0<<" temps regularise "<<rt0<<endl; }
 // derivee sur la boite
 IMatrix Di(8,2); d(pb,Di); IMatrix Cs(8,8); for(int i=0;i<8;i++)for(int j=0;j<8;j++)Cs[i][j]=i==j?1.:0.; IVector r0(8); 
 // y(p) = y0 + Di.(p-p0) : on range l'incertitude dans les coordonnees 0 et 4 (independantes) apres changement de base
 IMatrix B(8,8); { // base : colonnes 0,1 = colonnes de Di (milieux), completees par des vecteurs canoniques
   for(int i=0;i<8;i++){B[i][0]=Di[i][0].mid();B[i][1]=Di[i][1].mid();for(int j=2;j<8;j++)B[i][j]=0.;} int idx[6]={1,2,3,4,6,7}; for(int j=0;j<6;j++)B[idx[j]][j+2]=1.; r0[0]=bo[0];r0[1]=bo[1]; IVector dev=(Di-IMatrix(midMatrix(Di)))*bo; y0+=dev; }
 C1HORect2Set S1(y0,B,r0); IMatrix mon(8,8); interval rt; IVector P=pm(S1,mon,rt,n); IMatrix DP=pm.computeDP(P,mon,rt); IMatrix Dg(2,8); IVector gP=g(P,Dg); IMatrix DFb=Dg*DP*Di;
 IMatrix I2=IMatrix::Identity(2); IMatrix R=I2-C*DFb; IVector K=-(C*F0)+R*bo; bool ok=subsetInterior(K,bo); cout<<"boite "<<bo<<endl<<"image de Krawczyk "<<K<<endl<<"I - C DF = "<<R<<endl<<"r a l'arrivee "<<IVector(o(P))[12]<<" "<<IVector(o(P))[13]<<" "<<IVector(o(P))[14]<<endl;
 cout<<"valeurs exactes contenues : hamiltonien "<<o(IVector(d(pb)))[7]<<" moment "<<o(IVector(d(pb)))[8]<<endl;
 // ---- mot et absence de chocs sur la boite
 { C0HORect2Set S(y0,B,r0); ITimeMap tm(s); tm.stopAfterStep(true); interval fin=rt; string mot; int sg[3]; bool bon=true; interval rmin[3]={1e9,1e9,1e9}; IVector q0=o(IVector(d(pb))); for(int j=0;j<3;j++)sg[j]=q0[j]>0?1:q0[j]<0?-1:0; 
   if(sg[0]!=0){} ; sg[0]=q0[9]>0?1:-1; bool debut=true; double Tfin=rightBound(rt); interval tps(0.); int nb=0; interval cur(0.);
   while(true){ interval avant=S.getCurrentTime(); tm(interval(Tfin),S); interval h=s.getStep(); const auto&cu=s.getCurve(); int m=64; for(int i=0;i<m;i++){ interval th=h*interval(i,i+1)/m; interval tt=avant+th; if(leftBound(tt)>rightBound(rt))break; bool zonefin=rightBound(tt)>=leftBound(rt); IVector q=o(IVector(cu(th))); nb++;
       int lettres=0; for(int j=0;j<3;j++){ rmin[j]=interval(fmin(double(rmin[j].leftBound()),double(q[12+j].leftBound()))); if(!(q[12+j]>0)){bon=false;cout<<"distance non minoree "<<tt<<endl;} 
         if(q[j]>0||q[j]<0){int z=q[j]>0?1:-1; if(z!=sg[j]){bon=false;cout<<"changement de signe non vu"<<endl;} continue;}
         if(!(q[9+j]>0||q[9+j]<0)){bon=false;cout<<"annulation non simple S"<<j+1<<" "<<tt<<" "<<q[j]<<" "<<q[9+j]<<endl;continue;}
         IVector e=o(IVector(cu(rightBound(th)))); 
         if(j==0&&debut&&avant==0.&&i==0)continue;                 // depart sur S1=0
         if(zonefin&&AR<4&&j==AR-1)continue;                       // arrivee
         if(e[j]>0||e[j]<0){int z=e[j]>0?1:-1; if(z!=sg[j]){mot+=char('1'+j);sg[j]=z;lettres++;}} else {bon=false;cout<<"bord indecis"<<endl;} } if(lettres>1){bon=false;cout<<"deux alignements dans le meme morceau : ordre indecis"<<endl;} }
     if(tm.completed())break; }
   cout<<"mot "<<mot<<(bon?" (toutes les annulations certifiees, aucun choc)":" (NON CERTIFIE)")<<" ; distances > "<<rmin[0].leftBound()<<" "<<rmin[1].leftBound()<<" "<<rmin[2].leftBound()<<" ; "<<nb<<" morceaux"<<endl; ok=ok&&bon; }
 cout<<(ok?"PROUVE":"ECHEC")<<endl;
 }catch(exception&e){cout<<"exception "<<e.what()<<endl;}
}
