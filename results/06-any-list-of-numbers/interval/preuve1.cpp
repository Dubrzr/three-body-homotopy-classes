// PREMIER PROGRAMME (bibliotheque CAPD, equations reduites et regularisees, voir alpha.h).
// Il certifie 69 recouvrements de boites, le long de deux chaines :
//   P : du point symetrique B au point symetrique A du ballet « manege » (8 vols) ;
//   Q : de la porte de sortie, dans la boite de B, au point symetrique K de l'excursion (61 vols).
// Une boite : { c + W diag(t) (x1,x2,y1,y2), |x|<=1, |y|<=1 }.  x : directions etirees ; y : directions contractees.
// Recouvrement N => N' (en coordonnees normalisees, F = image de N lue dans N') : il existe 0<d1<1, 0<d2<1 et des signes s1,s2 tels que
//   (1) s1 sgn(x1) F1 > 1   si |x1| >= d1 ;
//   (2) s2 sgn(x2) F2 > 1   si |x1| <= d1 et |x2| >= d2 ;
//   (3) |F3| < 1 et |F4| < 1 si |x1| <= d1 et |x2| <= d2.
// Usage : ./preuve1 boites.txt        (tout ce qui est verifie est imprime ; derniere ligne : PROUVE ou ECHEC)
#include "trajet.h"
#include <iomanip>
struct Reglages{double plafond1,plafond2,marge,margey;};
struct Bilan{double d1=0,d2=0,q=0,cond=0;};                       // pires valeurs rencontrees
struct Maillon{int ax,sg;IVector c;IMatrix W;};
static Maillon lit(Donnees&d,const string&n){Maillon m;const dv&s=d[n+"_s"],&c=d[n+"_c"],&w=d[n+"_W"];m.ax=int(s[0]);m.sg=int(s[1]);m.c=IVector(4);m.W=IMatrix(4,4);for(int k=0;k<4;k++){m.c[k]=interval(c[k]);for(int j=0;j<4;j++)m.W[k][j]=interval(w[4*j+k]);}return m;}
// les boites de B, A et K doivent etre exactement symetriques : le renversement du temps, compose avec l'echange des corps i et j, s'ecrit
// (a_i,a_j,b_i,b_j) -> (s a_j, s a_i, -s b_j, -s b_i), s = signe de a_i a_j ; il doit fixer le centre et echanger chaque direction etiree avec la direction contractee de meme rang.
// Le corps du milieu doit etre le 3 en B et en A, le 2 en K.
static void symetrique(Donnees&d,const string&n,int milieu){ if(d[n+"_s"].size()!=2||d[n+"_s"][0]!=milieu-1)throw Preuve("mauvais corps au milieu : "+n); const dv&c=d[n+"_c"],&w=d[n+"_W"]; if(c.size()!=4||w.size()!=16||c[0]==0||c[1]==0)throw Preuve("donnee mal formee : "+n); double s=(c[0]>0)==(c[1]>0)?1:-1; bool ok=c[0]==s*c[1]&&c[2]==-s*c[3]; for(int j=0;j<2;j++){const double*x=&w[4*j],*y=&w[4*(j+2)];ok=ok&&y[0]==s*x[1]&&y[1]==s*x[0]&&y[2]==-s*x[3]&&y[3]==-s*x[2];} if(!ok)throw Preuve("boite non symetrique : "+n); }
static double haut(const interval&x){return x.rightBound();} static double bas(const interval&x){return x.leftBound();}
static interval mg(const interval&x){return interval(borne(x));}   // borne superieure de |x|
static interval mi(const interval&x){return x>0.?interval(x.leftBound()):x<0.?interval(-x.rightBound()):interval(0.);} // borne inferieure de |x|
// un vol certifie de N (centre c, eventuellement connu a dc pres) vers M : choisit les tailles t1 de M et verifie (1), (2), (3)
static void maillon(Moteur&m,const Maillon&N,const IVector&dc,const dv&t,const Maillon&M,dv&t1,const Reglages&R,Bilan&b,bool parle){
  IVector r(4),wc=inverse(N.W)*dc; for(int j=0;j<4;j++)r[j]=interval(-t[j],t[j])+wc[j];
  int sg1; IVector P0; IMatrix J; vector<IMatrix> T2; m.vol(N.ax,N.sg,N.c,N.W,r,M.ax,sg1,P0,J,T2); if(sg1!=M.sg)throw Preuve("sens de traversee");
  IMatrix Wi=inverse(M.W),L=Wi*(J*N.W); IVector f0=Wi*(P0-M.c)+L*wc; IMatrix K[4]; { IMatrix T[4]; for(int a=0;a<4;a++){T[a]=IMatrix(4,4);for(int i=0;i<4;i++)for(int j=i;j<4;j++){interval co(0.);for(int k=0;k<4;k++)for(int l=k;l<4;l++){interval x=N.W[k][i]*N.W[l][j];if(i!=j)x+=N.W[k][j]*N.W[l][i];co+=T2[a][k][l]*x;}T[a][i][j]=co;}}
    for(int a=0;a<4;a++){K[a]=IMatrix(4,4);for(int i=0;i<4;i++)for(int j=i;j<4;j++){interval s(0.);for(int c=0;c<4;c++)s+=Wi[a][c]*T[c][i][j];K[a][i][j]=s;}} }
  auto Q=[&](int a,const interval*x){interval s(0.);for(int i=0;i<4;i++)for(int j=i;j<4;j++)s+=mg(K[a][i][j])*x[i]*x[j];return s;};
  interval x[4]; for(int j=0;j<4;j++)x[j]=mg(r[j]); interval g1=mi(L[0][0])*interval(t[0]),g2=mi(L[1][1])*interval(t[1]); t1.assign(4,0);
  // (1)
  interval E1=mg(f0[0])+mg(L[0][1])*x[1]+mg(L[0][2])*x[2]+mg(L[0][3])*x[3]+Q(0,x); t1[0]=fmin(R.plafond1,bas((g1-E1)/interval(1+R.marge))); if(!(t1[0]>0))throw Preuve("pas de place dans la direction 1");
  double d1=haut((interval(t1[0])+E1)/g1)*(1+1e-12); if(!(d1<1)||!(g1*interval(d1)-E1>interval(t1[0])))throw Preuve("(1) echoue");
  // (2)
  x[0]=interval(d1)*interval(t[0])+mg(wc[0]); interval E2=mg(f0[1])+mg(L[1][0])*x[0]+mg(L[1][2])*x[2]+mg(L[1][3])*x[3]+Q(1,x); t1[1]=fmin(R.plafond2,bas((g2-E2)/interval(1+R.marge))); if(!(t1[1]>0))throw Preuve("pas de place dans la direction 2");
  double d2=haut((interval(t1[1])+E2)/g2)*(1+1e-12); if(!(d2<1)||!(g2*interval(d2)-E2>interval(t1[1])))throw Preuve("(2) echoue");
  // (3)
  x[1]=interval(d2)*interval(t[1])+mg(wc[1]); for(int a=2;a<4;a++){interval E=mg(f0[a])+Q(a,x);for(int j=0;j<4;j++)E+=mg(L[a][j])*x[j]; t1[a]=haut(E)*(1+R.margey); if(!(E<interval(t1[a])))throw Preuve("(3) echoue");}
  b.d1=fmax(b.d1,d1);b.d2=fmax(b.d2,d2);
  if(parle)cout<<"   corps "<<N.ax+1<<" -> "<<M.ax+1<<"  d1="<<setw(7)<<d1<<" d2="<<setw(7)<<d2<<"  tailles x "<<t1[0]<<" "<<t1[1]<<"  y "<<t1[2]<<" "<<t1[3]<<endl; }
int main(int c,char**v){ cout.precision(3); const double marge=.1,margey=.05;
 try{ Donnees d(c>1?v[1]:"boites.txt"); Moteur m(18,14); const dv&T=d["tailles"]; if(T.size()!=8)throw Preuve("tailles"); const double r1=T[0],r2=T[1],a1=T[2],a2=T[3]; const int bascule=int(T[6]); IVector z(4); const int nP=d["P_mot"].size(),nQ=d["Q_mot"].size(); symetrique(d,"P0",3);symetrique(d,"P"+to_string(nP),3);symetrique(d,"Q"+to_string(nQ),2); cout<<"boites de B, A et K : symetriques"<<endl;
  for(int ch=0;ch<2;ch++){ const string nom=ch?"Q":"P"; const int n=ch?nQ:nP; cout<<(ch?"Q : de la porte de sortie (boite de B) a K":"P : de B a A")<<endl; Maillon N=lit(d,"P0"); IVector dc=z; dv t{r1,r2,r1,r2}; Bilan b;
    if(ch){ interval x1(d["xq"][0]),x2(d["xq"][1]); if(!(mg(x1)+interval(a1)<interval(r1)&&mg(x2)+interval(a2)<interval(r2)))throw Preuve("la porte de sortie deborde de la boite de B"); IVector c0=N.c; for(int k=0;k<4;k++)c0[k]+=N.W[k][0]*x1+N.W[k][1]*x2; N.c=midVector(c0); dc=c0-N.c; t[0]=a1;t[1]=a2; }
    for(int k=1;k<=n;k++){ Maillon M=lit(d,nom+to_string(k)); if(M.ax!=int(d[nom+"_mot"][k-1])-1)throw Preuve("mot"); dv t1; Reglages R{ch&&k>=bascule?T[7]:T[4],T[5],marge,margey}; maillon(m,N,k==1?dc:z,t,M,t1,R,b,true); N=M;t=t1; }
    cout<<"  arrivee en "<<(ch?"K":"A")<<" : etirees >= "<<t[0]<<" "<<t[1]<<" ; contractees <= "<<t[2]<<" "<<t[3]<<" ; pires d1 d2 "<<b.d1<<" "<<b.d2<<endl; if(!(t[0]>t[2]&&t[1]>t[3]))throw Preuve("pas de taille commune a l'arrivee"); }
  cout<<"PROUVE ; "<<m.vols<<" vols, distances > "<<m.dmin<<endl; return 0;
 }catch(exception&e){cout<<"ECHEC : "<<string(e.what()).substr(0,300)<<endl;return 1;} }
