// Preuve d'existence par tir des deux cotes (CAPD, intervalles a bornes long double, 64 bits de mantisse), trois masses egales, energie -1, moment nul.
// Cote A : depart aligne symetrique, corps 1 au milieu, parametres (x1,L1). Cote B : l'etat d'arrivee, aligne symetrique, corps m au milieu (m = 2 ou 3),
// ramene au cas « 1 au milieu » en renumerotant, parametres (x2,L2) ; comme il est symetrique, le remonter dans le temps revient a l'avancer (image miroir).
// Les deux solutions sont comparees quand le corps s est au milieu (section). A cet instant, energie -1 et moment nul font que l'etat est fixe, a une
// isometrie pres, par deux distances et leurs derivees : quatre equations, quatre inconnues, test de Krawczyk.
// usage : preuve_deux x1 L1 nA x2 L2 nB m s   (nA, nB : numero du passage par la section compte sur chaque cote)
#include "ld.h"
#include "regul.h"
#include <array>
static int SE=3;
void section(Node,Node in[],int,Node out[],int,Node[],int){ Node a1=in[0],a2=in[1],b1=in[2],b2=in[3]; if(SE==1) out[0]=a1*b1+a2*b2; else if(SE==2) out[0]=(a1^2)+(a2^2)-(b1^2)-(b2^2); else out[0]=a1*b2-a2*b1; }
void lu(Node,Node in[],int,Node out[],int,Node[],int){ Tout T; base(in,T); out[0]=T.r1;out[1]=T.r2;out[2]=T.r3;out[3]=dr1(T);out[4]=2*dr2(T);out[5]=dr3(T); } // r1,r2,r3 et r1'/4,r2'/4,r3'/4
struct Cote{int sec,n;double x,L;};
// mot et absence de chocs entre le depart et la section
static bool mots(LMap&f,LMap&o,LMap&d,const LVec&pb,const LVec&yc,const LMat&B,const LVec&r0,LInterval rt,int sec,string&mot,double*rmin){
  LSolver s(f,24); LC0HO S(yc,B,r0); LTimeMap tm(s); tm.stopAfterStep(true); int sg[3]; bool bon=true,prem=true; LVec q0=o(LVec(d(pb))); for(int j=0;j<3;j++)sg[j]=q0[j]>0?1:q0[j]<0?-1:0; sg[0]=q0[9]>0?1:-1;
  while(true){ LInterval avant=S.getCurrentTime(); tm(LInterval(rightBound(rt)),S); LInterval h=s.getStep(); const auto&cu=s.getCurve(); int m=64; for(int i=0;i<m;i++){ LInterval th=h*LInterval(i,i+1)/m,tt=avant+th; if(leftBound(tt)>rightBound(rt))break; bool zonefin=rightBound(tt)>=leftBound(rt); LVec q=o(LVec(cu(th)));
      int lettres=0; for(int j=0;j<3;j++){ rmin[j]=fmin(rmin[j],double(q[12+j].leftBound())); if(!(q[12+j]>0)){bon=false;cout<<"distance non minoree"<<endl;} if(q[j]>0||q[j]<0){int z=q[j]>0?1:-1;if(z!=sg[j]){bon=false;cout<<"signe non vu"<<endl;}continue;}
        if(!(q[9+j]>0||q[9+j]<0)){bon=false;cout<<"annulation non simple"<<endl;continue;} if(j==0&&prem&&i==0)continue; if(zonefin&&j==sec-1)continue;
        LVec e=o(LVec(cu(LInterval(rightBound(th))))); if(e[j]>0||e[j]<0){int z=e[j]>0?1:-1;if(z!=sg[j]){mot+=char('1'+j);sg[j]=z;lettres++;}}else{bon=false;cout<<"bord indecis"<<endl;} }
      if(lettres>1){bon=false;cout<<"deux alignements dans le meme morceau : ordre indecis"<<endl;} }
    prem=false; if(tm.completed())break; }
  return bon; }
int main(int c,char**v){ cout.precision(6); double p[4]={atof(v[1]),atof(v[2]),atof(v[4]),atof(v[5])}; int n[2]={atoi(v[3]),atoi(v[6])},m=atoi(v[7]),se=atoi(v[8]);
 // renumerotation du cote B : corps m <-> 1. perm[k] = numero, dans B, du corps k
 int perm[4]={0,1,2,3}; swap(perm[1],perm[m]); int secs[2]={se,perm[se]};
 // distances comparees : r_i et r_j, i,j les deux autres que s (les distances courtes) ; cote B : r_perm
 int i1=se%3+1,i2=i1%3+1; int IA[2]={i1-1,i2-1},IB[2]={perm[i1]-1,perm[i2]-1};
 try{
  DMap df(champ,8,8,0),dd(departE,2,8,0),dl(lu,8,6,0); DOdeSolver ds(df,20); DMatrix DG(4,4); DVector G(4);
  for(int it=0;it<12;it++){ for(int k=0;k<2;k++){ SE=secs[k]; DNonlinearSection sec(section,8,0); DPoincareMap pm(ds,sec); DVector q(2);q[0]=p[2*k];q[1]=p[2*k+1]; DMatrix Di(8,2); DVector z=dd(q,Di),P(8); DMatrix DP=DMatrix::Identity(8); for(int i=0;i<n[k];i++){DMatrix mon(8,8);double r=0;P=pm(z,mon,r);DP=pm.computeDP(P,mon,r)*DP;z=P;} DMatrix Dg(6,8); DVector g=dl(P,Dg); DMatrix D=Dg*DP*Di; const int*I=k?IB:IA; double sg=k?-1:1; 
      for(int e=0;e<2;e++){ G[e]=(k?G[e]:0)+sg*g[I[e]]; G[2+e]=(k?G[2+e]:0)+g[3+I[e]]; for(int j=0;j<2;j++){DG[e][2*k+j]=sg*D[I[e]][j];DG[2+e][2*k+j]=D[3+I[e]][j];} } }
    DVector del=capd::matrixAlgorithms::gauss(DG,G); double mx=0; for(int i=0;i<4;i++){p[i]-=del[i];mx=fmax(mx,fabs(del[i]));} cout<<"newton "<<it<<" ecart "<<G<<" correction "<<mx<<endl; if(mx<3e-15)break; }
  cout.precision(17); cout<<"approche x1="<<p[0]<<" L1="<<p[1]<<" x2="<<p[2]<<" L2="<<p[3]<<endl; cout.precision(5);
  DMatrix Cd=capd::matrixAlgorithms::inverseMatrix(DG); LMat C(4,4); for(int i=0;i<4;i++)for(int j=0;j<4;j++)C[i][j]=LInterval((long double)Cd[i][j]);
  // ---- partie rigoureuse : image du centre, puis boite adaptee (agrandie jusqu'a ce que l'image de Krawczyk tienne strictement dedans)
  LMap f(champ,8,8,0),o(obs,8,15,0),d(departE,2,8,0),l(lu,8,6,0); LVec G0(4),yk[2]; long double P0[4]; for(int i=0;i<4;i++)P0[i]=p[i];
  for(int it=0;it<5;it++){ for(int i=0;i<4;i++)G0[i]=LInterval(0.L);
  for(int k=0;k<2;k++){ SE=secs[k]; LSection sec(section,8,0); LSolver s(f,24); LPoincare pm(s,sec); LVec q0(2);q0[0]=LInterval(P0[2*k]);q0[1]=LInterval(P0[2*k+1]); LVec y0=d(q0); yk[k]=y0; const int*I=k?IB:IA; LInterval sg(k?-1.L:1.L); LC0HOTri S(y0); LInterval r; LVec g=l(LVec(pm(S,r,n[k]))); for(int e=0;e<2;e++){G0[e]+=sg*g[I[e]];G0[2+e]+=g[3+I[e]];} }
   if(it<4){LVec mG(4);for(int i=0;i<4;i++)mG[i]=LInterval(G0[i].mid().leftBound());LVec de=C*mG;for(int i=0;i<4;i++)P0[i]-=(long double)de[i].mid().leftBound();} }
  printf("centre certifie x1=%.20Lg L1=%.20Lg x2=%.20Lg L2=%.20Lg\n",P0[0],P0[1],P0[2],P0[3]); fflush(stdout);
  LVec CG=C*G0,bo(4); for(int i=0;i<4;i++)bo[i]=LInterval(-1.L,1.L)*LInterval(1.5L*(long double)rightBound(abs(CG[i]))); cout<<"ecart au centre "<<G0<<endl;
  bool ok=true,kr=false; string mt[2]; double rm[2][3]; 
  for(int tour=0;tour<8&&!kr;tour++){ LMat DGb(4,4); ok=true; LVec ycs[2],r0s[2]; LMat Bs[2]; LInterval rts[2];
   for(int k=0;k<2;k++){ SE=secs[k]; LSection sec(section,8,0); LSolver s(f,24); LPoincare pm(s,sec); LVec q0(2),b(2);q0[0]=LInterval(P0[2*k]);q0[1]=LInterval(P0[2*k+1]);b[0]=bo[2*k];b[1]=bo[2*k+1]; LVec pb=q0+b; const int*I=k?IB:IA; LInterval sg(k?-1.L:1.L);
    LMat Di(8,2); d(pb,Di); LMat B(8,8); LVec r0(8); for(int i=0;i<8;i++){B[i][0]=Di[i][0].mid();B[i][1]=Di[i][1].mid();for(int j=2;j<8;j++)B[i][j]=LInterval(0.L);} int idx[6]={1,2,3,4,6,7};for(int j=0;j<6;j++)B[idx[j]][j+2]=LInterval(1.L); r0[0]=b[0];r0[1]=b[1]; LVec yc=yk[k]+(Di-LMat(midMatrix(Di)))*b;
    LC1HO S1(yc,B,r0); LMat mon(8,8); LInterval rt; LVec P=pm(S1,mon,rt,n[k]); LMat DP=pm.computeDP(P,mon,rt); LMat Dg(6,8); l(P,Dg); LMat D=Dg*DP*Di; for(int e=0;e<2;e++)for(int j=0;j<2;j++){DGb[e][2*k+j]=sg*D[I[e]][j];DGb[2+e][2*k+j]=D[3+I[e]][j];} ycs[k]=yc;r0s[k]=r0;Bs[k]=B;rts[k]=rt; }
   LMat R=LMat::Identity(4)-C*DGb; LVec K=-CG+R*bo; kr=subsetInterior(K,bo); double nr=0; for(int i=0;i<4;i++){double z=0;for(int j=0;j<4;j++)z+=rightBound(abs(R[i][j]))*(rightBound(bo[j])/rightBound(bo[i]));nr=fmax(nr,z);} cout<<"boite  "<<bo<<endl<<"image  "<<K<<"  norme ponderee de I - C DG <= "<<nr<<endl;
   if(kr) for(int k=0;k<2;k++){ LVec q0(2),b(2);q0[0]=LInterval(P0[2*k]);q0[1]=LInterval(P0[2*k+1]);b[0]=bo[2*k];b[1]=bo[2*k+1]; for(int j=0;j<3;j++)rm[k][j]=1e9; bool b2=mots(f,o,d,q0+b,ycs[k],Bs[k],r0s[k],rts[k],secs[k],mt[k],rm[k]); ok=ok&&b2; cout<<"cote "<<(k?"B":"A")<<" : mot "<<(mt[k].empty()?"(vide)":mt[k])<<" puis section "<<secs[k]<<(b2?", annulations simples certifiees, aucun choc":", NON CERTIFIE")<<", distances > "<<rm[k][0]<<" "<<rm[k][1]<<" "<<rm[k][2]<<endl; }
   else for(int i=0;i<4;i++)bo[i]=LInterval(-1.L,1.L)*LInterval(1.3L*(long double)rightBound(abs(K[i]))); }
  // mot complet de la demi-periode : A, section, B renverse et renumerote
  string w=mt[0]+char('0'+se); int inv[4]; for(int k=1;k<4;k++)inv[perm[k]]=k; for(int i=(int)mt[1].size()-1;i>=0;i--)w+=char('0'+inv[mt[1][i]-'0']); cout<<"demi-periode : 1 | "<<w<<" | "<<m<<endl; string u="1"+w+char('0'+m)+string(w.rbegin(),w.rend()); cout<<"periode : "<<u; while(true){ string z; for(char ch:u){ if(!z.empty()&&z.back()==ch) z.pop_back(); else z+=ch; } while(z.size()>1&&z.front()==z.back())z=z.substr(1,z.size()-2); if(z==u)break; u=z; } cout<<" ; apres effacement des doublons : "<<u<<endl;
  cout<<(ok&&kr?"PROUVE":"ECHEC")<<endl;
 }catch(exception&e){cout<<"exception "<<e.what()<<endl;}
}
