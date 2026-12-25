// petites chutes libres periodiques : depart au repos, arrivee a un etat symetrique apres N alignements.
// type E : N-ieme alignement a vitesses perpendiculaires (k=2N-1) ; type M : triangle isocele symetrique, juste apres le N-ieme alignement (k=2N).
#include "base_nr.h"
#include <map>
static bool repos(R p,R q,E6&z){R g=1-1/p;if(!(p>1)||!(q>0)||!(q<1))return false;R r13=1/(g*q),r23=1/(g*(1-q)),A1=(p+r13-r23)/2,A2=(p+r23-r13)/2,A3=(r13+r23-p)/2;if(!(A1>0&&A2>0&&A3>0))return false;z={std::sqrt(A1),std::sqrt(A2),std::sqrt(A3),0,0,0};return true;}
static E6 ev(const Se&S,R x){E6 y;for(int p=0;p<3;p++){y[p]=ho(S.a[p],x);y[3+p]=ho(S.b[p],x);}return y;}
struct Evt{int N,ty;R f,g,dm;E6 z;std::string m;};   // ty : 0..2 = isocele de sommet ty ; 3 = alignement
static void suit(R u,R v,int Nm,std::vector<Evt>&o,R lim=1e-4){o.clear();E6 z;if(!repos(u,v,z))return;Se S;int n=0;R dmin=1e9;std::string mot;for(int np=0;np<20000;np++){tay(z,S);R mx=0;for(int p=0;p<3;p++)mx=std::max(mx,std::max(std::fabs(S.a[p][P]),std::fabs(S.b[p][P])));R h=std::pow(1e-16/(mx+1e-300),1./P);
    R x0=0;const int Q=6;E6 e0=z;for(int e=1;e<=Q;e++){R x1=h*e/Q;E6 e1=ev(S,x1);struct X{R x;int k;};std::vector<X> E;for(int k=0;k<6;k++){auto fu=[&](const E6&q){if(k<3)return q[k];int c=k-3,i=(c+1)%3,j=(c+2)%3;return q[i]*q[i]-q[j]*q[j];};R f0=fu(e0),f1=fu(e1);if(np==0&&e==1&&k<3)continue;if(f0!=0&&(f0>0)!=(f1>0)){R lo=x0,hi=x1;for(int i=0;i<55;i++){R m=(lo+hi)/2;if((fu(ev(S,m))>0)==(f0>0))lo=m;else hi=m;}E.push_back({(lo+hi)/2,k});}}
      std::sort(E.begin(),E.end(),[](const X&a,const X&b){return a.x<b.x;});for(auto&q:E){E6 x=ev(S,q.x);R s=x[0]*x[0]+x[1]*x[1]+x[2]*x[2];for(int p=0;p<3;p++)dmin=std::min(dmin,s-x[p]*x[p]);if(q.k<3){n++;mot+=char('1'+q.k);if(n>Nm)return;int i=(q.k+1)%3,j=(q.k+2)%3;o.push_back({n,3,x[3+i],x[3+j],dmin,x,mot});}else{int c=q.k-3,i=(c+1)%3,j=(c+2)%3;o.push_back({n,c,x[3+c],x[i]*x[j]>0?x[3+i]+x[3+j]:x[3+i]-x[3+j],dmin,x,mot});}}
      x0=x1;e0=e1;}
    z=ev(S,h);R s=z[0]*z[0]+z[1]*z[1]+z[2]*z[2];for(int p=0;p<3;p++)dmin=std::min(dmin,s-z[p]*z[p]);if(dmin<lim)return;}}
// indice de l'evenement (N, ty, numero parmi les memes)
static int cherche(const std::vector<Evt>&o,int N,int ty,int r){for(size_t i=0;i<o.size();i++)if(o[i].N==N&&o[i].ty==ty&&r--==0)return i;return -1;}
static bool resi(R u,R v,int N,int ty,int r,R&f,R&g,Evt*q=0){std::vector<Evt> o;suit(u,v,N,o);int i=cherche(o,N,ty,r);if(i<0)return false;f=o[i].f;g=o[i].g;if(q)*q=o[i];return true;}
static bool newt(R&u,R&v,int N,int ty,int r){R f,g;if(!resi(u,v,N,ty,r,f,g))return false;for(int it=0;it<25;it++){R n0=std::hypot(f,g);if(n0<1e-11)return true;R e=1e-6,f1,g1,f2,g2,f3,g3,f4,g4;if(!resi(u+e,v,N,ty,r,f1,g1)||!resi(u-e,v,N,ty,r,f2,g2)||!resi(u,v+e,N,ty,r,f3,g3)||!resi(u,v-e,N,ty,r,f4,g4))return false;R A=(f1-f2)/(2*e),B=(f3-f4)/(2*e),C=(g1-g2)/(2*e),D=(g3-g4)/(2*e),d=A*D-B*C,x=-(D*f-B*g)/d,y=-(A*g-C*f)/d,la=1;bool ok=false;for(int k=0;k<8;k++,la/=2){R f5,g5;if(resi(u+la*x,v+la*y,N,ty,r,f5,g5)&&std::hypot(f5,g5)<n0){u+=la*x;v+=la*y;f=f5;g=g5;ok=true;break;}}if(!ok)return n0<1e-8;}return false;}
int main(int nc,char**a){int nu=atoi(a[1]),nv=atoi(a[2]),N0=atoi(a[3]),Nm=atoi(a[4]);R u0=1.02,u1=3.0,v0=.005,v1=.5;std::vector<std::vector<Evt>> pr(nv+1),cu(nv+1);struct Sol{int k;R u,v,d;std::string m;int ty;};std::vector<Sol> SO;
  auto U=[&](int i){return u0+(u1-u0)*i/nu;};auto V=[&](int j){return v0+(v1-v0)*j/nv;};
  for(int i=0;i<=nu;i++){for(int j=0;j<=nv;j++){R u=U(i),v=V(j),g=1-1/u;cu[j].clear();if(1/(g*(1-v))<u*(1-1e-9))continue;suit(u,v,Nm,cu[j]);}
    if(i>0)for(int j=0;j<nv;j++){const std::vector<Evt>*q[4]={&pr[j],&cu[j],&pr[j+1],&cu[j+1]};if(q[0]->empty()||q[1]->empty()||q[2]->empty()||q[3]->empty())continue;std::map<std::pair<int,int>,int> vu;for(auto&e:*q[0])if(e.N>=N0){int r=vu[{e.N,e.ty}]++;const Evt*w[4];w[0]=&e;bool ok=true;for(int c=1;c<4&&ok;c++){int ix=cherche(*q[c],e.N,e.ty,r);if(ix<0||(*q[c])[ix].m!=e.m)ok=false;else w[c]=&(*q[c])[ix];}if(!ok)continue;
        // zero possible dans la cellule ? (triangles)
        bool z=false;static const int T[2][3]={{0,1,2},{3,1,2}};for(auto&t:T){R f0=w[t[0]]->f,g0=w[t[0]]->g,f1=w[t[1]]->f-f0,g1=w[t[1]]->g-g0,f2=w[t[2]]->f-f0,g2=w[t[2]]->g-g0,d=f1*g2-f2*g1;if(d==0)continue;R x=(-f0*g2+f2*g0)/d,y=(-f1*g0+f0*g1)/d;if(x>-.5&&y>-.5&&x+y<1.5)z=true;}if(!z)continue;
        R u=(U(i)+U(i-1))/2,v=(V(j)+V(j+1))/2;if(!newt(u,v,e.N,e.ty,r))continue;Evt s;R f,g;if(!resi(u,v,e.N,e.ty,r,f,g,&s))continue;int k=e.ty==3?2*e.N-1:2*e.N;bool nv_=true;for(auto&t:SO)if(t.k==k&&std::fabs(t.u-u)+std::fabs(t.v-v)<1e-6)nv_=false;if(nv_)SO.push_back({k,u,v,s.dm,s.m,e.ty});}}
    std::swap(pr,cu);}
  std::sort(SO.begin(),SO.end(),[](const Sol&a,const Sol&b){return a.k!=b.k?a.k<b.k:a.d>b.d;});int nk=0,pk=-1;for(auto&s:SO){if(s.k!=pk){pk=s.k;nk=0;}if(nk++<4)printf("k=%d type %s%d u=%.13f v=%.13f dmin %.5f mot %s\n",s.k,s.ty==3?"E":"M",s.ty==3?0:s.ty+1,s.u,s.v,s.d,s.m.c_str());}}
