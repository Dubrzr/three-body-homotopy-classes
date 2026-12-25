# Zone lointaine pour la fenetre a deux variables, nombres PAIRS d'alignements : g = e.f au lieu de w = e x f. Arithmetique d'intervalles (mpmath).
# Usage : python3 lointain2g.py sortieP.txt 25 nombre_d_alignements_avant_t0
import sys
from fractions import Fraction as F
from mpmath import iv, mpf
iv.dps=40
def Q(a,b=1):
    if isinstance(a,F): return iv.mpf(a.numerator)/iv.mpf(a.denominator)
    if isinstance(a,str): x=F(a); return iv.mpf(x.numerator)/iv.mpf(x.denominator)
    if isinstance(a,int): return iv.mpf(a)/iv.mpf(b)
    return a
def rs(x): x=Q(x); assert x.a>=0; return iv.sqrt(x)
def mx(x,y): return y if y.b>=x.b and y.a>=x.a else x if x.b>=y.b and x.a>=y.a else iv.mpf([max(x.a,y.a),max(x.b,y.b)])
def ab(x): return iv.mpf([max(mpf(0),max(x.a,-x.b)),max(abs(x.a),abs(x.b))])
def sup(a,b): return a.a>b.b
def inf(a,b): return a.b<b.a
def hexq(s):
    neg=s.startswith('-'); s=s.lstrip('+-'); s=s[2:]; m,e=s.split('p'); a,b=(m.split('.')+[''])[:2]; v=F(int(a+b,16),16**len(b)); e=int(e); v=v*2**e if e>=0 else v/2**(-e); return -v if neg else v
f=open(sys.argv[1]); R1=Q(sys.argv[2]) if len(sys.argv)>2 else Q(25)
d,w_,nm=map(int,f.readline().split()); P={}
for n in ('h','w','c','g','R','Rp'):
    l=f.readline().split(); assert l[0]==n; e=hexq(l[1]); co={}
    for _ in range(nm):
        a=f.readline().split(); co[tuple(map(int,a[:2]))]=hexq(a[2])
    P[n]=(co,e)
def borne(n,face=None,sg=1):
    # encadrement sur la fenetre, ou sur une face (variable, signe) ; sg=-1 : de l'oppose
    co,e=P[n]; acc={}
    for k,v in co.items():
        if face:
            i,s=face; v=v*(s**k[i]); k=tuple(0 if j==i else k[j] for j in range(2))
        acc[k]=acc.get(k,0)+sg*v
    c0=acc.get((0,0),F(0)); lo=hi=c0; r=e
    for k,v in acc.items():
        if k==(0,0): continue
        if all(x%2==0 for x in k): lo+=min(v,0); hi+=max(v,0)
        else: r+=abs(v)
    return Q(F(lo-r)),Q(F(hi+r))
fl=lambda x:float(x.mid) if hasattr(x,'mid') else float(x)
h=borne('h'); w=borne('w'); g=borne('g'); Rr=borne('R'); Rp=borne('Rp'); c=borne('c'); sc=1
if inf(c[1],Q(0)): c=borne('c',None,-1); sc=-1
print('fenetre : h [%.6f, %.6f] w [%.5f, %.5f] |c| [%.5f, %.5f] g [%.5f, %.5f] R [%.4f, %.4f] R\' [%.4f, %.4f]'%tuple(map(fl,h+w+c+g+Rr+Rp)))
assert sup(Rr[0],R1) and sup(Rp[0],Q(0))
wp=borne('g',(0,1)); wm=borne('g',(0,-1)); hp=borne('h',(1,1)); hm=borne('h',(1,-1))
print('faces : g(y1=1) >= %.6f ; g(y1=-1) <= %.6f ; h(y2=1) >= %.6f ; h(y2=-1) <= %.6f'%tuple(map(fl,(wp[0],wm[1],hp[0],hm[1]))))
def lemme(plo,phi,X=Q(7,10),CM=Q(105,100)):
    eh=Q(1,1000); ec=Q(1,100)
    for it in range(6):
        rho=R1-X/2; k=R1/rho; WM=X*X/(2*rho**3)
        him=2-Q(4,3)*(mx(Q(0),-plo)+eh)-2*WM; hip=2+Q(4,3)*(mx(Q(0),phi)+eh)+2*WM; amax=1/him; amin=1/hip
        cmin=c[0]-ec; cmax=c[1]+ec; assert sup(cmin,Q(0)) and inf(cmax,CM)
        eM=rs(1-cmin**2/(2*amax)); em=rs(mx(Q(0),1-cmax**2/(2*amin))); rM=amax*(1+eM); assert inf(rM,X),(fl(rM),fl(X))
        s3=rs(3); a32=amax*rs(2*amax); rc=Q(3,4)*s3*a32; vr2=rs(Q(27,8)*amax**3)
        Co=Q(3,4)*cmax; KQ=Q(9,4)*rM**2*k**4; Ke=rc*k**3+Q(3,4)*vr2*k**5; Kc=Q(3,2)*rM**2*k**5
        N=40; A=Q(0)
        for i in range(N):
            u=plo+(phi-plo)*i/N; v=plo+(phi-plo)*(i+1)/N; et=mx(Q(0),-u)+eh; lam=Q(2,3)*et; b=2*Co**2/R1+lam*Co**2+KQ*(1/R1**2+lam/R1); V=rs(mx(Q(0),6/R1+2*v+2*eh)); A=mx(A,2*V*(1/R1+lam)/(9-b))
        V=rs(6/R1+2*phi+2*eh); J2=2*V/(3-Co**2/R1-KQ/R1**2)
        ec2=Kc*A; ee=Ke*A; eh2=KQ*(2/(3*R1**3)+Co*A/R1**2); fM=rs(1+2*(mx(Q(0),phi)+eh)*Co**2/9)
        ef=Q(1,3)*(KQ*Co*A/R1+Q(9,8)*rM**2*k**5*(1/R1**2+Co*A/R1)); ew=ee*fM+eM*ef+ee*ef
        assert inf(eh2,eh) and inf(ec2,ec); eh,ec=eh2*Q(1001,1000),ec2*Q(1001,1000)
    return dict(A=A,ec=ec,ee=ee,eh=eh,ef=ef,ew=ew,rM=rM,eM=eM,em=em,J2=J2,V=V,cmin=cmin,cmax=cmax,amax=amax,amin=amin,KQ=KQ,Co=Co,rmin=amin*(1-eM))
L=lemme(h[0],h[1]); print('lemme : A<=%.6f ec<=%.6f ee<=%.6f ef<=%.6f eh<=%.3e ew<=%.6f ; %.4f <= r <= %.4f ; %.4f <= e <= %.4f'%tuple(fl(L[k]) for k in ('A','ec','ee','ef','eh','ew','rmin','rM','em','eM')))
ok1=sup(wp[0],L['ew']) and sup(-wm[1],L['ew']) or sup(-wp[1],L['ew']) and sup(wm[0],L['ew'])
print('CONDITION 1 : |g| sur les faces y1=+-1 (%.6f ; %.6f) > eg = %.6f : %s'%(fl(wp[0]),fl(-wm[1]),fl(L['ew']),'OUI' if ok1 else 'NON'))
print('CONDITION 2 : h(y2=1) = %.6f > 2 eh = %.3e : %s ; h(y2=-1) < -2 eh : %s'%(fl(hp[0]),fl(2*L['eh']),'OUI' if sup(hp[0],2*L['eh']) else 'NON','OUI' if sup(-hm[1],2*L['eh']) else 'NON'))
# ---- montee jusqu'au sommet, sur la face y2=-1 : -h >= pinf pendant toute l'excursion
pinf=-hm[1]-L['eh']; print('sur la face y2=-1, h <= %.6f pendant toute l\'excursion'%fl(-pinf))
# d/dt (R R') = 2 h + 3/R + F.eta, integre de t0 (R0, R0') a ta (R'=0) : 2 pinf T <= R0 R0' + 3 int dt/R + KQ A, et int dt/R <= racine(J T), J = int dt/R^2 <= R0'/(3 - Co^2/R1 - KQ/R1^2)
R0m=borne('R',(1,-1)); V0m=borne('Rp',(1,-1)); J=V0m[1]/(3-L['Co']**2/R1-L['KQ']/R1**2)
b=3*rs(J); q=L['KQ']*L['A']+R0m[1]*V0m[1]; rT=(b+rs(b*b+8*pinf*q))/(4*pinf); T=rT*rT; print('duree de la montee au plus %.2f'%fl(T))
q=(1-L['ec']/c[0])**3/(1+L['ee']/(1-L['eM']))**2; pi=Q(355,113)-Q(1,10**6); am=L['amin']; tour=q*(pi/2)*(2*am)*rs(2*am)
# l'angle chi est compte par rapport a la direction du corps lointain, qui tourne au total de moins de (3/4) c J : au plus un alignement de plus
tourne=Q(3,4)*L['cmax']*J; assert inf(tourne,Q(1)); nd=2*(T/tour+1)+1
print('un tour de la binaire dure au moins %.5f ; de t0 au sommet, au plus %.2f alignements'%(fl(tour),fl(nd)))
if len(sys.argv)>3: n0=int(sys.argv[3]); import math; print('avec %d alignements avant t0 : tout N >= %d est atteint'%(n0,n0+math.floor(float(nd.b))+1))
