# Zone lointaine pour la fenetre de la chute libre : constantes du lemme et verification finale, en arithmetique rationnelle exacte (racines arrondies du bon cote).
# Usage : python3 lointain.py sortie.txt [R1]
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
ri=rs
def mx(x,y): return y if y.b>=x.b and y.a>=x.a else x if x.b>=y.b and x.a>=y.a else iv.mpf([max(x.a,y.a),max(x.b,y.b)])
def ab(x): return iv.mpf([max(mpf(0),max(x.a,-x.b)),max(abs(x.a),abs(x.b))])
def sup(a,b): return a.a>b.b       # a>b certifie
def inf(a,b): return a.b<b.a
def hexq(s):
    neg=s.startswith('-'); s=s.lstrip('+-'); s=s[2:]; m,e=s.split('p'); a,b=(m.split('.')+[''])[:2]; v=F(int(a+b,16),16**len(b)); e=int(e); v=v*2**e if e>=0 else v/2**(-e); return -v if neg else v
f=open(sys.argv[1]); R1=Q(sys.argv[2]) if len(sys.argv)>2 else Q(25)
d,w,nm=map(int,f.readline().split()); P={}
for n in ('p','U','s','c','w','R','Rp'):
    e=hexq(f.readline().strip()); co={}
    for _ in range(nm):
        a=f.readline().split(); co[tuple(map(int,a[:4]))]=hexq(a[4])
    P[n]=(co,e)
def borne(n,face=None,sg=0):
    # encadrement sur la fenetre ; face=(variable,signe) : on fixe y_variable = signe
    co,e=P[n]; acc={}
    for k,v in co.items():
        if face:
            i,s=face; v=v*(s**k[i]); k=tuple(0 if j==i else k[j] for j in range(4))
        acc[k]=acc.get(k,0)+v
    c0=acc.get((0,0,0,0),F(0)); r=e
    for k,v in acc.items():
        if k==(0,0,0,0): continue
        if all(x%2==0 for x in k): r+=abs(v)     # (on pourrait faire mieux ; inutile)
        else: r+=abs(v)
    return Q(F(c0-r)),Q(F(c0+r))
fl=lambda x:float(x.mid) if hasattr(x,'mid') else float(x)
c=borne('c'); p=borne('p'); U=borne('U'); s=borne('s'); ww=borne('w'); Rr=borne('R'); Rp=borne('Rp')
print('sur la fenetre : p [%.6f, %.6f] c [%.5f, %.5f] U [%.5f, %.5f] s [%.5f, %.5f] w [%.4f, %.4f] R [%.4f, %.4f] R\' [%.4f, %.4f]'%tuple(map(fl,p+c+U+s+ww+Rr+Rp)))
assert sup(Rr[0],R1) and sup(Rp[0],Q(0))
Up=borne('U',(0,1)); Um=borne('U',(0,-1))
if inf(Up[1],Q(0)): Up,Um=Um,Up; print('(orientation : U a le signe oppose a y1)')
pp=borne('p',(2,1)); pm=borne('p',(2,-1))
print('faces : U(y1=1) >= %.6f ; U(y1=-1) <= %.6f ; p(y3=1) >= %.6f ; p(y3=-1) <= %.6f'%tuple(map(fl,(Up[0],Um[1],pp[0],pm[1]))))
KAP=Q('1.142061')   # fenetre de la chute libre
# ---- lemme : hypothese r<=X, |c|<=CM le long de l'excursion, verifiee ensuite avec marge
def lemme(plo,phi,X=Q(81,100),CM=Q(1)):
    eh=Q(1,1000); ec=Q(1,100)                         # valeurs de depart, remplacees par point fixe
    for it in range(6):
        rho=R1-X/2; k=R1/rho; WM=X*X/(2*rho**3); hM=mx(ab(plo),ab(phi))+eh
        # energie de la binaire : hi = -2 -(4/3) ho - 2 W ; a = -1/hi
        him=2-Q(4,3)*(mx(Q(0),-plo)+eh)-2*WM; hip=2+Q(4,3)*(mx(Q(0),phi)+eh)+2*WM; amax=1/him; amin=1/hip
        cmin=c[0]-ec; cmax=c[1]+ec; assert sup(cmin,Q(0)) and inf(cmax,CM)
        eM=rs(1-cmin**2/(2*amax)); rM=amax*(1+eM); assert inf(rM,X),(fl(rM),fl(X))
        s3=rs(3)   # max de (1+e) sqrt(1-e^2) = 3 sqrt3/4
        a32=amax*rs(2*amax); rc=Q(3,4)*s3*a32              # r|c| <= a sqrt(2a) (3 sqrt3/4)
        vr2=rs(Q(27,8)*amax**3)                            # |v| r^2 <= sqrt(27 a^3/8)
        Co=Q(3,4)*cmax; KQ=Q(9,4)*rM**2*k**4
        Ke=rc*k**3+Q(3,4)*vr2*k**5; Kc=Q(3,2)*rM**2*k**5
        def Abis(p):   # borne de A=int dt/R^3 sur toute l'excursion, energie exterieure p a eh pres
            et=mx(Q(0),-p)+eh; lam=Q(2,3)*et; b=2*Co**2/R1+lam*Co**2+KQ*(1/R1**2+lam/R1); V=rs(mx(Q(0),6/R1+2*p+2*eh)); return 2*V*(1/R1+lam)/(9-b),V
        N=40; A=Q(0)
        for i in range(N):     # sup sur [plo,phi] : V croissant en p, lam decroissant
            u=plo+(phi-plo)*i/N; v=plo+(phi-plo)*(i+1)/N; et=mx(Q(0),-u)+eh; lam=Q(2,3)*et; b=2*Co**2/R1+lam*Co**2+KQ*(1/R1**2+lam/R1); V=rs(mx(Q(0),6/R1+2*v+2*eh)); A=mx(A,2*V*(1/R1+lam)/(9-b))
        V=rs(6/R1+2*phi+2*eh); J2=2*V/(3-Co**2/R1-KQ/R1**2)
        ec2=Kc*A; ee=Ke*A; eh2=KQ*(2/(3*R1**3)+Co*A/R1**2); fM=rs(1+2*(mx(Q(0),phi)+eh)*Co**2/9)
        ef=Q(1,3)*(KQ*Co*A/R1+Q(9,8)*rM**2*k**5*(1/R1**2+Co*A/R1)); ew=ee*fM+eM*ef+ee*ef; eU=ec2/2+ew/(2*KAP)
        assert inf(eh2,eh) and inf(ec2,ec); eh,ec=eh2*Q(1001,1000),ec2*Q(1001,1000)
    return dict(A=A,ec=ec,ee=ee,eh=eh,ef=ef,ew=ew,eU=eU,rM=rM,eM=eM,J2=J2,V=V,cmin=cmin,cmax=cmax,amax=amax,amin=amin,KQ=KQ,Co=Co,rmin=amin*(1-eM))
L=lemme(p[0],p[1]); print('lemme : A<=%.6f ec<=%.6f ee<=%.6f ef<=%.6f eh<=%.3e eU<=%.6f ; r <= %.4f e <= %.4f ; r >= %.4f'%tuple(fl(L[k]) for k in ('A','ec','ee','ef','eh','eU','rM','eM','rmin')))
sM=mx(ab(s[0]),ab(s[1])); besoin=sM+2*L['eU']; print('CONDITION 1 : min |U| sur les faces %.6f > max|s| + 2 eU = %.6f + %.6f = %.6f : %s'%(min(fl(Up[0]),-fl(Um[1])),fl(sM),fl(2*L['eU']),fl(besoin),'OUI' if sup(Up[0],besoin) and sup(-Um[1],besoin) else 'NON'))
eh=L['eh']; kp=eh*Q(3,2); print('CONDITION 2 : p(y3=1) > 3 eh = %.3e : %s'%(fl(3*eh),'OUI' if sup(pp[0],3*eh) else 'NON'))
km=-pm[1]-Q(3,2)*eh; pinf=km-eh; print('energie exterieure des excursions trop courtes <= %.6f'%fl(-pinf))
# duree maximale quand ho <= -pinf : 2 pinf T <= 3 sqrt(J2 T) + KQ A + 2 R1 V  (d/dt (R R') = 2 ho + 3/R + R q)
b=3*rs(L['J2']); g=L['KQ']*L['A']+2*R1*L['V']; rT=(b+rs(b*b+8*pinf*g))/(4*pinf); T=rT*rT; print('duree au plus %.1f'%fl(T))
# temps minimal d'un tour de la binaire
cm=c[0]; q=(1-L['ec']/cm)**3/(1+L['ee']/(1-L['eM']))**2; pi=Q(355,113)-Q(1,10**6); am=L['amin']; tour=q*(pi/2)*(2*am)*ri(2*am); print('un tour dure au moins %.5f'%fl(tour)); nd=2*(T/tour+1)+2; print('demi-tours au plus %.0f par excursion'%fl(nd))
