# Itineraires : constantes de la zone lointaine pour les huit fenetres, puis toutes les conditions de recollement, en arithmetique rationnelle exacte et d'intervalles.
# Usage : python3 lointain.py dossier   (fichiers sortie1.txt ... sortie8.txt)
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
def mx(x,y): return iv.mpf([max(x.a,y.a),max(x.b,y.b)])
def ab(x): return iv.mpf([max(mpf(0),max(x.a,-x.b)),max(abs(x.a),abs(x.b))])
def sup(a,b): return a.a>b.b       # a>b certifie
def inf(a,b): return a.b<b.a
fl=lambda x:float(x.mid) if hasattr(x,'mid') else float(x)
def hexq(s):
    neg=s.startswith('-'); s=s.lstrip('+-')[2:]; m,e=s.split('p'); a,b=(m.split('.')+[''])[:2]; v=F(int(a+b,16),16**len(b)); e=int(e); v=v*2**e if e>=0 else v/2**(-e); return -v if neg else v
D=sys.argv[1] if len(sys.argv)>1 else '.'
RAY={1:30,2:30,3:30,4:30,6:25,8:30,5:25,7:25}; ETI={1:'s(s|s)s',2:'s(s|s)d',3:'d(s|s)s',4:'d(s|s)d',5:'s(s|d)s',6:'s(d|s)s',7:'d(s|d)s',8:'s(d|s)d'}
class Fen: pass
def lis(n):
    w=Fen(); f=open('%s/sortie%d.txt'%(D,n)); t=f.readline().split(); nm=int(t[2]); w.k=int(t[3]); w.mot=t[4]; w.P={}; w.n=n; w.R1=Q(RAY[n])
    for x in ('p','c','w','g','R','Rp'):
        e=hexq(f.readline().strip()); co={}
        for _ in range(nm): a=f.readline().split(); co[tuple(map(int,a[:4]))]=hexq(a[4])
        w.P[x]=(co,e)
    return w
import numpy as np
NSUB=8
def borne(w,form,face=None):
    """encadrement de la forme lineaire {nom:coef} sur la fenetre ; face=(variable,signe).
    Le pave est decoupe en (y1,y2), le polynome recentre sur chaque morceau, puis borne par la somme des valeurs absolues des coefficients.
    Calcul en doubles ; l'arrondi est couvert par une marge de 1e-9 (coefficients <= 60, moins de 1e5 operations par coefficient, soit < 1e-9)."""
    d=1+max(max(k) for k in w.P['c'][0]); T=np.zeros((d,d,d,d)); e=0.
    for x,a in form.items():
        co,ex=w.P[x]; e+=abs(float(a))*float(ex)*(1+1e-12)
        for k,v in co.items(): T[k]+=float(a)*float(v)
    lo,hi=np.inf,-np.inf; n=NSUB; h=1./n; cen=-1+h*(2*np.arange(n)+1)
    from math import comb
    def rec(c,h): return np.array([[comb(j,i)*c**(j-i)*h**i if j>=i else 0. for j in range(d)] for i in range(d)])   # y = c + h t
    fx=lambda s:np.array([[s**j if i==0 else 0. for j in range(d)] for i in range(d)],float)
    M1=[fx(face[1])] if face and face[0]==0 else [rec(c,h) for c in cen]; M2=[fx(face[1])] if face and face[0]==1 else [rec(c,h) for c in cen]
    if face and face[0]==2: T=np.einsum('ijkl,k->ijl',T,np.array([float(face[1])**j for j in range(d)]))[:,:,None,:]
    if face and face[0]==3: T=np.einsum('ijkl,l->ijk',T,np.array([float(face[1])**j for j in range(d)]))[:,:,:,None]
    for A in M1:
        TA=np.einsum('ai,ijkl->ajkl',A,T)
        for B in M2:
            S=np.einsum('bj,ajkl->abkl',B,TA); c0=S[0,0,0,0]; r=np.abs(S).sum()-abs(c0); lo=min(lo,c0-r); hi=max(hi,c0+r)
    return Q(F(float(lo-e-1e-9))),Q(F(float(hi+e+1e-9)))
U=lambda x:{x:F(1)}
def lemme(w,X,CM):
    R1=w.R1; plo,phi=borne(w,U('p')); c=borne(w,U('c')); eh=Q(1,1000); ec=Q(1,100)
    for it in range(6):
        rho=R1-X/2; k=R1/rho; WM=X*X/(2*rho**3); him=2-Q(4,3)*(mx(Q(0),-plo)+eh)-2*WM; hip=2+Q(4,3)*(mx(Q(0),phi)+eh)+2*WM; amax=1/him; amin=1/hip
        cmin=c[0]-ec; cmax=c[1]+ec; assert sup(cmin,Q(0)) and inf(cmax,CM),(w.n,fl(cmax))
        eM=rs(1-cmin**2/(2*amax)); rM=amax*(1+eM); assert inf(rM,X),(w.n,fl(rM),fl(X))
        s3=rs(3); a32=amax*rs(2*amax); rc=Q(3,4)*s3*a32; vr2=rs(Q(27,8)*amax**3); Co=Q(3,4)*cmax; KQ=Q(9,4)*rM**2*k**4; Ke=rc*k**3+Q(3,4)*vr2*k**5; Kc=Q(3,2)*rM**2*k**5
        N=40; A=Q(0)
        for i in range(N):
            u=plo+(phi-plo)*i/N; v=plo+(phi-plo)*(i+1)/N; et=mx(Q(0),-u)+eh; lam=Q(2,3)*et; b=2*Co**2/R1+lam*Co**2+KQ*(1/R1**2+lam/R1); V=rs(mx(Q(0),6/R1+2*v+2*eh)); A=mx(A,2*V*(1/R1+lam)/(9-b))
        V=rs(6/R1+2*phi+2*eh); J2=2*V/(3-Co**2/R1-KQ/R1**2)
        ec2=Kc*A; ee=Ke*A; eh2=KQ*(2/(3*R1**3)+Co*A/R1**2); fM=rs(1+2*(mx(Q(0),phi)+eh)*Co**2/9); ef=Q(1,3)*(KQ*Co*A/R1+Q(9,8)*rM**2*k**5*(1/R1**2+Co*A/R1)); ew=ee*fM+eM*ef+ee*ef
        assert inf(eh2,eh) and inf(ec2,ec); eh,ec=eh2*Q(1001,1000),ec2*Q(1001,1000)
    w.A,w.ec,w.ee,w.ef,w.eh,w.ew,w.rM,w.eM,w.J2,w.V,w.KQ,w.amin,w.rmin,w.c,w.p=A,ec,ee,ef,eh,ew,rM,eM,J2,V,KQ,amin,amin*(1-eM),c,(plo,phi); w.amax,w.X=amax,X
def moyenne(w):
    """Lemme de moyenne : borne plus fine de la variation de c sur toute l'excursion (point 5 de preuve.md).
    c' = (3/2) r^2 sin(2 phi)/R^3 + reste, |reste| <= 6.3 r^4/R^5 ; r^2 sin(2 phi) = (5/2) a^2 e^2 sin(2 nu) + dPhi/dt - (termes en P) - 2 nu' (...)."""
    R1=w.R1; X=w.X; k=R1/(R1-X/2); a=w.amax; am=w.amin; eM=w.eM; cmax=w.c[1]+w.ec; cmin=w.c[0]-w.ec; em=rs(1-cmax**2/(2*am)); assert sup(em,Q(1,10)),fl(em)
    sm=cmin/rs(2*a); N0=a**3*rs(a/2); s3=rs(3); a32=a*rs(2*a); Ke=Q(3,4)*s3*a32*k**3+Q(3,4)*rs(Q(27,8)*a**3)*k**5; Ka=2*a**2*rs(2*a)*k**3; Co=Q(3,4)*cmax
    U1=N0*((1+eM**2/2)/2+Q(8,3)*eM); U2=N0*((1+eM**2)/2+Q(8,3)*eM); Um=U1+U2
    Ua=Q(7,2)*Um/am; Ue=N0*(eM/2+Q(8,3)+2*eM/sm*((1+eM**2)/4+Q(4,3)*eM)+eM+Q(8,3)); UE=N0*((1+eM**2/2+3*eM)+(1+eM**2+4*eM))
    dE=Ke/em*(1+(1+eM)/sm)+Ka*eM/am+Ke*(1+eM/(2*sm**2)); UP=Ua*Ka+Ue*Ke+UE*dE
    g=borne(w,U('g')); ww=borne(w,U('w')); inc=eM*w.V*Co/3; m=lambda I:mx(ab(I[0]),ab(I[1]))+w.ew+inc
    mm=m(g) if fl(m(g))<fl(m(ww)) else m(ww); S=2*a**2*mm*eM
    w.sec=Q(5,2)*S*w.A; w.osc=4*Um/R1**3+(UP/R1**3+2*Um*(Co/R1**2+Ke/(em*R1**3)))*w.A
    w.ecm=Q(3,2)*(w.sec+w.osc)+Q(63,10)*w.rM**4/R1**2*w.A; w.em,w.UP,w.Um=em,UP,Um
    if fl(w.ecm)>fl(w.ec): w.ecm=w.ec
def court(w,R,Rp):
    """variation de c, g, w entre l'instant ou la fenetre est lue (R <= max R) et le passage en R = R1, juste avant : duree <= (max R - R1)/min R'."""
    R1=w.R1; t=(R[1]-R1)/Rp[0]; X=w.X; k=R1/(R1-X/2); a=w.amax; Co=Q(3,4)*(w.c[1]+w.ec); Kc=Q(3,2)*w.rM**2*k**5; Ke=Q(3,4)*rs(3)*a*rs(2*a)*k**3+Q(3,4)*rs(Q(27,8)*a**3)*k**5
    w.cc=Kc*t/R1**3; ee=Ke*t/R1**3; ef=(w.KQ*Co/R1**4+w.V*Q(3,4)*Kc/R1**3)*t/3; fM=rs(1+2*(mx(Q(0),w.p[1])+w.eh)*Co**2/9); w.cw=ee*fM+w.eM*ef+ee*ef
def tours(w,pinf):
    # nombre maximal de demi-tours de la paire tant que h <= -pinf pendant toute l'excursion
    b=3*rs(w.J2); g=w.KQ*w.A+2*w.R1*w.V; rT=(b+rs(b*b+8*pinf*g))/(4*pinf); T=rT*rT; cm=w.c[0]; q=(1-w.ec/cm)**3/(1+w.ee/(1-w.eM))**2; pi=Q(355,113)-Q(1,10**6); am=w.amin; tour=q*(pi/2)*(2*am)*rs(2*am); return T,tour,2*(T/tour+1)+2
if __name__=='__main__':
    W={n:lis(n) for n in range(1,9)}; ok=True
    for n,w in W.items():
        lemme(w,Q(84,100) if n in (1,2,3,4,6) else Q(75,100),Q(98,100)); g=borne(w,U('g')); ww=borne(w,U('w')); R=borne(w,U('R')); Rp=borne(w,U('Rp')); w.pp=borne(w,U('p'),(2,1)); w.pm=borne(w,U('p'),(2,-1))
        chi=(R[1]-w.R1)/Rp[0]*(w.c[1]+w.ec)*(1/w.rmin**2+Q(3,4)/w.R1**2); w.chi=chi
        print('fenetre %d %s : corps %d, %d alignements ; c [%.4f, %.4f] g [%.4f, %.4f] w [%.4f, %.4f] h [%.6f, %.6f] R [%.2f, %.2f] R\' [%.3f, %.3f]'%((n,ETI[n],w.k,len(w.mot))+tuple(map(fl,w.c+g+ww+w.p+R+Rp))))
        print('    lemme (R1=%g) : A<=%.6f ec<=%.6f ew<=%.6f ef<=%.6f eh<=%.2e ; %.3f<=r<=%.3f ; faces h(y3=1)>=%.6f h(y3=-1)<=%.6f ; angle parcouru avant t0 <= %.1f'%((fl(w.R1),)+tuple(map(fl,(w.A,w.ec,w.ew,w.ef,w.eh,w.rmin,w.rM,w.pp[0],w.pm[1],chi)))))
        moyenne(w); court(w,R,Rp); print('    moyenne : c varie d\'au plus %.6f (part seculaire %.6f, oscillante %.6f ; e >= %.3f) ; du passage en R1 a la lecture : c %.6f, g et w %.6f'%tuple(map(fl,(w.ecm,Q(3,2)*w.sec,Q(3,2)*w.osc,w.em,w.cc,w.cw))))
        if not(sup(R[0],w.R1) and sup(Rp[0],Q(0))): ok=False; print('    R ou R\' INSUFFISANT')
        if not inf(2*chi,Q(90)): ok=False; print('    angle trop grand')
    # couples : A = depart (fenetre W_i vers l'avant), B = fenetre renversee de la suivante ; type s : (c,g,w)->(c,g,-w), type d : (c,g,w)->(c,-g,w)
    COU=[(1,1,'s'),(1,3,'s'),(3,1,'s'),(3,3,'s'),(6,2,'s'),(6,4,'s'),(2,6,'s'),(4,6,'s'),(8,8,'s'),(5,5,'d'),(5,7,'d'),(7,5,'d'),(7,7,'d')]
    def lin(w,x): co=w.P[x][0]; return float(co[(1,0,0,0)])
    fr=lambda x:F(round(x*1000),1000)
    for a,b,t in COU:
        A,B=W[a],W[b]; x='w' if t=='s' else 'g'      # la coordonnee x change de signe entre depart et arrivee
        tA=(lin(A,'c'),lin(A,x)); tB=(lin(B,'c'),-lin(B,x))
        # forme L = l1 c + l2 x (sur le depart) ; sur l'arrivee : l1 c' - l2 x'
        L1=(tB[1],-tB[0]); m=max(map(abs,L1)); L1=(fr(L1[0]/m),fr(L1[1]/m)); L2=(tA[1],-tA[0]); m=max(map(abs,L2)); L2=(fr(L2[0]/m),fr(L2[1]/m))
        if L1[0]*F(tA[0])+L1[1]*F(tA[1])<0: L1=(-L1[0],-L1[1])
        if L2[0]*F(tB[0])+L2[1]*F(tB[1])<0: L2=(-L2[0],-L2[1])
        dep=lambda w,L,face=None:borne(w,{'c':L[0],x:L[1]},face); arr=lambda w,L,face=None:borne(w,{'c':L[0],x:-L[1]},face)
        proche=not inf(B.R1,A.R1)      # les deux etats sont compares au meme rayon, max(R1(A),R1(B)) : si B est lue plus pres, il faut toute sa variation
        er=lambda L:abs(Q(L[0]))*(A.ecm+(B.cc if proche else B.ecm))+abs(Q(L[1]))*(A.ew+(B.cw if proche else B.ew))   # toute l'excursion pour A ; pour B, un court instant si proche
        h1=dep(A,L1,(0,1))[0]-arr(B,L1)[1]-er(L1); h2=arr(B,L1)[0]-dep(A,L1,(0,-1))[1]-er(L1); h3=arr(B,L2,(0,1))[0]-dep(A,L2)[1]-er(L2); h4=dep(A,L2)[0]-arr(B,L2,(0,-1))[1]-er(L2)
        bon=all(sup(h,Q(0)) for h in (h1,h2,h3,h4)); ok=ok and bon
        print('couple %d;%d %s : formes (%.3f,%.3f) (%.3f,%.3f) ; marges restantes %.5f %.5f %.5f %.5f (erreurs deja retirees : %.5f %.5f) %s'%((a,b,t)+tuple(map(float,L1+L2))+tuple(map(fl,(h1,h2,h3,h4,er(L1),er(L2))))+('OUI' if bon else 'NON',)))
    # energies : troncature commune [-a0,b0]
    ehM=max(fl(w.eh) for w in W.values()); a0=min(-fl(w.pm[1])-fl(w.eh) for w in W.values())*.999; b0=ehM*1.5; a0=Q(F(round(a0*10**8),10**8)); b0=Q(F(round(b0*10**8),10**8)); nm=0
    for n,w in W.items():
        bon=sup(w.pp[0]-w.eh,b0) and inf(w.pm[1]+w.eh,-a0) and sup(w.pp[0],3*w.eh); ok=ok and bon; T,tour,nd=tours(w,a0-2*w.eh); w.nd=fl(nd); nm=max(nm,w.nd); print('fenetre %d : energies %s ; excursions trop courtes : duree <= %.0f, tour >= %.4f, demi-tours <= %.0f'%(n,'OUI' if bon else 'NON',fl(T),fl(tour),w.nd))
    lm=max(len(w.mot) for w in W.values()); print('troncature [-%.8f, %.8f] ; demi-tours au plus %.0f ; mots de %d lettres au plus ; tout m >= %d convient'%(fl(a0),fl(b0),nm,lm,int(nm)+2*lm+40)); print('TOUTES LES CONDITIONS :','OUI' if ok else 'NON')
