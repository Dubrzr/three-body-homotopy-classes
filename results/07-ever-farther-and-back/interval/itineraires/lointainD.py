# Partir de l'arret, puis suivre un itineraire dicte : conditions pour les trois nouveaux couples (D;R9), (9;1), (9;3).
# D : tranche des triangles a l'arret (deux variables) ; 9 : fenetre d'etiquette D(s|s)s ; 10 : son image R9. Usage : python3 lointainD.py dossier
import sys; DOS=sys.argv[1] if len(sys.argv)>1 else '.'
_a=sys.argv; sys.argv=['x',DOS]; src=open(DOS+'/lointain.py').read().split("if __name__=='__main__':")
exec(compile(src[0],'lointain','exec')); sys.argv=_a
RAY.update({9:25,10:25}); ETI.update({9:'D(s|s)s',10:'s(s|s)D'})
def lisD():
    """sortie de fen2 (deux variables y1, y2) -> polynomes en (y1, y3) ; on retourne l'orientation pour que c > 0 : c et w changent de signe."""
    w=Fen(); L=open(DOS+'/sortieD.txt').read().split('\n'); d,_,nm=map(int,L[0].split()); p=1; w.P={}; w.n='D'; w.R1=Q(25); w.k=3
    w.mot=[l for l in open(DOS+'/fenetreD.log') if l.startswith('FIN')][0].split('mot ')[1].strip()
    for x in ('p','w','c','g','R','Rp'):
        n,e=L[p].split(); assert n=={'p':'h'}.get(x,x); co={}
        for l in L[p+1:p+1+nm]:
            t=l.split(); co[(int(t[0]),0,int(t[1]),0)]=hexq(t[2])
        w.P[x]=(co,hexq(e)); p+=1+nm
    if w.P['c'][0][(0,0,0,0)]<0:
        for x in ('c','w'): w.P[x]=({k:-v for k,v in w.P[x][0].items()},w.P[x][1])
    return w
W={'D':lisD(),1:lis(1),3:lis(3),9:lis(9),10:lis(10)}; ok=True
for n,w in W.items():
    lemme(w,Q(84,100),Q(98,100)); g=borne(w,U('g')); ww=borne(w,U('w')); R=borne(w,U('R')); Rp=borne(w,U('Rp')); w.pp=borne(w,U('p'),(2,1)); w.pm=borne(w,U('p'),(2,-1)); moyenne(w); court(w,R,Rp)
    chi=(R[1]-w.R1)/Rp[0]*(w.c[1]+w.ec)*(1/w.rmin**2+Q(3,4)/w.R1**2)
    print('fenetre %s %s : %d alignements ; c [%.4f, %.4f] g [%.4f, %.4f] w [%.4f, %.4f] h [%.6f, %.6f] R [%.2f, %.2f] R\' [%.3f, %.3f]'%((n,ETI.get(n,'au repos'),len(w.mot))+tuple(map(fl,w.c+g+ww+w.p+R+Rp))))
    print('    c varie d\'au plus %.6f, w de %.6f ; court %.6f %.6f ; h(y3=1)>=%.6f h(y3=-1)<=%.6f ; angle %.1f'%tuple(map(fl,(w.ecm,w.ew,w.cc,w.cw,w.pp[0],w.pm[1],chi))))
    if not(sup(R[0],w.R1) and sup(Rp[0],Q(0)) and inf(2*chi,Q(90))): ok=False; print('    INSUFFISANT')
def lin(w,x): return float(w.P[x][0][(1,0,0,0)])
fr=lambda x:F(round(x*1000),1000)
for a,b in (('D',10),(9,1),(9,3)):
    A,B=W[a],W[b]; x='w'; tA=(lin(A,'c'),lin(A,x)); tB=(lin(B,'c'),-lin(B,x)); L1=(tB[1],-tB[0]); m=max(map(abs,L1)); L1=(fr(L1[0]/m),fr(L1[1]/m)); L2=(tA[1],-tA[0]); m=max(map(abs,L2)); L2=(fr(L2[0]/m),fr(L2[1]/m))
    if L1[0]*F(tA[0])+L1[1]*F(tA[1])<0: L1=(-L1[0],-L1[1])
    if L2[0]*F(tB[0])+L2[1]*F(tB[1])<0: L2=(-L2[0],-L2[1])
    dep=lambda w,L,face=None:borne(w,{'c':L[0],x:L[1]},face); arr=lambda w,L,face=None:borne(w,{'c':L[0],x:-L[1]},face)
    # comparaison au rayon max(R1(A),R1(B)) : une fenetre lue plus pres compte pour toute sa variation, une fenetre lue a ce rayon pour un court instant
    cB=(B.ecm,B.ew) if inf(B.R1,A.R1) else (B.cc,B.cw); cA=(A.ecm,A.ew) if inf(A.R1,B.R1) else (A.cc,A.cw)
    er=lambda L:abs(Q(L[0]))*(A.ecm+cB[0])+abs(Q(L[1]))*(A.ew+cB[1])
    er2=lambda L:abs(Q(L[0]))*(B.ecm+cA[0])+abs(Q(L[1]))*(B.ew+cA[1])      # l'excursion lue dans l'autre sens (fin d'une liste finie)
    e1=mx(er(L1),er2(L1)); e2=mx(er(L2),er2(L2))
    h=(dep(A,L1,(0,1))[0]-arr(B,L1)[1]-e1,arr(B,L1)[0]-dep(A,L1,(0,-1))[1]-e1,arr(B,L2,(0,1))[0]-dep(A,L2)[1]-e2,dep(A,L2)[0]-arr(B,L2,(0,-1))[1]-e2); bon=all(sup(z,Q(0)) for z in h); ok=ok and bon
    print('couple %s;%s s : formes (%.3f,%.3f) (%.3f,%.3f) ; marges restantes %.5f %.5f %.5f %.5f (erreurs %.5f %.5f) %s'%((a,b)+tuple(map(float,L1+L2))+tuple(map(fl,h+(e1,e2)))+('OUI' if bon else 'NON',)))
# energies : une troncature commune a toutes les fenetres (les huit du point 3, D, 9 et R9)
for n in (2,4,5,6,7,8): W[n]=lis(n)
for n,w in W.items():
    if n in (2,4,5,6,7,8): lemme(w,Q(84,100) if n in (2,4,6) else Q(75,100),Q(98,100)); w.pp=borne(w,U('p'),(2,1)); w.pm=borne(w,U('p'),(2,-1))
a0=min(-fl(w.pm[1])-fl(w.eh) for w in W.values())*.999; a0=Q(F(round(a0*10**8),10**8)); b0=max(fl(w.eh) for w in W.values())*1.5; b0=Q(F(round(b0*10**8),10**8)); nm=0; print('troncature [-%.8f, %.8f]'%(fl(a0),fl(b0)))
for n,w in W.items():
    bon=sup(w.pp[0]-w.eh,b0) and inf(w.pm[1]+w.eh,-a0) and sup(w.pp[0],3*w.eh) and sup(b0,w.eh); ok=ok and bon; T,tour,nd=tours(w,a0-2*w.eh); nm=max(nm,fl(nd)); print('fenetre %s : energies %s ; demi-tours <= %.0f'%(n,'OUI' if bon else 'NON',fl(nd)))
lm=max(len(w.mot) for w in W.values()); print('tout m >= %d convient'%(int(nm)+2*lm+40)); print('TOUTES LES CONDITIONS :','OUI' if ok else 'NON')
