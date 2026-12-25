# deux arrets consecutifs ? Si les arrets formaient sZ avec 2 tau = m s, m impair >= 3 (m pair : tau serait un arret, exclu car c != 0),
# le mot complet serait forme de m blocs v, v~, v, ... (v~ : v a l'envers). On verifie que ce n'est jamais le cas.
import sys
n=0; ks={}
for fic,paire in ((a[:-1],a[-1]=='P') for a in sys.argv[1:]):
    for l in open(fic):
        t=l.split()
        if len(t)<3 or t[1]!='PROUVE': continue
        w=[x for x in t if x.startswith('mot=')][0][4:]; N=int(t[0]); assert len(w)==N
        W=w+(w[::-1].translate(str.maketrans('12','21')) if paire else w[-2::-1]); k=len(W); assert k==(2*N if paire else 2*N-1)
        for m in range(3,k+1,2):
            if k%m==0:
                b=[W[i*k//m:(i+1)*k//m] for i in range(m)]
                assert not all(b[i]==(b[0] if i%2==0 else b[0][::-1]) for i in range(m)),(N,m,w)
        n+=1; ks.setdefault(k,0); ks[k]+=1
print(n,'mots, aucun bloc repete ; valeurs de k :',min(ks),'a',max(ks),'; absentes a partir de 17 :',[k for k in range(17,max(ks)+1) if k not in ks][:40])
