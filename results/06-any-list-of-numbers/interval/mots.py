# Les suites d'alignements, lues dans boites.txt, et ce qu'on en deduit pour TOUT n >= 0 (voir preuve.md, partie 6).
import os
ici=os.path.dirname(os.path.abspath(__file__)); D={l.split()[0]:l.split()[1:] for l in open(ici+'/boites.txt') if l.strip() and l[0]!='#'}
P=''.join(D['P_mot']); Q=''.join(D['Q_mot'])                       # P : de B (exclu) a A (inclus) ; Q : de B (exclu) a K (inclus)
def ech(x,a,b): return x.translate(str.maketrans(a+b,b+a))          # echange de deux corps
def retour(x,depart,a,b): return ech(x[:-1][::-1]+depart,a,b)       # le meme chemin, parcouru a l'envers, corps a et b echanges (lettre de depart de x : « depart »)
w=P+retour(P,'3','1','2'); assert len(w)==16                        # un tour de manege : B -> A -> B
v=Q                                                                 # sortie : B -> K, 61 lettres, la derniere est l'alignement symetrique K
H=v+retour(v,'3','1','3')                                           # sortie, puis retour par la symetrie de K ; la derniere lettre est de nouveau B, renumerote : le corps 1 est au centre
s=lambda x:x.translate(str.maketrans('123','231'))                  # renumerotation d'un bloc au suivant : 1->2, 2->3, 3->1
X=lambda n:w*n+H                                                    # bloc : n tours, puis une figure
W=lambda n:X(n)+s(X(n))+s(s(X(n)))                                  # suite complete, sur une periode
def occ(m,cyc): return sum((cyc+cyc[:len(m)-1])[i:i+len(m)]==m for i in range(len(cyc)))
reduit=lambda m:all(m[i]!=m[(i+1)%len(m)] for i in range(len(m)))
if __name__=='__main__':
    print('tour de manege w =',w); print('figure H =',H,'(%d lettres)'%len(H))
    assert Q==w*3+'1231321312312' and len(H)==122 and s(w)!=w
    # le milieu du bloc est B si n est pair, A si n est impair. Lue depuis ce milieu : n demi-tours, sortie jusqu'a K, puis le meme chemin a l'envers, 1 et 3 echanges ; et trois blocs, renumerotes par s, forment W(n) a une rotation pres
    assert w==retour(w,'3','1','2') and s(w)==retour(w,'3','1','3')
    def bloc(n): d=w*(n//2)+v if n%2==0 else w[8:]+w*(n//2)+v; return d+retour(d,'3','1','3')
    for n in range(60): y=bloc(n); y=y+s(y)+s(s(y)); assert len(y)==len(W(n)) and y in W(n)*2,n
    print('n = 0 a 59 : le bloc lu depuis son milieu redonne W(n), a une rotation pres : ok')
    T=11; motifs=[]
    for m in {(H+s(H))[i:i+T] for i in range(len(H))}:
        if all(occ(m,W(n))==1 for n in range(0,4)) and not any(m in x*4 for x in (w,s(w),s(s(w)))): motifs.append(m)
    motifs.sort(); print('motifs de %d lettres vus une seule fois par periode, et jamais dans un tour de manege :'%T,len(motifs),'par exemple',motifs[0])
    M=motifs[0]
    # Pour n >= 1, une fenetre de T <= 16 lettres du mot circulaire W(n) est ou bien une fenetre de w^infini (renumerote), ou bien touche un H : la liste de ces dernieres ne depend pas de n >= 1.
    fen=lambda n:sorted((W(n)+W(n)[:T-1])[i:i+T] for i in range(3*(122+16*n)) if any(((i+j)%(3*(122+16*n)))%(122+16*n)>=16*n for j in range(T)))
    assert fen(1)==fen(2)==fen(3)==fen(7); assert occ(M,W(0))==1 and fen(1).count(M)==1
    for n in range(0,60):
        m=W(n); L=len(m); assert L==3*(122+16*n) and reduit(m) and occ(M,m)==1
        if n<25: assert not any(L%d==0 and m==m[:d]*(L//d) for d in range(1,L))
    print('n = 0 a 59 : longueur 3(122+16n), aucun doublon voisin, motif present une seule fois (donc suite non repetee) : ok')
    print('nombre de corps au milieu, n = 0 :',{c:W(0).count(c) for c in '123'})
