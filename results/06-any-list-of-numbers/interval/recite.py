# Tir multiple (double precision, sans garantie) : cherche un mouvement qui recite une suite de chiffres. Controle numerique du theoreme B.
# Demande numpy, scipy et le programme vol, a compiler avec CAPD : g++ vol.cpp -o vol $(capd-config --cflags) $(capd-config --libs)
# python3 recite.py 31415
import os,sys,subprocess,numpy as np,scipy.sparse as sp,scipy.sparse.linalg as sl
os.chdir(os.path.dirname(os.path.abspath(__file__)))
np.set_printoptions(linewidth=170,precision=10)
P=subprocess.Popen(['./vol'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
def vole(ax0,u,sg,ax1,n):
    P.stdin.write('%d %.17g %.17g %.17g %.17g %d %d %d\n'%(ax0,*u,sg,ax1,n)); P.stdin.flush()
    l=P.stdout.readline().split()
    if l[0]=='erreur': raise RuntimeError('vol')
    z=np.array([float(x) for x in l[4:10]]); D=np.array([float(x) for x in l[10:26]]).reshape(4,4)
    return dict(tau=float(l[0]),temps=float(l[1]),rmin=float(l[2]),mot=l[3],z=z,D=D)
def co(ax,z):
    i,j=[k for k in range(3) if k!=ax]; return np.array([z[i],z[j],z[3+i],z[3+j]])
R=np.array([[0,1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,-1,0]],float)   # symetrie de renversement sur une section (memes signes)
D={}
for l in open('boites.txt'):
    f=l.split()
    if f and f[0]!='#': D[f[0]]=[float.fromhex(x) if 'x' in x else float(x) for x in f[1:]]
nP=len(D['P_mot']); nQ=len(D['Q_mot'])
W=lambda n:np.array(D[n+'_W']).reshape(4,4).T
# etat sans signe : (lettre, (a_i,a_j,b_i,b_j)) avec a_i,a_j>0, i<j
def net(k,c):
    s=np.sign(c[:2]); return k,np.array([c[0]*s[0],c[1]*s[1],c[2]*s[0],c[3]*s[1]]),np.diag([s[0],s[1],s[0],s[1]])
def permute(e,p,renverse=False):   # p : ancienne lettre -> nouvelle ; renverse : temps retourne
    k,u,_=e; o=[m for m in range(3) if m!=k]; v={p[o[0]]:(u[0],u[2]),p[o[1]]:(u[1],u[3])}; i,j=sorted(v); g=-1 if renverse else 1; return p[k],np.array([v[i][0],v[j][0],g*v[i][1],g*v[j][1]]),None
Pc=[net(int(D['P%d_s'%k][0]),np.array(D['P%d_c'%k])) for k in range(nP+1)]; Qc=[net(int(D['Q%d_s'%k][0]),np.array(D['Q%d_c'%k])) for k in range(nQ+1)]
e12=[1,0,2]; e13=[2,1,0]; rho=[1,2,0]                 # rho : 1->2, 2->3, 3->1 (renumerotation d'un bloc au suivant)
def bloc(n):                                           # etats du bloc, de K_debut (exclu) a K_fin (inclus), dans le repere du bloc
    r=[permute(Qc[k],e12,True) for k in range(nQ-1,-1,-1)]           # jusqu'a B
    for _ in range(n): r+=Pc[1:]+[permute(Pc[k],e12,True) for k in range(nP-1,-1,-1)]
    return r+Qc[1:]
def suite(ns):
    S=[permute(Qc[nQ],e12,True)]; g=[0,1,2]
    for n in ns: S+=[permute(e,g) for e in bloc(n)]; g=[g[rho[k]] for k in range(3)]
    return S
def F(e,k1):
    k,u,_=e; r=vole(k,u,1,k1,1); m=r['mot'].replace('-',''); assert m==str(k1+1),(m,k1+1); _,v,E=net(k1,co(k1,r['z'])); return v,E@r['D'],r['temps']
if __name__=='__main__':
    ns=[int(x) for x in sys.argv[1]]; S=suite(ns); L=len(S)-1; print('suite',ns,': ',L,'vols, mot :',''.join(str(e[0]+1) for e in S[1:])[:80],'...'); C=[e[1].copy() for e in S]
    # conditions aux bouts : coordonnees contractees nulles au depart, etirees nulles a l'arrivee (dans la boite de K)
    e=permute((Qc[nQ][0],Qc[nQ][1],None),e12,True); o=[m for m in range(3) if m!=Qc[nQ][0]]; T=np.zeros((4,4)); 
    base=Qc[nQ][2]@W('Q%d'%nQ); cols=[permute((Qc[nQ][0],base[:,j],None),e12,True)[1] for j in range(4)]; W0=np.array(cols).T    # image de la boite de K : ses directions etirees sont les images des contractees
    g=[0,1,2]
    for n in ns[:-1]: g=[g[rho[k]] for k in range(3)]
    WL=np.array([permute((Qc[nQ][0],base[:,j],None),g)[1] for j in range(4)]).T; i0=np.linalg.inv(W0)[:2]; iL=np.linalg.inv(WL)[:2]
    for it in range(12):
        rows=[];b=[];T=0; res=0; A=sp.lil_matrix((4*(L+1),4*(L+1))); y=np.zeros(4*(L+1))
        A[0:2,0:4]=i0; y[0:2]=-i0@(S[0][1]-C[0])
        for s in range(L):
            v,J,t=F(S[s],S[s+1][0]); T+=t; d=v-S[s+1][1]; res=max(res,np.abs(d).max()); A[2+4*s:6+4*s,4*s:4*s+4]=J; A[2+4*s:6+4*s,4*s+4:4*s+8]=-np.eye(4); y[2+4*s:6+4*s]=-d
        A[4*L+2:4*L+4,4*L:4*L+4]=iL; y[4*L+2:4*L+4]=-iL@(S[L][1]-C[L]); x=sl.spsolve(A.tocsc(),y); print('  iteration',it,'raccord max %.2e'%res,'correction max %.2e'%np.abs(x).max(),'duree %.4f'%T,flush=True)
        S=[(e[0],e[1]+x[4*s:4*s+4],None) for s,e in enumerate(S)]
        if res<3e-13: break
    print('ecart maximal entre la vraie suite et les centres des boites : %.2e'%max(np.abs(S[s][1]-C[s]).max() for s in range(L+1)))
