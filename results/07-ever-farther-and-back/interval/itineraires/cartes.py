# Cartes des fenetres d'itineraire : (al,ga,si,ze) polynomes en y1..y4 ; y1 -> angle de sortie, y2 -> angle d'entree, y3,y4 -> energies exterieures. usage : cartes.py [numeros]
import numpy as np,subprocess,sys,itertools
P=np.pi; S,D=P,P/2; TI9=3.002
# numero : (x0,hx,y0,hy), PC, pm
FEN={1:((S-.015,.09),(S-.015,.09)),2:((S+.021,.085),(S-.18,.08)),4:((S-.143,.072),(S-.143,.072)),5:((S+.164,.085),(D-.010,.15)),7:((S,.07),(D+.014,.15)),9:((3.0,.08),(S+.01,.095))}
PC,PM=-.0001,.0019
import os; G1=int(os.environ.get('G1','3')); G2=int(os.environ.get('G2','1'))
MO=[(i,j,0,0) for i in range(6) for j in range(6) if i+j<=G1]+[(i,j,1,0) for i in range(4) for j in range(4) if i+j<=G2]+[(i,j,0,1) for i in range(4) for j in range(4) if i+j<=G2]+[(0,0,2,0),(0,0,0,2),(0,0,1,1)]
def pts():
    L=[(0,0,0,0)]; g=np.cos(np.pi*(np.arange(8)+.5)/8)
    L+=[(a,b,0,0) for a in g for b in g]; t=(-.9,-.3,.3,.9)
    L+=[(a,b,c,0) for a in t for b in t for c in (-1,1)]+[(a,b,0,c) for a in t for b in t for c in (-1,1)]+[(0,0,a,b) for a in (-1,1) for b in (-1,1)]
    return L
def fait(n,RM):
    (x0,hx),(y0,hy)=FEN[n]; L=pts(); inp='\n'.join('%.15g %.15g %.15g %.15g'%(y0+hy*y[0],x0+hx*y[1],PC+PM*y[2],PC+PM*y[3]) for y in L)
    r=subprocess.run(['points',str(RM)],input=inp,capture_output=True,text=True).stdout.strip().split('\n'); assert len(r)==len(L),(len(r),r[-1])
    ok=[k for k,l in enumerate(r) if l!='refuse']; Y=np.array([L[k] for k in ok],float); Z=np.array([[float(x) for x in r[k].split()] for k in ok]); 
    A=np.array([[y[0]**m[0]*y[1]**m[1]*y[2]**m[2]*y[3]**m[3] for m in MO] for y in Y]); 
    sym=n in (1,4); out=[]
    for v in range(4):
        co,*_=np.linalg.lstsq(A,Z[:,v],rcond=None)
        if sym: # symetrie exacte R : (y1,y2,y3,y4)->(y2,y1,y4,y3), al,ga paires, si,ze impaires
            d=dict(zip(MO,co)); co=np.array([((d[m]+(1 if v<2 else -1)*d[(m[1],m[0],m[3],m[2])])/2) for m in MO])
        out.append(co)
    res=max(abs(A@out[v]-Z[:,v]).max() for v in range(4)); print('fenetre',n,'points',len(ok),'/',len(L),'residu %.1e'%res,'dmin %.4f'%Z[:,12].min(),'sortie c %.4f..%.4f g %.4f..%.4f w %.4f..%.4f'%(Z[:,5].min(),Z[:,5].max(),Z[:,6].min(),Z[:,6].max(),Z[:,7].min(),Z[:,7].max()),'entree c %.4f..%.4f g %.4f..%.4f w %.4f..%.4f'%(Z[:,9].min(),Z[:,9].max(),Z[:,10].min(),Z[:,10].max(),Z[:,11].min(),Z[:,11].max()),flush=True)
    with open('carte%d.txt'%n,'w') as f:
        f.write('%d\n'%len(MO))
        for k,m in enumerate(MO): f.write('%d %d %d %d '%m+' '.join(float(o[k]).hex() for o in out)+'\n')
    np.save('fen%d.npy'%n,np.c_[Y,Z])
if __name__=='__main__':
    for n in ([int(x) for x in sys.argv[1:]] or sorted(FEN)): fait(n,20)
