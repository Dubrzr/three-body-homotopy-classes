# Essais de falsification : chaque fichier de donnees truque, et chaque loi physique truquee, doit etre refuse par les deux programmes.
import subprocess,sys,os,re,concurrent.futures as cf
ici=os.path.dirname(os.path.abspath(__file__)); tmp=sys.argv[1] if len(sys.argv)>1 else '/tmp/faux'; os.makedirs(tmp,exist_ok=True)
base=open(ici+'/boites.txt').read().split('\n')
def lit(n): 
    l=[x for x in base if x.startswith(n+' ')][0].split(); return [float.fromhex(v) if 'x' in v else float(v) for v in l[1:]]
def change(n,f):
    out=[]
    for l in base:
        if l.startswith(n+' '): v=f(lit(n)); l=n+' '+' '.join('inf' if x==float('inf') else x.hex() if isinstance(x,float) and x!=int(x) else str(int(x)) for x in v)
        out.append(l)
    return out
def pousse(i,e): return lambda v:[x+e if k==i else x for k,x in enumerate(v)]
def suivant(i):
    import math; return lambda v:[math.nextafter(x,9) if k==i else x for k,x in enumerate(v)]
def autre(k):
    global base; garde=base; base=change('Q_mot',lambda v:[6-x-v[k-2] if j==k-1 else x for j,x in enumerate(v)]); base2=change('Q%d_s'%k,lambda v:[lit('Q_mot')[k-1]-1,v[1]]); base=garde; return base2
cas=[('centre de la boite P3 deplace de 0,00001',change('P3_c',pousse(0,1e-5))),
 ('centre de la boite Q40 deplace de 0,00001',change('Q40_c',pousse(3,1e-5))),
 ('une lettre du mot changee, sans toucher aux boites (30e vol)',change('Q_mot',lambda v:[(x%3)+1 if k==29 else x for k,x in enumerate(v)])),
 ('un autre corps annonce au milieu (vol 30 : mot et boite)',autre(30)),
 ('sens de traversee inverse (P5)',change('P5_s',lambda v:[v[0],-v[1]])),
 ('directions etirees et contractees echangees (P4)',change('P4_W',lambda v:v[8:]+v[:8])),
 ('porte de sortie deplacee de 0,000001',change('xq',pousse(0,1e-6))),
 ('porte de sortie plus large que la boite',change('tailles',lambda v:[x*20 if k==2 else x for k,x in enumerate(v)])),
 ('boite de K dissymetrique, dernier chiffre binaire',change('Q61_c',suivant(0))),
 ('boite de A dissymetrique, dernier chiffre binaire',change('P8_W',suivant(5))),
 ('taille infinie',change('tailles',lambda v:[float('inf') if k==4 else x for k,x in enumerate(v)])),
 ('mauvais corps au milieu en K',change('Q61_s',lambda v:[0,v[1]]))]
def un(a):
    prog,fich=a; r=subprocess.run([prog,fich],capture_output=True,text=True); return r.stdout.strip().split('\n')[-1]
travaux=[]
for k,(nom,l) in enumerate(cas):
    f='%s/faux%d.txt'%(tmp,k); open(f,'w').write('\n'.join(l)); assert l!=base
    for p in ('preuve1','preuve2'): travaux.append((nom+' | '+p,ici+'/'+p,f))
# lois physiques truquees : un corps attire un cent-millieme trop fort (second programme) ; un terme de l'energie cinetique fausse d'un cent-millieme (premier programme)
s=open(ici+'/preuve2.cpp').read(); t=s.replace('I(2)*g[1][e]+g[0][e]','I(2.00002)*g[1][e]+g[0][e]'); assert t!=s; open(tmp+'/f2.cpp','w').write(t); subprocess.run('g++ -std=gnu++17 -O3 -march=native -ffp-contract=off -o %s/f2 %s/f2.cpp'%(tmp,tmp),shell=True,check=True); travaux.append(('loi de Newton faussee de 0,001 % | preuve2',tmp+'/f2',ici+'/boites.txt'))
if os.environ.get('CAPD'):
    a=open(ici+'/alpha.h').read(); b=a.replace('c12=0.25*(r12*m3)','c12=0.250002*(r12*m3)'); assert a!=b; open(tmp+'/alpha.h','w').write(b)
    for x in ('trajet.h','preuve1.cpp'): open(tmp+'/'+x,'w').write(open(ici+'/'+x).read())
    subprocess.run('g++ {0}/preuve1.cpp -o {0}/f1 $({1} --cflags) $({1} --libs)'.format(tmp,os.environ['CAPD']),shell=True,check=True); travaux.append(('loi reduite faussee de 0,001 % | preuve1',tmp+'/f1',ici+'/boites.txt'))
mauvais=0
with cf.ThreadPoolExecutor(2) as ex:
    for (nom,_,_),r in zip(travaux,ex.map(un,[(p,f) for _,p,f in travaux])):
        ok=r.startswith('ECHEC'); mauvais+=not ok; print(('refuse   ' if ok else 'ACCEPTE !'),nom,'|',r[:110],flush=True)
print('%d essais, %d acceptes a tort'%(len(travaux),mauvais)); sys.exit(mauvais>0)
