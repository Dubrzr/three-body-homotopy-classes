#!/usr/bin/env python3
"""
Vérification exacte du théorème « l'horloge à trois corps ».
Aucune virgule flottante : entiers et fractions seulement. Python 3.8 ou plus, sans bibliothèque.
Si python-flint est installé (pip install python-flint), les produits de polynômes sont plus rapides.

  python3 verifie.py          tout vérifier
  python3 verifie.py egales   seulement les masses égales (quelques secondes)

Notations. r12=t1+t2, r13=t1+t3, r23=t2+t3, s=t1+t2+t3 ; u_i=1/m_i, h=u1+u2.
  Les impulsions s'écrivent p_k = somme_j S_kj e_kj (e_kj vecteur unitaire de j vers k) quand le moment
  cinétique est nul ; P1=S12+S13, P2=S12+S23, P3=S13+S23 sont les moments conjugués à t1,t2,t3.
  F = A(u2 P1+u1 P2) + (t3/r12) [ h (P1+P2-P3) - B u3 P3 ]
      masses égales : A=B=1 ;   cas général : A=(4h+u3)/(5h), B=5u3/(h+4u3).
Inégalité à prouver, pour toute position (t>0) et toutes vitesses telles que T<=U :
  dF/dt <= - c ( u3 U + F^2 ) / s,   c = 1/8 (masses égales, u=1),  c = u1 u2/(16 h^2) (cas général, m3>=min(m1,m2)).
"""
import sys, os, json, time, random
from fractions import Fraction as Fr

def exige(vrai, message):
    """arrête tout si une condition est fausse (contrairement à assert, reste actif avec python3 -O)"""
    if not vrai: raise SystemExit('ÉCHEC : ' + message)

# ---------------------------------------------------------------- polynômes à coefficients entiers
try:
    if '--pur' in sys.argv: raise ImportError
    from flint import fmpz_mpoly_ctx, Ordering
    MOTEUR = 'python-flint'
except ImportError:
    MOTEUR = 'python pur'
BITS = 8
class Pol:
    """dictionnaire {exposants empaquetés : coefficient entier}"""
    __slots__ = ('d',)
    def __init__(s, d): s.d = d
    def __add__(a, b):
        b = b if isinstance(b, Pol) else Pol({0: b}); r = dict(a.d)
        for k, v in b.d.items():
            v += r.get(k, 0)
            if v: r[k] = v
            else: r.pop(k, None)
        return Pol(r)
    __radd__ = __add__
    def __neg__(a): return Pol({k: -v for k, v in a.d.items()})
    def __sub__(a, b): return a + (-b)
    def __rsub__(a, b): return (-a) + b
    def __mul__(a, b):
        if not isinstance(b, Pol): return Pol({k: v*b for k, v in a.d.items()}) if b else Pol({})
        x, y = (a.d, b.d) if len(a.d) < len(b.d) else (b.d, a.d); r = {}; g = r.get; y = list(y.items())
        for k1, v1 in x.items():
            for k2, v2 in y:
                k = k1 + k2; r[k] = g(k, 0) + v1*v2
        return Pol({k: v for k, v in r.items() if v})
    __rmul__ = __mul__
    def __pow__(a, n):
        r = Pol({0: 1})
        for _ in range(n): r = r*a
        return r
    def derive(a, i):
        sh = BITS*i; m = (1 << BITS) - 1; r = {}
        for k, v in a.d.items():
            e = (k >> sh) & m
            if e: r[k - (1 << sh)] = v*e
        return Pol(r)
def variables(n):
    if MOTEUR == 'python-flint': return fmpz_mpoly_ctx.get(['x%d' % i for i in range(n)], Ordering.degrevlex).gens()
    return tuple(Pol({1 << (BITS*i): 1}) for i in range(n))
def derive(p, i): return p.derive(i) if isinstance(p, Pol) else p.derivative('x%d' % i)
def coefs(p, n):
    if isinstance(p, Pol): m = (1 << BITS) - 1; return {tuple((k >> (BITS*i)) & m for i in range(n)): v for k, v in p.d.items()}
    return {tuple(int(e) for e in k): int(v) for k, v in p.to_dict().items()}

# ---------------------------------------------------------------- formes quadratiques en (P1,P2,P3)
IJ = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]
def fadd(*L): return {ij: sum(f[ij] for f in L) for ij in IJ}
def fmul(f, x): return {ij: v*x for ij, v in f.items()}
def fprod(l, m): return {(i, j): l[i]*m[j] if i == j else l[i]*m[j] + l[j]*m[i] for i, j in IJ}

class Calcul:
    """dF/dt = S(P,P) + b, par les équations de Hamilton de H = 1/2 somme u_k |p_k|^2 - U."""
    def __init__(s, t, u):
        s.t, s.u = t, u; t1, t2, t3 = t; z = t1*0; o = z + 1; s.z, s.o = z, o
        s.s = t1+t2+t3; s.r12, s.r13, s.r23 = t1+t2, t1+t3, t2+t3
        # |p_1|^2 = g1/(r12 r13), |p_2|^2 = g2/(r12 r23), |p_3|^2 = g3/(r13 r23)
        s.g = [fadd(fmul(fprod((z, o, -o), (z, o, -o)), t2*t3), fmul(fprod((o, z, z), (o, z, z)), s.s*t1)),
               fadd(fmul(fprod((o, z, -o), (o, z, -o)), t1*t3), fmul(fprod((z, o, z), (z, o, z)), s.s*t2)),
               fadd(fmul(fprod((o, -o, z), (o, -o, z)), t1*t2), fmul(fprod((z, z, o), (z, z, o)), s.s*t3))]
        s.cotes = [(s.r12, s.r13), (s.r12, s.r23), (s.r13, s.r23)]
    def formes(s, n):
        """F = somme n_i P_i / r12.  Renvoie des numérateurs :
        S  = NS/(2 r12^3 r13^2 r23^2),  -b u1u2u3 = NB/(r12^3 r13^2 r23^2),  T = NT/(2 r12 r13 r23),  U u1u2u3 = NU/(r12 r13 r23)"""
        r12, r13, r23 = s.r12, s.r13, s.r23; u1, u2, u3 = s.u; D = lambda p, i: derive(p, i)
        e = [[D(n[i], j)*r12 - n[i]*D(r12, j) for j in range(3)] for i in range(3)]      # d_j(n_i/r12) = e_ij/r12^2
        base = [(s.o, s.z, s.z), (s.z, s.o, s.z), (s.z, s.z, s.o)]; NS = None
        for k in range(3):
            g = s.g[k]; x, y = s.cotes[k]; w = x*y
            grad = [(2*g[(0, 0)], g[(0, 1)], g[(0, 2)]), (g[(0, 1)], 2*g[(1, 1)], g[(1, 2)]), (g[(0, 2)], g[(1, 2)], 2*g[(2, 2)])]
            t1 = fadd(*[fprod(tuple(e[i][j]*c for c in base[i]), grad[j]) for i in range(3) for j in range(3)])
            t2 = fadd(*[fmul(fadd(fmul({ij: D(v, i) for ij, v in g.items()}, w), fmul(g, -1*D(w, i))), n[i]) for i in range(3)])
            if k < 2: q = fmul(fadd(fmul(t1, y), fmul(t2, -1)), (r23 if k == 0 else r13)**2)     # w = r12 y
            else: q = fadd(fmul(t1, w*r12), fmul(t2, -1*r12**2))                                  # w = r13 r23
            q = fmul(q, s.u[k]); NS = q if NS is None else fadd(NS, q)
        NB = u3*(n[0]+n[1])*r13**2*r23**2 + (u2*(n[0]+n[2])*r23**2 + u1*(n[1]+n[2])*r13**2)*r12**2
        NT = fadd(fmul(s.g[0], u1*r23), fmul(s.g[1], u2*r13), fmul(s.g[2], u3*r12)); NU = u3*r13*r23 + u2*r12*r23 + u1*r12*r13
        return NS, NB, NT, NU
    def matrice(s, n, W, c1, c2, cd):
        """n = r12*W*F.  Matrice N telle que N >= 0 équivaut à : dF/dt <= -(c1/cd) U/s - (c2/cd) F^2/s quand T<=U (avec b' <= 0)."""
        NS, NB, NT, NU = s.formes(n); r12, r13, r23 = s.r12, s.r13, s.r23
        a0 = W*cd*s.s; a1 = c1*W*W*NU*r12**2*r13*r23; a2 = 2*c2*NU*r12*r13**2*r23**2
        N = fadd(fmul(NT, NB*a0 - a1), fmul(NS, -1*NU*a0), fmul(fprod(n, n), -1*a2))
        return N, NB*(cd*s.s) - c1*W*NU*r12**2*r13*r23

def champ_general(t, u, r12):
    """r12 W F avec W = 5 h (h+4u3)"""
    u1, u2, u3 = u; h = u1+u2; W = 5*h*(h+4*u3); A = (4*h+u3)*(h+4*u3)
    return (A*u2*r12 + W*h*t[2], A*u1*r12 + W*h*t[2], -1*(W*h + 25*h*u3*u3)*t[2]), W
def champ_egal(t, u, r12): return (u[1]*r12 + t[2]*(u[0]+u[1]), u[0]*r12 + t[2]*(u[0]+u[1]), -1*t[2]*(u[0]+u[1]+u[2])), t[0]*0+1

# ---------------------------------------------------------------- 1. l'identité dF/dt = S + b, contrôlée sur les équations de Newton
class Dual:
    """a + b*epsilon sur les fractions : dérivation exacte le long du mouvement"""
    def __init__(s, a, b=0): s.a, s.b = Fr(a), Fr(b)
    c = staticmethod(lambda x: x if isinstance(x, Dual) else Dual(x))
    def __add__(s, o): o = Dual.c(o); return Dual(s.a+o.a, s.b+o.b)
    __radd__ = __add__
    def __sub__(s, o): o = Dual.c(o); return Dual(s.a-o.a, s.b-o.b)
    def __rsub__(s, o): return Dual.c(o) - s
    def __mul__(s, o): o = Dual.c(o); return Dual(s.a*o.a, s.a*o.b+s.b*o.a)
    __rmul__ = __mul__
    def __truediv__(s, o): o = Dual.c(o); return Dual(s.a/o.a, (s.b*o.a-s.a*o.b)/(o.a*o.a))
    def __rtruediv__(s, o): return Dual.c(o)/s
def newton(rng, egal):
    """un triangle à côtés rationnels, des vitesses rationnelles de moment nul : renvoie dF/dt calculé par Newton, et S+b par les polynômes"""
    f = lambda a=1, b=30: Fr(rng.randint(a, b), rng.randint(1, 12))
    while True:
        c1, c2 = f(), f()
        if c1*c2 > 1: break
    c3 = (c1+c2)/(c1*c2-1); rho = f(); t = [rho*c1, rho*c2, rho*c3]                      # t_i = rho cot(alpha_i/2)
    r12, r13, r23 = t[0]+t[1], t[0]+t[2], t[1]+t[2]; aire = rho*sum(t); m = [Fr(1)]*3 if egal else [f(), f(), f()]
    x = (r12**2+r13**2-r23**2)/(2*r12); q = [[Fr(0), Fr(0)], [r12, Fr(0)], [x, 2*aire/r12]]; v = [[f(-20, 20), f(-20, 20)] for _ in range(3)]; M = sum(m)
    for c in range(2):
        g = sum(m[i]*q[i][c] for i in range(3))/M; w = sum(m[i]*v[i][c] for i in range(3))/M
        for i in range(3): q[i][c] -= g; v[i][c] -= w
    om = sum(m[i]*(q[i][0]*v[i][1]-q[i][1]*v[i][0]) for i in range(3))/sum(m[i]*(q[i][0]**2+q[i][1]**2) for i in range(3))
    for i in range(3): v[i][0] += om*q[i][1]; v[i][1] -= om*q[i][0]
    r = {(0, 1): r12, (0, 2): r13, (1, 2): r23}; dist = lambda i, j: r[(min(i, j), max(i, j))]
    acc = [[sum(m[j]*(q[j][c]-q[i][c])/dist(i, j)**3 for j in range(3) if j != i) for c in range(2)] for i in range(3)]
    Q = [[Dual(q[i][c], v[i][c]) for c in range(2)] for i in range(3)]; V = [[Dual(v[i][c], acc[i][c]) for c in range(2)] for i in range(3)]
    rd = {k: Dual(r[k], sum((q[k[0]][c]-q[k[1]][c])*(v[k[0]][c]-v[k[1]][c]) for c in range(2))/r[k]) for k in r}
    e = lambda i, j: [(Q[i][c]-Q[j][c])/rd[(min(i, j), max(i, j))] for c in range(2)]
    def resoudre(a, b, p): D = a[0]*b[1]-a[1]*b[0]; return (p[0]*b[1]-p[1]*b[0])/D, (a[0]*p[1]-a[1]*p[0])/D
    S12, S13 = resoudre(e(0, 1), e(0, 2), [m[0]*V[0][c] for c in range(2)]); S21, S23 = resoudre(e(1, 0), e(1, 2), [m[1]*V[1][c] for c in range(2)])
    exige(S12.a == S21.a and S12.b == S21.b, 'S12 et S21 diffèrent')
    s = (rd[(0, 1)]+rd[(0, 2)]+rd[(1, 2)])/2; tau = (s-rd[(0, 1)])/rd[(0, 1)]; P = [S12+S13, S12+S23, S13+S23]; u = [1/a for a in m]; h = u[0]+u[1]
    A, B = (Fr(1), Fr(1)) if egal else ((4*h+u[2])/(5*h), 5*u[2]/(h+4*u[2])); F = A*(u[1]*P[0]+u[0]*P[1]) + tau*(h*(P[0]+P[1]-P[2]) - B*u[2]*P[2])
    return F, t, u, [p.a for p in P]
def controle_newton(nb=40):
    rng = random.Random(1); T = variables(6); C = Calcul(T[:3], T[3:])
    for egal in (True, False):
        n, W = (champ_egal if egal else champ_general)(T[:3], T[3:], C.r12); NS, NB, NT, NU = C.formes(n); L = [coefs(p, 6) for p in list(NS.values())+[NB, W]]
        def val(d, x):
            r = Fr(0)
            for ex, c in d.items():
                y = Fr(c)
                for a, b in zip(x, ex):
                    if b: y *= a**b
                r += y
            return r
        for _ in range(nb):
            F, t, u, P = newton(rng, egal); x = t+u; V = [val(d, x) for d in L]; r12, r13, r23 = t[0]+t[1], t[0]+t[2], t[1]+t[2]; den = r12**3*r13**2*r23**2
            Sv = sum(V[i]*P[a]*P[b] for i, (a, b) in enumerate(NS))/(2*den); bv = -V[6]/(den*u[0]*u[1]*u[2]); exige(F.b == (Sv+bv)/V[7], 'dF/dt ne vaut pas S + b')
        print('   identité dF/dt = S + b : égalité exacte sur %d états tirés au hasard (%s)' % (nb, 'masses égales' if egal else 'masses quelconques'), flush=True)

# ---------------------------------------------------------------- 2. positivité
def certificat_ok(d, cert):
    """chaque coefficient négatif est compensé par des moyennes pondérées : p e1 + q e2 = (p+q) e, et
       c1 x^e1 + c2 x^e2 >= w x^e dès que w^(p+q) <= (c1 (p+q)/p)^p (c2 (p+q)/q)^q.  Aucun coefficient positif n'est dépensé deux fois."""
    use, fait = {}, {}
    for e, e1, e2, p, q, c1, c2, w in cert:
        e, e1, e2 = tuple(e), tuple(e1), tuple(e2); c1, c2, w = Fr(c1), Fr(c2), Fr(w)
        exige(type(p) is int and type(q) is int and p > 0 and q > 0, 'poids non strictement positifs')
        exige(len(e) == len(e1) == len(e2) and all((p+q)*a == p*b+q*c for a, b, c in zip(e, e1, e2)), 'exposants incompatibles')
        exige(min(c1, c2, w) > 0 and w**(p+q) <= (c1*Fr(p+q, p))**p*(c2*Fr(p+q, q))**q, 'inégalité de moyennes fausse')
        use[e1] = use.get(e1, 0)+c1; use[e2] = use.get(e2, 0)+c2; fait[e] = fait.get(e, 0)+w
    exige(all(d.get(e, 0) > 0 and use[e] < d[e] for e in use), 'un coefficient positif est trop dépensé')
    neg = {e: -v for e, v in d.items() if v < 0}
    exige(all(fait.get(e, 0) >= v for e, v in neg.items()), 'un coefficient négatif est mal compensé'); return len(neg)
def positif(nom, p, n, cert):
    d = coefs(p, n); neg = sum(1 for v in d.values() if v < 0); exige(any(v > 0 for v in d.values()), nom+' est nul')
    if neg == 0: print('   %-28s %7d termes, tous les coefficients sont positifs' % (nom, len(d)), flush=True)
    else: k = certificat_ok(d, cert.get(nom, [])); print('   %-28s %7d termes, %d négatifs, tous compensés (%d inégalités exactes)' % (nom, len(d), k, len(cert[nom])), flush=True)
def mineurs(N):
    a, b, c = 2*N[(0, 0)], 2*N[(1, 1)], 2*N[(2, 2)]; d, e, f = N[(0, 1)], N[(0, 2)], N[(1, 2)]
    return a, a*c - e*e, a*(b*c - f*f) - d*(d*c - f*e) + e*(d*f - b*e)
def egales():
    T = variables(3); o = T[0]*0+1; C = Calcul(T, (o, o, o)); n, W = champ_egal(T, (o, o, o), C.r12); N, B = C.matrice(n, W, 1, 1, 8); a, m, d = mineurs(N)
    for nom, p in (("-b'", B), ('mineur 1', a), ('mineur 2', m), ('déterminant', d)): positif(nom, p, 3, {})
def generales():
    cert = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'certificat.json'))); T = variables(6); a, b, c = T[3:]
    for nom, u in (('C1', (a+b+c, b+c, c)), ('C2', (a+b+c, c, b+c))):
        print('  cône %s : %s' % (nom, 'm1 <= m2 <= m3' if nom == 'C1' else 'm1 <= m3 <= m2')); C = Calcul(T[:3], u); h = u[0]+u[1]; n, W = champ_general(T[:3], u, C.r12)
        N, B = C.matrice(n, W, u[0]*u[1]*u[2], u[0]*u[1], 16*h*h); x, m, d = mineurs(N)
        for k, p in (("-b'", B), ('mineur 1', x), ('mineur 2', m), ('déterminant', d)): positif(nom+' '+k, p, 6, cert)
if __name__ == '__main__':
    t0 = time.time(); print('moteur :', MOTEUR); print('1. Le calcul de dF/dt contre les équations de Newton'); controle_newton()
    print('2. Masses égales : dF/dt <= -(U+F^2)/(8 s)'); egales()
    if 'egales' not in sys.argv: print('3. Masses quelconques, m3 >= min(m1,m2) : dF/dt <= -(u1 u2/(16 h^2)) (u3 U+F^2)/s'); generales()
    print('TOUT EST VÉRIFIÉ (%.0f s)' % (time.time()-t0))
