# -*- coding: utf-8 -*-
"""
BALLETS SYMETRIQUES DU PROBLEME DES TROIS CORPS : existence prouvee par calcul en boules (Arb, via python-flint).

Probleme plan, G = 1, masses (1, 1, m3), moment cinetique nul.

DEPART ou ARRIVEE de type E : les trois corps sont alignes et toutes les vitesses sont perpendiculaires a la ligne.
DEPART ou ARRIVEE de type M : r13 = r23, la vitesse de 3 est parallele a la droite 12, et (q2-q1).(v2-v1) = 0
                              (avec le moment cinetique nul, la figure est alors symetrique par rapport a l'axe du triangle isocele).

LEMME DE SYMETRIE. Dans ces deux configurations, l'image de la solution par le renversement du temps suivi de la reflexion
d'axe la ligne (E) ou l'axe du triangle (M, qui echange aussi 1 et 2) est la solution elle-meme. Une solution qui passe par
deux telles configurations separees par un temps tau est donc periodique, a une rotation pres (et a l'echange 1<->2 pres
si une seule des deux est de type M) : periode 2 tau (E-E, M-M) ou 4 tau (E-M).

PREUVE. Inconnues p = (parametre, vitesse, tau). On a trois equations Phi(p) = 0 a l'arrivee. On encadre Phi et sa derivee sur
une boite autour d'une solution approchee par une methode de Taylor a restes majores (Cauchy sur un domaine complexe), puis
le test de Krawczyk donne l'existence et l'unicite d'un zero dans la boite. Le mot (la liste des corps qui passent au milieu)
est lu en encadrant l'aire signee tout le long du trajet : chaque annulation est simple et entouree par des signes certifies.

usage : python3 ballet.py nom sorte(E|M) parametre k duree arrivee(1|2|3|M) [m3] [eps]
        k = energie cinetique / |energie potentielle| au depart ; duree en unites ou l'energie vaut -1.
"""
import sys, time, math, pickle
from fractions import Fraction
from flint import arb, arb_mat, ctx
if not __debug__: raise SystemExit('Ne pas lancer avec python -O : les controles rigoureux sont des assert.')
ctx.prec = 512
N = 64                          # ordre de Taylor
ETA = arb(1) / 5                # taille relative des domaines complexes
FRAC = arb(1) / 8               # pas / rayon de convergence garanti
Z = arb(0)
M3 = arb(1)

def norme(a, b): return (a * a + b * b).sqrt()
def sup(a): return arb(a.abs_upper())
def inf(a): return arb(a.abs_lower())
def maxi(l): return max(l, key=lambda a: float(a))      # sert sur des nombres exacts (rayon nul)
def boule(r): return arb(0, float(sup(r)) * 1.0000001 + 1e-300)
def dyadique(x, b=80): return arb(int(Fraction(x) * 2 ** b)) / arb(2) ** b

# ---------------------------------------------------------------- etat : u = q1-q3, w = q2-q1, u', w' ; z = u+w = q2-q3
def depart(sorte, p, v):
    """etat initial et ses derivees par rapport au parametre p et a la vitesse v"""
    if sorte == 'E':            # q3 = -1, q1 = p, q2 = 1 sur l'axe des x ; v1 = v, v2 = -(p+1)v/2, v3 = (p-1)v/(2 m3) selon y
        c = 1 / (2 * M3)
        y = [1 + p, Z, 1 - p, Z, Z, v - (p - 1) * v * c, Z, -(p + 1) * v / 2 - v]
        return y, [[arb(1), Z, arb(-1), Z, Z, -v * c, Z, -v / 2], [Z, Z, Z, Z, Z, 1 - (p - 1) * c, Z, -(p + 1) / 2 - 1]]
    # q1 = (-1,0), q2 = (1,0), q3 = (0,p) ; v1 = (v,vp), v2 = (v,-vp), v3 = (-2v/m3,0)
    c = 1 + 2 / M3
    y = [arb(-1), -p, arb(2), Z, c * v, v * p, Z, -2 * v * p]
    return y, [[Z, arb(-1), Z, Z, Z, v, Z, -2 * v], [Z, Z, Z, Z, c, p, Z, -2 * p]]

def champ(y):
    u, w = (y[0], y[1]), (y[2], y[3]); z = (u[0] + w[0], u[1] + w[1])
    f = lambda a: 1 / ((a[0] * a[0] + a[1] * a[1]) * (a[0] * a[0] + a[1] * a[1]).sqrt()); f13, f12, f23 = f(u), f(w), f(z)
    return y[4:8] + [-(1 + M3) * u[c] * f13 + w[c] * f12 - z[c] * f23 for c in (0, 1)] + [-2 * w[c] * f12 + M3 * u[c] * f13 - M3 * z[c] * f23 for c in (0, 1)]

def serie(y, ty):
    """coefficients de Taylor de (u,w), de (u',w') et des deux tangentes"""
    P = [[[y[c]], [ty[0][c]], [ty[1][c]]] for c in range(4)]
    V = [[[y[4 + c]], [ty[0][4 + c]], [ty[1][4 + c]]] for c in range(4)]
    S = [[[], [], []] for _ in range(3)]; F = [[[], [], []] for _ in range(3)]; Q = [[[], [], []] for _ in range(2)]
    G = [[[], [], []] for _ in range(6)]; inv = [None] * 3; m = 1 + M3
    for n in range(N):
        for c in (0, 1):
            for k in range(3): Q[c][k].append(P[c][k][n] + P[2 + c][k][n])
        paires = ((P[0], P[1]), (P[2], P[3]), (Q[0], Q[1]))          # 13, 12, 23
        for p in range(3):
            X, Y = paires[p]; s = S[p]; f = F[p]
            a = Z
            for i in range(n + 1): a += X[0][i] * X[0][n - i] + Y[0][i] * Y[0][n - i]
            s[0].append(a)
            for k in (1, 2):
                a = Z
                for i in range(n + 1): a += X[0][i] * X[k][n - i] + Y[0][i] * Y[k][n - i]
                s[k].append(2 * a)
            if n == 0:
                inv[p] = 1 / s[0][0]; f0 = inv[p] / s[0][0].sqrt(); f[0].append(f0)
                for k in (1, 2): f[k].append(-arb(3) / 2 * f0 * inv[p] * s[k][0])
            else:                                                   # f = s^(-3/2) : s f' = -(3/2) s' f
                q = q1 = q2 = Z
                for j in range(1, n + 1):
                    co = 2 * n + j
                    q += co * s[0][j] * f[0][n - j]
                    q1 += co * (s[1][j] * f[0][n - j] + s[0][j] * f[1][n - j])
                    q2 += co * (s[2][j] * f[0][n - j] + s[0][j] * f[2][n - j])
                fn = -q * inv[p] / (2 * n); f[0].append(fn)
                f[1].append((-q1 / (2 * n) - s[1][0] * fn) * inv[p]); f[2].append((-q2 / (2 * n) - s[2][0] * fn) * inv[p])
            for c in (0, 1):
                X = paires[p][c]; a = a1 = a2 = Z
                for i in range(n + 1):
                    fi = f[0][n - i]; Xi = X[0][i]
                    a += Xi * fi; a1 += X[1][i] * fi + Xi * f[1][n - i]; a2 += X[2][i] * fi + Xi * f[2][n - i]
                g = G[2 * p + c]; g[0].append(a); g[1].append(a1); g[2].append(a2)
        for k in range(3):
            for c in (0, 1):
                V[c][k].append((-m * G[c][k][n] + G[2 + c][k][n] - G[4 + c][k][n]) / (n + 1))
                V[2 + c][k].append((-2 * G[2 + c][k][n] + M3 * (G[c][k][n] - G[4 + c][k][n])) / (n + 1))
        for c in range(4):
            for k in range(3): P[c][k].append(V[c][k][n] / (n + 1))
    return P, V

def horner(c, h):
    r = c[-1]
    for a in reversed(c[:-1]): r = r * h + a
    return r

# ---------------------------------------------------------------- domaine complexe garanti
C_ETA = (1 + ETA) / ((1 - 2 * ETA - ETA * ETA) * (1 - 2 * ETA - ETA * ETA).sqrt())
class Domaine: pass
def domaine(y):
    """Si les positions relatives u, w varient de moins de rp = ETA d/4 et les vitesses u', w' de moins de rv dans le complexe, la solution
    existe pour |t| <= rho et chaque vecteur relatif s'ecarte de moins de M = ETA d/2 de sa position initiale : l'ecart total reste sous ETA d,
    ou chaque attraction X/|X|^3 est majoree par C_ETA/r^2. Il suffit que V rho + A rho^2/2 < M."""
    D = Domaine(); u, w, z = norme(y[0], y[1]), norme(y[2], y[3]), norme(y[0] + y[2], y[1] + y[3])
    r13, r12, r23 = inf(u), inf(w), inf(z); D.d = min((r13, r12, r23), key=lambda a: float(a))
    for a in (r13, r12, r23): assert a >= D.d
    vits = [sup(norme(y[4], y[5])), sup(norme(y[6], y[7])), sup(norme(y[4] + y[6], y[5] + y[7]))]
    f13, f12, f23 = [C_ETA / (a * a) for a in (r13, r12, r23)]; m = 1 + M3
    acc = [sup(m * f13 + f12 + f23), sup(2 * f12 + M3 * (f13 + f23)), sup(m * f23 + f12 + f13)]
    D.A = maxi(acc)
    for a in acc: assert a <= D.A
    V = maxi(vits)
    for a in vits: assert a <= V
    D.rp = ETA * D.d / 4; D.rv = sup(ETA / 4 * (V + (D.A * D.d).sqrt())); V = V + 2 * D.rv; D.M = ETA * D.d / 2
    rho = ((V * V + 2 * D.A * D.M).sqrt() - V) / D.A * arb('0.999'); D.rho = arb(rho.lower())
    assert D.rho > 0 and V * D.rho + D.A * D.rho * D.rho / 2 < D.M
    return D

def pas(y, ty, h, D):
    """un pas : valeurs et tangentes au temps h, avec restes (Cauchy : coefficient n borne par M/rho^n, ou A rho/rho^n pour les vitesses)"""
    P, W = serie(y, ty); q = sup(h) / D.rho; assert q < arb(1) / 2
    queue = q ** (N + 1) / (1 - q); tp = D.M * queue; tv = D.A * D.rho * queue; y2 = []; t2 = [[], []]
    # une tangente (a,b) reste dans le domaine complexe pour un parametre de module <= 1/nt
    nt = [sum((sup(t[c]) for c in range(4)), Z) / D.rp + sum((sup(t[c]) for c in range(4, 8)), Z) / D.rv for t in ty]
    for c in range(8):
        S = P[c] if c < 4 else W[c - 4]; r = tp if c < 4 else tv
        y2.append(horner(S[0], h) + boule(r))
        for k in (0, 1): t2[k].append(horner(S[k + 1], h) + boule(r * nt[k]))
    return y2, t2, P, W

# ---------------------------------------------------------------- conditions d'arrivee et leurs derivees
def phi(ar, y, ty):
    u, w, du, dw = y[0:2], y[2:4], y[4:6], y[6:8]; J = []; dot = lambda a, b: a[0] * b[0] + a[1] * b[1]; cr = lambda a, b: a[0] * b[1] - a[1] * b[0]
    if ar == 'M':
        v3 = lambda a, b: [-(2 * a[c] + b[c]) / (2 + M3) for c in (0, 1)]    # v1 + v2 + m3 v3 = 0
        z = [u[c] + w[c] for c in (0, 1)]; V = v3(du, dw); f = [dot(u, u) - dot(z, z), dot(w, dw), cr(V, w)]
        for t in ty:
            U, W, dU, dW = t[0:2], t[2:4], t[4:6], t[6:8]; ZZ = [U[c] + W[c] for c in (0, 1)]; VV = v3(dU, dW)
            J.append([2 * (dot(u, U) - dot(z, ZZ)), dot(W, dw) + dot(w, dW), cr(VV, w) + cr(V, W)])
        return f, J
    f = [cr(u, w), dot(u, du), dot(w, dw)]
    for t in ty:
        U, W, dU, dW = t[0:2], t[2:4], t[4:6], t[6:8]; J.append([cr(U, w) + cr(u, W), dot(U, du) + dot(u, dU), dot(W, dw) + dot(w, dW)])
    return f, J

# ---------------------------------------------------------------- approche numerique (non rigoureuse) en grande precision
def libre(sorte, ar, p, v, tau, tol=1e-60):
    y, ty = depart(sorte, p, v); T = arb(0); n = 0
    while True:
        P, W = serie(y, ty); m = 1e-300
        for c in range(4):
            for S in (P[c][0], W[c][0]): m = max(m, min(abs(float(S[-2])), 1e300))
        h = math.exp((math.log(tol) - math.log(m)) / (N - 1)); reste = tau - T; fin = float(reste) <= h; hh = reste if fin else dyadique(h)
        q = lambda c, k: horner((P[c] if c < 4 else W[c - 4])[k], hh).mid()
        y, ty = [q(c, 0) for c in range(8)], [[q(c, k) for c in range(8)] for k in (1, 2)]; T = T + hh; n += 1
        if fin: return y, ty, n
def matrice(J, Jt): return arb_mat(3, 3, [z for i in range(3) for z in (J[0][i], J[1][i], Jt[0][i])])
def milieu(A): return arb_mat(A.nrows(), A.ncols(), [A[i, j].mid() for i in range(A.nrows()) for j in range(A.ncols())])
def newton(sorte, ar, p, v, tau, it=9):
    for k in range(it):
        y, ty, n = libre(sorte, ar, p, v, tau); F, J = phi(ar, y, ty); _, Jt = phi(ar, y, [champ(y)])
        s = milieu(matrice(J, Jt)).solve(arb_mat(3, 1, [a.mid() for a in F])); p, v, tau = (p - s[0, 0]).mid(), (v - s[1, 0]).mid(), (tau - s[2, 0]).mid()
        c = max(abs(float(s[i, 0])) for i in range(3)); print('newton', k, 'pas', n, 'correction %.2e' % c, flush=True)
        if c < 1e-45: break
    return p, v, tau

# ---------------------------------------------------------------- trajet rigoureux, lecture du mot, test de Krawczyk
def trajet(sorte, p, v, tau, H=None, garde=None):
    y, ty = depart(sorte, p, v); T = arb(0); L = [] if H is None else H; i = 0
    while True:
        D = domaine(y)
        if H is None:
            h = dyadique(float(D.rho * FRAC)); reste = tau - T; fin = float(reste) <= float(h) * 1.0000001
            if fin: h = reste
            else: L.append(h)
        else: fin = i == len(H); h = (tau - T) if fin else H[i]
        assert h > 0
        y2, t2, P, W = pas(y, ty, h, D)
        if garde is not None: garde(i, h, P, W, D, T, fin)
        T = T + h; i += 1; y, ty = y2, t2
        if fin: return y, ty, L

class Mot:
    def __init__(s, sorte, ar): s.sorte, s.ar = sorte, ar; s.mot = []; s.temps = []; s.signe = None; s.dmin = 1e9
    def __call__(s, i, h, P, W, D, T, fin):
        # position et vitesse sur un intervalle de temps t de [0,h], restes compris
        q = sup(h) / D.rho; queue = q ** (N + 1) / (1 - q); e, ev = boule(D.M * queue), boule(D.A * D.rho * queue); s.dmin = min(s.dmin, float(D.d))
        pos = lambda t: [horner(P[c][0], t) + e for c in range(4)]; vit = lambda t: [horner(W[c][0], t) + ev for c in range(4)]; m = 2
        for k in range(m):
            a = h * k / m; b = h * (k + 1) / m; t = a.union(b); y = pos(t); S = y[0] * y[3] - y[1] * y[2]
            deb = i == 0 and k == 0 and s.sorte == 'E'; der = fin and k == m - 1 and s.ar != 'M'
            if deb or der or S.contains(0):
                w = vit(t); dS = w[0] * y[3] + y[0] * w[3] - w[1] * y[2] - y[1] * w[2]; assert not dS.contains(0), ('zero non simple', i, k)
                if deb: s.signe = 1 if dS > 0 else -1; continue
                if der: assert (dS < 0) == (s.signe > 0), 'arrivee'; continue
                yb = pos(b); Sb = yb[0] * yb[3] - yb[1] * yb[2]; assert not Sb.contains(0), 'bord indecis'; sg = 1 if Sb > 0 else -1
                if sg == s.signe: continue
                s.signe = sg; s.mot.append(au_milieu(y)); s.temps.append(float(T + a)); assert s.mot[-1], 'milieu indecis'
            else:
                if s.signe is None: s.signe = 1 if S > 0 else -1
                assert (S > 0) == (s.signe > 0), ('signe', i, k)
def au_milieu(y):
    r13 = y[0] * y[0] + y[1] * y[1]; r12 = y[2] * y[2] + y[3] * y[3]; z = (y[0] + y[2], y[1] + y[3]); r23 = z[0] * z[0] + z[1] * z[1]
    return 1 if (r23 > r13 and r23 > r12) else 2 if (r13 > r12 and r13 > r23) else 3 if (r12 > r13 and r12 > r23) else None

def prouve(nom, sorte, ar, p, v, tau, eps='1e-35', log=print):
    t0 = time.time(); r = lambda z: arb(z.str(44, radius=False)).mid(); p, v, tau = r(p), r(v), r(tau); EPS = arb(eps)
    y, ty, H = trajet(sorte, p, v, tau); F0, J0 = phi(ar, y, ty); _, Jt = phi(ar, y, [champ(y)])
    log('%s : point, %d pas, |Phi| <= %.2e, %.0f s' % (nom, len(H) + 1, max(float(sup(a)) for a in F0), time.time() - t0))
    C = milieu(milieu(matrice(J0, Jt)).inv())
    g = Mot(sorte, ar); b = lambda z: arb(z, EPS); y, ty, _ = trajet(sorte, b(p), b(v), b(tau), H=H, garde=g)
    _, J = phi(ar, y, ty); _, Jt = phi(ar, y, [champ(y)]); I = arb_mat(3, 3, [int(i == j) for i in range(3) for j in range(3)])
    R = I - C * matrice(J, Jt); K = -(C * arb_mat(3, 1, F0)) + R * arb_mat(3, 1, [arb(0, EPS)] * 3)
    nr = max(sum(float(sup(R[i, j])) for j in range(3)) for i in range(3)); im = [float(sup(K[i, 0]) / EPS) for i in range(3)]
    ok = nr < 1 and all(sup(K[i, 0]) < EPS for i in range(3))
    if ar != 'M': ok = ok and str(au_milieu(y)) == ar
    r13, r12, r23 = norme(y[0], y[1]), norme(y[2], y[3]), norme(y[0] + y[2], y[1] + y[3])
    log('%s : ||I - C DPhi|| <= %.2e ; image de Krawczyk / eps <= %s' % (nom, nr, ['%.1e' % a for a in im]))
    log('%s : %s ; mot entre depart et arrivee : %s ; arrivee %s ; distances r13 r12 r23 a l arrivee %s ; plus petite distance aux debuts de pas > %.4e ; %.0f s'
        % (nom, 'PROUVE' if ok else 'ECHEC', ''.join(map(str, g.mot)), ar, [a.str(8, radius=False) for a in (r13, r12, r23)], g.dmin, time.time() - t0))
    return ok, g.mot, H

def normal(sorte, a, k, t):
    """(parametre, k, duree a E = -1) -> (parametre, vitesse, duree dans les unites du depart)"""
    from mpmath import mp, mpf
    mp.dps = 40; a, k, t = mpf(a), mpf(k), mpf(t); m = mpf(M3.str(40, radius=False))
    if sorte == 'E': U = m / (1 + a) + 1 / (1 - a) + m / 2; c = 1 + (a + 1) ** 2 / 4 + (a - 1) ** 2 / (4 * m)
    else: U = mpf(1) / 2 + 2 * m / mp.sqrt(1 + a * a); c = 2 * (1 + a * a) + 4 / m
    return [arb(str(x)) for x in (a, mp.sqrt(2 * k * U / c), t / ((1 - k) * U) ** 1.5)]

if __name__ == '__main__':
    nom, sorte, a, k, t, ar = sys.argv[1:7]
    if len(sys.argv) > 7: M3 = arb(sys.argv[7])
    p, v, tau = newton(sorte, ar, *normal(sorte, a, k, t))
    print(nom, 'm3 =', M3.str(10, radius=False), 'p =', p.str(50, radius=False), v.str(50, radius=False), tau.str(50, radius=False), flush=True)
    pickle.dump([sorte, ar, M3.str(20, radius=False)] + [z.str(120, radius=False) for z in (p, v, tau)], open(nom + '.pkl', 'wb'))
    prouve(nom, sorte, ar, p, v, tau, eps=sys.argv[8] if len(sys.argv) > 8 else '1e-35', log=lambda m: print(m, flush=True))
