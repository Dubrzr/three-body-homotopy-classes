#!/usr/bin/env python3
"""Numerical check, without Coq: for a word u in the letters 1, 2, 3 (non-empty, even length), compute a periodic orbit
(up to a rotation) of the planar three-body problem, equal masses, zero angular momentum, energy -1, whose syzygy word reduces to u.

    python3 check.py 12            python3 check.py 1213 --save orbit.csv            needs numpy and scipy

What is done: the 414 box centres used by the Coq proof (blocks.json) are chained as in the paper; Newton's method (multiple shooting, one
unknown state per syzygy) finds a true orbit near the chain; every flight is then integrated again with twice as many steps; the letters are read
from the positions of the bodies. Plain floating point: this is a check, not a proof."""
import argparse, json, os, time
import numpy as np
from scipy.integrate import DOP853
from scipy.sparse import csc_matrix
from scipy.sparse.linalg import spsolve

# A syzygy, body 3 between bodies 1 (left) and 2 (right), zero angular momentum, energy -1, is given up to a rotation by
#   w = (1/r13, 1/r23, (q1-q3).(v1-v3), (q2-q3).(v2-v3)).
# State during a flight (the motion between two syzygies): the three sides q1-q3, q2-q1, q2-q3 and their velocities, twelve numbers, then the time. The third side is the sum of the
# two others; keeping it anyway avoids a loss of digits when two bodies are close.
def lift(w):
    r1, r2 = 1/w[0], 1/w[1]; u, v = w[2]*w[0], w[3]*w[1]
    kin = w[0]+w[1]+1/(r1+r2)-1-(u*u+u*v+v*v)/3; c = np.sqrt(kin/(r1*r1+r1*r2+r2*r2)); o = 0*r1
    return np.array([-r1, o, r1+r2, o, r2, o, -u, c*(r1+2*r2), u+v, c*(r1-r2), v, c*(2*r1+r2), o])
def field(y):                                   # Newton's law, in a rescaled time s: dt = U^(-3/2) ds
    ia, ib, ic = ((y[i]**2+y[i+1]**2)**-.5 for i in (0, 2, 4)); g = (ia+ib+ic)**-1.5
    A, B, C = y[0:2]*ia**3, y[2:4]*ib**3, y[4:6]*ic**3
    return np.concatenate([y[6:12], B-C-2*A, A-C-2*B, -A-B-2*C, np.ones_like(y[:1])])*g
area = lambda y: y[0]*y[3]-y[1]*y[2]
darea = lambda y, f: f[0]*y[3]+y[0]*f[3]-f[1]*y[2]-y[1]*f[2]
RK_A, RK_B = DOP853.A, DOP853.B
def step(y, h):                                 # explicit Runge-Kutta, order 8
    k = []
    for i in range(12): k.append(field(y+h*sum(RK_A[i, j]*k[j] for j in range(i) if RK_A[i, j])))
    return y+h*sum(RK_B[i]*k[i] for i in range(12) if RK_B[i])
def flow(w, S, n, watch=False):
    y = lift(w); sign = np.ones(w.shape[1], bool); dmin = 9.
    for i in range(n):
        y = step(y, S/n)
        if watch:
            if i < n-1: sign &= area(y) < 0     # no other syzygy inside the flight
            dmin = min(dmin, np.sqrt(min((y[i]**2+y[i+1]**2).min() for i in (0, 2, 4))))
    return (y, sign, dmin) if watch else y
# arrival at a syzygy with body k in the middle: new local names, then the same four numbers. SIDES[k]: the two sides starting at body k
def arrival(y, k):
    g = np.array([(y[i]**2+y[i+1]**2)**-.5 for i in (0, 2, 4)]); s = np.array([y[i]*y[i+6]+y[i+1]*y[i+7] for i in (0, 2, 4)])
    i, j = SIDES[k].T; n = np.arange(len(k)); return np.array([g[i, n], g[j, n], s[i, n], s[j, n]])
SIDES = np.array([[0, 0], [0, 1], [1, 2], [2, 0]])       # sides 0: 13, 1: 12, 2: 23

# The two symmetries, on the coordinates w and on the types k
R = lambda w: np.array([w[1], w[0], -w[3], -w[2]]); rk = {1: 2, 2: 1, 3: 3}     # time reversal and exchange of bodies 1 and 2
M = lambda w: np.array([w[0], w[1], -w[2], -w[3]])                                # time reversal and reflection
def load():
    D = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'blocks.json'))); B = {}
    for b in 'TFAB':
        k = D[b]['k']; w = [np.array(x) for x in D[b]['w']]; n = len(k)
        if b == 'T': B[b] = (k+[rk[j] for j in k[::-1]], w[:n]+[R(x) for x in w[n:0:-1]], 0)
        if b == 'F': B[b] = (k+[3]+[rk[j] for j in k[::-1]], w+[R(x) for x in w[n:0:-1]], 0)
        if b in 'AB': B[b] = (k+k[::-1], w[:n]+[M(x) for x in w[n:0:-1]], 1)
    return B
def recipe(u):                                  # the three letters, written with the four blocks (Proposition 5 of the paper)
    L3 = 'AF'; L1 = L3+'BF'+L3; S = 'T'*17+'F'; L2 = L3+S+L1+S+L3
    return ''.join({'1': L1, '2': L2, '3': L3}[c] for c in u)
def chain(blocks, B):
    m = 0; K = []; W = []
    for b in blocks:
        k, w, flip = B[b]
        if m: K += [rk[j] for j in k]; W += [R(M(x)) for x in w]
        else: K += k; W += w
        m ^= flip
    assert m == 0; return np.array(K), np.array(W).T
def letters(K):                                 # local names -> true names; the letter is the body now in the middle
    s = [1, 2, 3]; out = []
    for k in K:
        i, j = {1: (0, 2), 2: (1, 2), 3: (0, 1)}[k]; s[i], s[j] = s[j], s[i]; out.append(s[2])
    return out, s
def reduce_cyclic(v):
    r = []
    for a in v:
        if r and r[-1] == a: r.pop()
        else: r.append(a)
    while len(r) > 1 and r[0] == r[-1]: r = r[1:-1]
    return ''.join(map(str, r))

def first_guess(W):                             # length of each flight, in the rescaled time, from the box centres
    ds = .02; y = lift(W); S = np.zeros(W.shape[1]); s = 0.; a0 = area(y); live = np.ones(W.shape[1], bool)
    while live.any():
        idx = np.where(live)[0]; z = step(y[:, idx], ds); a1 = area(z); s += ds; hit = (a1 >= 0) & (s > 1.5*ds)
        S[idx[hit]] = s-ds*a1[hit]/(a1[hit]-a0[idx[hit]]); y[:, idx] = z; a0[idx] = a1; live[idx[hit]] = False
        assert s < 200
    return S
def solve(K, W, n):                             # multiple shooting: unknowns, the state w and the length S of each flight
    N = len(K); S = first_guess(W); one = np.arange(N); nxt = (one+1) % N; h = 1e-30j; best = 9.       # h: complex step, exact derivatives
    r, c = np.meshgrid(range(4), range(4), indexing='ij'); at = 4*one[:, None, None]
    rows = np.concatenate([(at+r).ravel(), np.arange(4*N)]); cols = np.concatenate([(at+c).ravel(), (4*nxt[:, None]+np.arange(4)).ravel()])
    for it in range(20):
        y = flow(W, S, n); f = field(y); a, da = area(y), darea(y, f); E = arrival(y, K); Es = arrival(y+h*f, K).imag/h.imag; J = np.zeros((N, 4, 4))
        err = max(abs(W[:, nxt]-E).max(), abs(a).max()); print('   Newton step %d: closing error %.1e' % (it, err), flush=True)
        if err < 1e-12 or (err < 1e-9 and err > best/4): break
        best = min(best, err)
        for j in range(4):
            d = W+0j; d[j] += h; z = flow(d, S, n); J[:, :, j] = ((arrival(z, K).imag-Es*area(z).imag/da)/h.imag).T
        dW = spsolve(csc_matrix((np.concatenate([J.ravel(), -np.ones(4*N)]), (rows, cols))), (W[:, nxt]-E+Es*a/da).T.ravel()).reshape(N, 4).T; W = W+dW
        for _ in range(3): y = flow(W, S, n); S = S-area(y)/darea(y, field(y))
    return W, S
def save(path, W, y, v, K):                     # every syzygy in one inertial frame, centre of mass at rest at the origin, true names of the bodies
    a = np.where(K == 1, -(y[0]+1j*y[1]), np.where(K == 2, -(y[2]+1j*y[3]), y[4]+1j*y[5]))      # q1-q3 of the next flight, seen from this one
    turn = np.concatenate([[0], np.cumsum(np.angle(-a))]); t = np.concatenate([[0], np.cumsum(y[12])]); s = [1, 2, 3]; z = lift(W); rows = []
    for l, k in enumerate(K):
        r = np.exp(1j*turn[l]); q = {}
        for name, x in zip(s, (((z[0]-z[2])+1j*(z[1]-z[3]))/3, ((z[2]+z[4])+1j*(z[3]+z[5]))/3, -((z[0]+z[4])+1j*(z[1]+z[5]))/3)): q[name] = [x[l]*r]
        for name, x in zip(s, (((z[6]-z[8])+1j*(z[7]-z[9]))/3, ((z[8]+z[10])+1j*(z[9]+z[11]))/3, -((z[6]+z[10])+1j*(z[7]+z[11]))/3)): q[name].append(x[l]*r)
        rows.append([t[l], s[2]]+[c for j in (0, 1) for n in (1, 2, 3) for c in (q[n][j].real, q[n][j].imag)])
        i, j = {1: (0, 2), 2: (1, 2), 3: (0, 1)}[k]; s[i], s[j] = s[j], s[i]
    with open(path, 'w') as f:
        f.write('# period %.17g, rotation after one period %.17g\ntime,middle,x1,y1,x2,y2,x3,y3,vx1,vy1,vx2,vy2,vx3,vy3\n' % (t[-1], turn[-1]))
        for r in rows: f.write('%.17g,%d,' % (r[0], r[1])+','.join('%.17g' % c for c in r[2:])+'\n')
def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('word'); p.add_argument('--steps', type=int, default=128); p.add_argument('--save'); o = p.parse_args(); u = o.word
    if not u or len(u) % 2 or set(u)-set('123'): p.error('the word must be non-empty, of even length, in the letters 1, 2, 3')
    t0 = time.time(); K, W0 = chain(recipe(u), load()); print('word %s: chain of %d flights' % (u, len(K))); W, S = solve(K, W0, o.steps)
    y, sign, dmin = flow(W, S, 2*o.steps, watch=True); E = arrival(y, K); err = abs(E-np.roll(W, -1, 1)).max()
    print('orbit found, at distance %.1e from the box centres' % abs(W-W0).max())
    print('integrated again with twice as many steps: closing error %.1e, area at the syzygies %.1e' % (err, abs(area(y)).max()))
    dot = lambda i, j: y[i]*y[j]+y[i+1]*y[j+1]; mid = np.where(dot(0, 2) > 0, 1, np.where(dot(2, 4) < 0, 2, 3)); v, perm = letters(mid)
    mom = sum(y[i]*y[i+7]-y[i+1]*y[i+6] for i in (0, 2, 4))/3
    print('no other syzygy inside the flights:', bool(sign.all()), '| bodies back to their names:', perm == [1, 2, 3], '| angular momentum %.1e' % abs(mom).max())
    r = reduce_cyclic(v); word = len(r) == len(reduce_cyclic(u)) and reduce_cyclic(u) in r+r
    orbit = err < 1e-6 and abs(area(y)).max() < 1e-6 and bool(sign.all()) and perm == [1, 2, 3] and bool((mid == K).all())
    print('period %.3f, %d syzygies per period, smallest distance between two bodies %.4f' % (y[12].sum(), len(v), dmin))
    print('syzygy word: %s%s' % (''.join(map(str, v[:60])), '...' if len(v) > 60 else '')); print('reduces to %s: %s   (%.0f s)' % (r or 'the empty word', 'as wanted' if word else 'NOT WHAT WAS WANTED', time.time()-t0))
    print('CHECK PASSED' if word and orbit else 'CHECK FAILED: '+('no periodic orbit was found at this precision, try more --steps' if not orbit else 'wrong word'))
    if not (word and orbit): raise SystemExit(1)
    if o.save: save(o.save, W, y, v, K); print('orbit written to', o.save)
if __name__ == '__main__': main()
