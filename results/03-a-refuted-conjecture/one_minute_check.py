"""One-minute check of result III. Needs numpy and scipy.

Three equal masses, zero angular momentum. The motion is free of collisions, periodic up to a
rotation, and its syzygies over one period are 1 2 3 3 2 3 3 2. Without the doubled letters, 1 2
remains: a tight binary class, which Conjecture 1 of R. Montgomery's "Blow-up, homotopy and existence
for periodic solutions of the planar three-body problem" excludes.

This is an ordinary integration, not a proof. The proof is in coq/, a second one in interval/."""
import numpy as np
from scipy.integrate import solve_ivp

x = [-0.963614636030, 1.0, -1.0]                         # the three bodies start on the x axis
vy = [5.384223787776, -0.097953471106, -5.286270316670]  # velocities along y; masses 1, G = 1
period = 3379.1518


def newton(t, s):
    q, a = s[:6].reshape(3, 2), np.zeros((3, 2))
    for i in range(3):
        for j in range(3):
            if i != j:
                d = q[j] - q[i]
                a[i] += d / np.dot(d, d) ** 1.5
    return np.concatenate([s[6:], a.ravel()])


def area(t, s):
    """Twice the signed area: zero exactly when the three bodies are aligned."""
    (x1, y1), (x2, y2), (x3, y3) = s[:6].reshape(3, 2)
    return (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1)


def sides(s):
    """Lengths of the sides opposite to bodies 1, 2, 3."""
    q = s[:6].reshape(3, 2)
    return [np.linalg.norm(q[1] - q[2]), np.linalg.norm(q[2] - q[0]), np.linalg.norm(q[0] - q[1])]


start = np.array([x[0], 0, x[1], 0, x[2], 0, 0, vy[0], 0, vy[1], 0, vy[2]])
run = solve_ivp(newton, (0, period), start, method="DOP853", rtol=1e-13, atol=1e-14, events=area)
print("angular momentum:       %.0e" % sum(a * b for a, b in zip(x, vy)))
# on a line, the body in the middle faces the longest side
print("syzygies:              ", *[1 + int(np.argmax(sides(s))) for s in run.y_events[0]])
print("sides at the start:    ", *["%.2f" % a for a in sides(start)])
print("sides after one period:", *["%.2f" % a for a in sides(run.y[:, -1])])
