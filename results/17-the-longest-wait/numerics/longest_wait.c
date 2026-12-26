/* The longest wait between two alignments, looked for by computer.
   For three given masses, the program throws random motions with zero angular momentum, follows each one to its
   next alignment and back to its previous one, and compares the wait with the lifetime of Lagrange's equilateral
   triangle at the same energy. Then it climbs from the best motion to better ones.

   gcc -O3 -o longest_wait longest_wait.c -lm
   ./longest_wait 1 1 1        climbs to 1.00000 and stops there: this is the theorem
   ./longest_wait 1 1 2        climbs above 1: for unequal masses the triangle is no longer the slowest

   This is an ordinary computation, not a proof. The proof is in ../coq. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static double m[3], M, M2, step = 0.02;               /* masses, their sum, the sum of their products two by two */

static unsigned long long seed = 88172645463325252ULL;
static double uniform(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return (seed >> 11) * (1.0 / 9007199254740992.0); }
static double gauss(void) { return sqrt(-2 * log(uniform() + 1e-300)) * cos(2 * M_PI * uniform()); }

/* a state: x1 y1 x2 y2 x3 y3, then the velocities in the same order. Newton's law; returns the smallest distance */
static double newton(const double *s, double *d) {
    double least = 1e9;
    for (int i = 0; i < 6; i++) { d[i] = s[6 + i]; d[6 + i] = 0; }
    for (int i = 0; i < 3; i++) for (int j = i + 1; j < 3; j++) {
        double X = s[2 * j] - s[2 * i], Y = s[2 * j + 1] - s[2 * i + 1], r = hypot(X, Y), k = 1 / (r * r * r);
        if (r < least) least = r;
        d[6 + 2 * i] += m[j] * k * X; d[7 + 2 * i] += m[j] * k * Y;
        d[6 + 2 * j] -= m[i] * k * X; d[7 + 2 * j] -= m[i] * k * Y;
    }
    return least;
}
static double area(const double *s) { return (s[2] - s[0]) * (s[5] - s[1]) - (s[3] - s[1]) * (s[4] - s[0]); }
static double minus_energy(const double *s) {
    double K = 0, U = 0;
    for (int i = 0; i < 3; i++) K += 0.5 * m[i] * (s[6 + 2 * i] * s[6 + 2 * i] + s[7 + 2 * i] * s[7 + 2 * i]);
    for (int i = 0; i < 3; i++) for (int j = i + 1; j < 3; j++) U += m[i] * m[j] / hypot(s[2 * i] - s[2 * j], s[2 * i + 1] - s[2 * j + 1]);
    return U - K;
}
/* time to the next alignment (way = 1) or since the previous one (way = -1); -1 if it is longer than limit */
static double time_to_alignment(const double *start, double way, double limit) {
    double s[12], a[12], b[12], c[12], d[12], z[12], t = 0;
    memcpy(s, start, sizeof s);
    while (t < limit) {
        double r = newton(s, a), h = step * sqrt(r * r * r / M), H = way * h;
        for (int i = 0; i < 12; i++) z[i] = s[i] + H / 2 * a[i];
        newton(z, b);
        for (int i = 0; i < 12; i++) z[i] = s[i] + H / 2 * b[i];
        newton(z, c);
        for (int i = 0; i < 12; i++) z[i] = s[i] + H * c[i];
        newton(z, d);
        for (int i = 0; i < 12; i++) z[i] = s[i] + H / 6 * (a[i] + 2 * b[i] + 2 * c[i] + d[i]);
        double before = area(s), after = area(z);
        if (before * after <= 0) return t + h * before / (before - after);
        memcpy(s, z, sizeof s); t += h;
    }
    return -1;
}
/* centre of mass at rest at the origin, zero angular momentum */
static void prepare(double *s) {
    double c[4] = {0}, J = 0, I = 0;
    for (int i = 0; i < 3; i++) for (int k = 0; k < 2; k++) { c[k] += m[i] * s[2 * i + k] / M; c[2 + k] += m[i] * s[6 + 2 * i + k] / M; }
    for (int i = 0; i < 3; i++) for (int k = 0; k < 2; k++) { s[2 * i + k] -= c[k]; s[6 + 2 * i + k] -= c[2 + k]; }
    for (int i = 0; i < 3; i++) { J += m[i] * (s[2 * i] * s[7 + 2 * i] - s[2 * i + 1] * s[6 + 2 * i]); I += m[i] * (s[2 * i] * s[2 * i] + s[2 * i + 1] * s[2 * i + 1]); }
    for (int i = 0; i < 3; i++) { s[6 + 2 * i] += J / I * s[2 * i + 1]; s[7 + 2 * i] -= J / I * s[2 * i]; }
}
/* the wait around the state s, compared with the lifetime of Lagrange's triangle at the same energy */
static double ratio(double *s) {
    prepare(s);
    double h = minus_energy(s);
    if (h < 1e-3) return 0;
    double life = M_PI / sqrt(2) * pow(M2 / h, 1.5) / sqrt(M), a = time_to_alignment(s, 1, 4 * life), b = a < 0 ? -1 : time_to_alignment(s, -1, 4 * life);
    return b < 0 ? 0 : (a + b) / life;
}
int main(int argc, char **argv) {
    for (int i = 0; i < 3; i++) m[i] = argc > 3 ? atof(argv[1 + i]) : 1;
    int n = argc > 4 ? atoi(argv[4]) : 20000;
    M = m[0] + m[1] + m[2]; M2 = m[0] * m[1] + m[0] * m[2] + m[1] * m[2];
    double best = 0, state[12] = {0}, s[12];
    for (int k = 0; k < n; k++) {
        for (int i = 0; i < 6; i++) s[i] = k % 2 ? gauss() : 0.3 * gauss() + (i % 2 ? sin(M_PI * 2 / 3 * (i / 2)) : cos(M_PI * 2 / 3 * (i / 2)));
        double w = uniform();
        for (int i = 6; i < 12; i++) s[i] = w * gauss();
        double q = ratio(s);
        if (q > best) { best = q; memcpy(state, s, sizeof s); }
    }
    printf("masses %g %g %g\nlongest wait / life of the triangle, %d random motions: %.4f\n", m[0], m[1], m[2], n, best);
    for (int k = 0, stuck = 0; k < n; k++) {
        double size = 0.2 * pow(0.997, stuck);
        if (size < 1e-4) { stuck = 0; size = 0.05; }
        memcpy(s, state, sizeof s);
        for (int i = 0; i < 12; i++) s[i] += size * gauss();
        double q = ratio(s);
        if (q > best) { best = q; memcpy(state, s, sizeof s); } else stuck++;
    }
    step = 0.004;
    memcpy(s, state, sizeof s);
    printf("after climbing: %.5f   (checked again with a step five times smaller: %.5f)\n", best, ratio(s));
    return 0;
}
