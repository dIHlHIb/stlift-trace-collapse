"""Verify three real examples by exact lifted autocorrelations."""
from fractions import Fraction as Q
from math import gcd


def check(b):
    if not b:
        raise ArithmeticError("verification failed")


def positive(matrix):
    # Sylvester's criterion by fraction-free elimination on a common scale.
    d = 1
    for row in matrix:
        for x in row:
            d = d*x.denominator//gcd(d, x.denominator)
    a = [[int(x*d) for x in row] for row in matrix]
    prev = 1
    for k in range(len(a)):
        p = a[k][k]
        check(p > 0)
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                a[i][j], rem = divmod(p*a[i][j]-a[i][k]*a[k][j], prev)
                check(rem == 0)
        prev = p


def verify(x, w, y, strict):
    # Directly flip, shift and zero-pad the published window.
    n, W, L = len(x), len(w), len(w)//2
    check(all(x) and all(w) and 2*W <= n and W == 2*L)
    check(len(y) == n and all(len(row) == n for row in y))
    check(y == list(map(list, zip(*y))))
    positive(y)
    gain = sum(v*v-y[i][i] for i, v in enumerate(x))
    check(gain > 0 if strict else gain == 0)
    for r in range((n+W-2)//L+1):
        win = [w[r*L-i] if 0 <= r*L-i < W else 0 for i in range(n)]
        for d in range(W):
            check(sum(win[i]*win[i+d]*(y[i][i+d]-x[i]*x[i+d])
                      for i in range(n-d)) == 0)
    if n == 29:
        check(Q(39,10) < gain < Q(4))
    else:
        check(n == 21 and gain == (Q(30603,200000) if strict else 0))
    print("N =", n, "PD and equal data, trace saving", gain if n == 21 else "in (3.9,4)")


def small(scale):
    L, n, t = 5, 21, Q(1, 10)
    pulse = [Q(0)]*n
    pulse[::4] = [t*t, t, Q(1), t, t*t, Q(0)]
    y = [[Q(0)]*n for i in range(n)]
    y[0][0] = t**4
    for i, (u, c) in enumerate(zip([t, 1, t, t*t], [t**3, t-t**3, t**3, 0])):
        a = 1+i*L
        for j in range(a, a+L):
            y[j][j] = Q(u*u, L)
        y[a][a+4] = y[a+4][a] = c
    z = [u or Q(1, 10**9) for u in pulse]
    f = [scale if i % L == 0 else 1 for i in range(n)]
    for i in range(n):
        for j in range(n):
            y[i][j] = Q(y[i][j]+z[i]*z[j]-pulse[i]*pulse[j], f[i]*f[j])
    verify([u/s for u, s in zip(z, f)], f[:2*L], y, scale > 1)


def multiscale():
    # Four full blocks. All signal entries are one. R is position Q in the paper.
    L, T, P, R, t = 7, 4, 3, 4, Q(1, 1000)
    S = [1, 2, 5, 7]
    n = T*L+1
    diff = {j-i: (i, j) for i in S for j in S}
    check(set(diff) == set(range(1-L, L)))
    a = [Q(1) if j == P else t**(2 if j in S else 20) for j in range(1,L+1)]
    b = [t**(5 if j == R else 6 if j in S else 20) for j in range(1,L+1)]
    def idx(r, j):
        return (r-1)*L+j
    active = {0} | {idx(r,j) for r in range(1,T+1) for j in S+[P,R]}
    end = idx(T,R)
    leaders = {idx(r,P) for r in range(1,T+1)} | {0, end}
    D = n*len(leaders)+1
    theta = Q(1, 10*n*D)
    y = [[Q(int(i in active and j in active)) for j in range(n)] for i in range(n)]
    for i in range(n):
        if i not in active:
            y[i][i] = theta
        elif i not in leaders:
            y[i][i] += D*theta
        else:
            for j in leaders-{i}:
                y[i][j] -= theta

    def error(r,d):
        c = {}
        for j in range(1,L+1):
            for i,v in [(idx(r,j),a[j-1]), (idx(r-1,j),b[j-1])]:
                if 0 <= i < n:
                    c[i] = v
        return sum(v*c[i+d]*(1-y[i][i+d]) for i,v in c.items() if i+d in c)

    # Two equations on the last two leaders after forward substitution.
    for r in range(1,T):
        i = idx(r,P)
        y[i][i] += error(r,0)
    u, v = error(T,0), error(T+1,0)
    den = b[R-1]**2-a[R-1]**2*b[P-1]**2
    y[end][end] += (v-b[P-1]**2*u)/den
    i = idx(T,P)
    y[i][i] += error(T,0)

    def correct(i,j,amount):
        y[i][j] += amount
        y[j][i] += amount
    for d in range(1,L):
        i,j = diff[d]
        correct(i,j,error(1,d)/t**4)
        correct(idx(T,i),idx(T,j),error(T+1,d)/t**12)
    for r in range(2,T+1):
        for d in range(1,2*L):
            i,j = diff[d-L]
            correct(idx(r-1,i),idx(r,j),error(r,d)/t**8)
    verify([Q(1)]*n, (b+a)[::-1], y, True)


if __name__ == "__main__":
    small(1)
    small(2)
    multiscale()
