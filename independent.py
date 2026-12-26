"""A second 21-sample certificate, checked from the measurement definition.

The integer data below suffice. To find them, alternate projections of a
real symmetric matrix onto the zero-data subspace and onto matrices with
all but their least eigenvalue >= 1, favoring a positive diagonal sum on
indices divisible by 5. Round scaled partial sums along diagonals, then
difference them. Each measured interval with zero sum stays zero. Choose
z near a multiple of the bottom eigenvector. No search is used below.
"""

z = [-9, -4, 6, -6, 5, -3, 3, 3, -12, -8, 3, -3, 5, -5, 4, -2, -7, 7, 1, -10, -5]
# Integer H, one upper diagonal per line, starting with the main diagonal.
diags = [list(map(int, row.split())) for row in """
0 5 -3 -5 -1 4 4 6 -23 2 11 3 -5 -5 0 7 14 -8 14 -22 2
-18 3 8 6 1 3 -4 10 -27 0 5 4 7 6 -1 -16 18 -6 0 -12
18 -6 -8 -4 -4 0 6 7 9 -4 -4 -5 -6 -3 13 1 -14 21 -7
-13 8 5 3 -3 -7 3 -9 -15 9 3 5 4 -12 -6 9 -14 14
6 -6 -2 4 13 -10 1 1 17 -10 -4 -5 9 10 -5 -9 0
0 1 -6 -15 15 5 5 -4 -15 10 4 2 -10 3 13 -8
10 4 15 -12 -7 -3 -3 4 10 -11 5 8 -1 -15 8
5 -12 7 5 6 4 3 -3 0 -5 -5 -5 14 -9
-25 0 0 -7 -8 -4 -2 2 -35 16 -3 -7 7
-33 0 6 9 7 2 0 4 19 -3 8 0
14 -2 -8 -8 -4 0 9 -6 13 -18 8
-10 4 7 5 1 -7 -4 1 -33 -9
15 -4 -6 -2 13 5 -5 8 -22
-14 5 3 -14 -9 2 8 1
8 -5 11 10 -3 -8 7
-2 -3 -10 4 14 -3
-23 8 -3 -17 8
17 -1 15 -10
5 -9 10
-26 -4
-14
""".strip().splitlines()]
I = range(21)


def require(condition):
    if not condition:
        raise ArithmeticError("invalid certificate")


def positive(a):
    # Newton identities for det(I + t A). Positive coefficients exclude
    # negative eigenvalues, and the leading coefficient excludes zero.
    b = [[int(i == j) for j in I] for i in I]
    for k in range(1, 22):
        ab = [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]
        e, rem = divmod(sum(ab[i][i] for i in I), k)
        require(rem == 0 and e > 0)
        b = [[e*(i == j)-ab[i][j] for j in I] for i in I]


def test(s):
    require(len(z) == 21 and list(map(len, diags)) == list(range(21, 0, -1)))
    f = [s if i % 5 == 0 else 1 for i in I]
    x = [2*z[i]//f[i] for i in I]  # twice the signal
    y = [[x[i]*x[j] + 4*diags[abs(i-j)][min(i,j)]//(f[i]*f[j])
          for j in I] for i in I]  # four times the competitor
    require(min(map(abs, x)) == 2 and max(map(abs, x)) == 24)
    require(sum(a*a for a in x) == 4*(741 if s == 1 else 645))
    gain = sum(x[i]**2-y[i][i] for i in I)
    require(gain == (0 if s == 1 else 72))
    positive([[2*y[i][j]-(i == j) for j in I] for i in I])  # 8Y - I

    # Multiply the two Fourier polynomials in opposite directions.
    # Degree <= 18 after clearing negative powers. Test at 19 points.
    w = [s, 1, 1, 1, 1]*2
    for r in range(6):
        taps = [(5*r-k, k) for k in range(10) if 0 <= 5*r-k < 21]
        for t in range(1, 20):
            a = sum(x[i]*w[k]*t**k for i, k in taps)
            b = sum(x[i]*w[k]*t**(9-k) for i, k in taps)
            require(a*b == sum(y[i][j]*w[k]*w[l]*t**(9+k-l)
                               for i, k in taps for j, l in taps))
    print("N = 21, weight", s, "all frequencies, 8Y - I PD, saving", gain//4)


if __name__ == "__main__":
    test(1)
    test(2)
