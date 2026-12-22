"""Finite cross-checks for the unit cube interface and determinant recovery.

The Python routines test formulas and small examples independently of Lean.
The actual Lean implementation has separate executable guards.
"""
from fractions import Fraction
from random import Random


def bits(n):
    return [(n >> i) & 1 for i in range(n.bit_length())]


def pair(x, y):
    return [b for a in x for b in (1, a)] + [0] + y


def fields(words):
    return [b for w in words for b in [1] + pair(w, [])]


def scalar(z):
    return pair([int(z < 0)] + bits(abs(z)), [1])


def encode(n, rows):
    def row(coeffs, b):
        return pair(fields(map(scalar, coeffs)), scalar(b))
    body = fields(row(a, b) for a, b in rows)
    return pair([1] * n, pair([1] * len(rows), pair([1], body)))


def split(xs):
    k = 0
    out = []
    while xs[k]:
        out.append(xs[k+1])
        k += 2
    return out, xs[k+1:]


def decode(xs):
    def words(body):
        while body:
            assert body[0] == 1
            w, body = split(body[1:])
            yield w

    def integer(w):
        p, d = split(w)
        assert d == [1]
        z = sum(b << i for i, b in enumerate(p[1:]))
        return -z if p[0] else z

    cols, xs = split(xs)
    rows, xs = split(xs)
    radius, xs = split(xs)
    assert radius == [1] and all(cols) and all(rows)
    out = []
    for w in words(xs):
        a, b = split(w)
        coeffs = [integer(v) for v in words(a)]
        assert len(coeffs) == len(cols)
        out.append((coeffs, integer(b)))
    assert len(out) == len(rows)
    return len(cols), out


def size_cap(m, n, e):
    field = 3*e+6
    row = 2*n*(2*field+2)+1+field
    return 2*n+1 + 2*m+1 + 3 + m*(2*row+2)


def bird(a):
    n = len(a)
    if not n:
        return 1
    e = max(abs(v).bit_length() for row in a for v in row)
    x = a
    for t in range(1, n):
        step = []
        for i in range(n):
            suffix = range(i+1, n)
            s = sum(x[k][k] for k in suffix)
            step.append([sum(x[i][k]*a[k][j] for k in suffix) - s*a[i][j]
                         for j in range(n)])
        assert all(abs(v) <= 1 << (t*(1+n+e)+e) for row in step for v in row)
        x = step
    return (-1)**(n-1)*x[0][0]


def gaussian(a):
    n = len(a)
    a = [list(map(Fraction, r)) for r in a]
    det = Fraction(1)
    for i in range(n):
        k = next((k for k in range(i, n) if a[k][i]), None)
        if k is None:
            return 0
        if k != i:
            a[i], a[k] = a[k], a[i]
            det = -det
        det *= a[i][i]
        for j in range(i+1, n):
            c = a[j][i] / a[i][i]
            a[j] = [x-c*y for x, y in zip(a[j], a[i])]
    return det


def check():
    rng = Random(231)
    encodings = determinants = recovered = 0
    for n in range(8):
        for m in range(9):
            for e in [0, 1, 4, 17, 61]:
                def draw():
                    return rng.randint(-(1 << e), 1 << e)
                rows = [([draw() for _ in range(n)], draw()) for _ in range(m)]
                xs = encode(n, rows)
                assert decode(xs) == (n, rows)
                assert len(xs) <= size_cap(m, n, e)
                encodings += 1
                a = [[draw() for _ in range(n)] for _ in range(n)]
                if n >= 2 and m % 4 == 0:
                    a[-1] = a[0]
                assert bird(a) == gaussian(a)
                determinants += 1
                if m < n:
                    continue
                g = [[sum(r[i]*r[j] for r, _ in rows) for j in range(n)]
                     for i in range(n)]
                d = bird(g)
                assert d == gaussian(g)
                determinants += 1
                if not d:
                    continue
                b = [sum(r[i]*z for r, z in rows) for i in range(n)]
                y = []
                for j in range(n):
                    t = [r[:j]+[z]+r[j+1:] for r, z in zip(g, b)]
                    y.append(Fraction(bird(t), d))
                assert all(sum(a*x for a, x in zip(r, y)) == z for r, z in zip(g, b))
                recovered += 1
    print(encodings, "encodings,", determinants, "determinant comparisons,",
          recovered, "nonsingular normal systems")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are checked.")
    check()
