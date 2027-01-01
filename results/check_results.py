# Made by Loia Labs LLC. Credit line only: no copyright claim is made in this file;
# licence terms are in the LICENSE of the record that carries it.
"""Three of the results on loialabs.com/results.html, checked again in exact fractions.

    python3 check_results.py

Only the Python standard library. A sequence can be the moments of a positive weight on the line only if
every square table of its terms, a[i + j], has a determinant that is not below zero. One that is below zero ends it."""
import sys
from fractions import Fraction as F
from math import comb


def first_bad_size(a):
    """Size of the first table with a determinant at or below zero (Chebyshev's algorithm), or None."""
    M = len(a) // 2
    old, now, al, b = [F(0)] * len(a), a[:], a[1] / a[0], F(0)
    for k in range(1, M):
        new = [F(0)] * len(a)
        for j in range(k, 2 * M - k):
            new[j] = now[j + 1] - al * now[j] - b * old[j]
        if new[k] <= 0:
            return k + 1
        al, b = new[k + 1] / new[k] - now[k] / now[k - 1], new[k] / now[k - 1]
        old, now = now, new
    return None


def det(m):
    """Plain expansion along the top row: a second way, for small tables."""
    return m[0][0] if len(m) == 1 else sum((-1) ** j * m[0][j] * det([r[:j] + r[j + 1:] for r in m[1:]]) for j in range(len(m)))


cubes = lambda x, N: [sum(F(comb(n, k) ** 3) * x ** k for k in range(n + 1)) for n in range(N)]
apery = lambda x, N: [sum(F((comb(n, k) * comb(n + k, k)) ** 2) * x ** k for k in range(n + 1)) for n in range(N)]


def rows(x, y, q, N):
    """Row sums of the triangle JS(n, k) = JS(n-1, k-1) + (x k^2 + y k) JS(n-1, k)."""
    r, out = [F(1)], [F(1)]
    for n in range(1, N):
        r = [(r[k - 1] if k else 0) + ((x * k * k + y * k) * r[k] if k < n else 0) for k in range(n + 1)]
        out.append(sum(c * q ** k for k, c in enumerate(r)))
    return out


if __name__ == "__main__":
    bad = 0

    def say(name, ok):
        global bad
        bad += not ok
        print("PASS" if ok else "FAIL", name)

    a = rows(F(1, 10), F(0), F(1), 5)
    d = det([[a[i + j] for j in range(3)] for i in range(3)])
    say(f"the 2018 conjecture: nine numbers from {', '.join(map(str, a))} give {d}", d == F(-7, 250))
    d0 = [det([[v[i + j] for j in range(3)] for i in range(3)]) for v in (rows(F(1, 10), F(0), F(k, 10), 5) for k in (2, 3, 4))]
    say(f"above zero at q = 2/10, zero at 3/10, below at 4/10: {', '.join(map(str, d0))}", d0[0] > 0 == d0[1] > d0[2])
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    for name, f, grid, live in (("cubes", cubes, [F(k, 20) for k in range(10, 31)], {F(1)}), ("Apery", apery, [F(k, 20) for k in range(1, 22)], {F(1, 4), F(1), F(21, 20)})):
        got = {x: first_bad_size(f(x, 2 * top)) for x in grid}
        print(name, {str(x): v for x, v in got.items()})
        say(f"{name}: no number that should survive has broken by size {top}", all(got[x] is None for x in live))
        say(f"{name}: a second method agrees on every size up to 7", all(det([[f(x, 2 * v)[i + j] for j in range(v)] for i in range(v)]) < 0 < det([[f(x, 2 * v)[i + j] for j in range(v - 1)] for i in range(v - 1)]) for x, v in got.items() if v and v <= 7))
    print("ALL PASS" if not bad else f"{bad} FAILED")
    sys.exit(bool(bad))
