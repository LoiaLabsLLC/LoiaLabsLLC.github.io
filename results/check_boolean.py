# Made by Loia Labs LLC. Credit line only: no copyright claim is made in this file;
# licence terms are in the LICENSE of the record that carries it.
"""The least number of product terms in a two-level circuit, proved by one fraction. No solver is used.

    python3 check_boolean.py

A two-level circuit is a row of AND gates (the product terms) feeding one OR gate for each output. A term may be shared.
The proof that no circuit has fewer terms than ours:
  1. give a weight to every (input, output) pair where the output must be 1;
  2. check that no term a circuit could contain collects more than 1 in all;
  3. then a circuit of k terms collects at most k, and it must collect every weight. So k is at least their sum.
Terms come whole, so a sum of 241/2 means at least 121. A circuit with 121 is in boolean_certs.json, and is checked here too.
Python's standard library only. The weights were found with a solver once; checking them needs none."""
import json, os, sys
from fractions import Fraction as F

S1 = [14, 4, 13, 1, 2, 15, 11, 8, 3, 10, 6, 12, 5, 9, 0, 7, 0, 15, 7, 4, 14, 2, 13, 1, 10, 6, 12, 11, 9, 5, 3, 8,
      4, 1, 14, 8, 13, 6, 2, 11, 15, 12, 9, 7, 3, 10, 5, 0, 15, 12, 8, 2, 4, 9, 1, 7, 5, 11, 3, 14, 10, 0, 6, 13]


def table(n, m, f):
    """For each output, the set of inputs where it is 1, as one whole number with a bit for each input."""
    return n, m, [sum(1 << x for x in range(1 << n) if f(x) >> o & 1) for o in range(m)]


TABLES = {"MUL4x4": lambda: table(8, 8, lambda x: (x & 15) * (x >> 4)),                                    # two 4-bit numbers in, their product out
          "DES_S1": lambda: table(6, 4, lambda x: S1[((x >> 5) << 1 | x & 1) * 16 + (x >> 1 & 15)])}     # the first S-box of DES


def points(n, val, free):
    """The inputs a term accepts: val on its fixed places, anything on its free ones."""
    out, bits = [val], [b for b in range(n) if free >> b & 1]
    for b in bits:
        out += [x | 1 << b for x in out]
    return out


def primes(n, m, on):
    """Every term worth considering: it serves as many outputs as it can, and cannot be widened without losing one."""
    def outs(val, free):
        s = sum(1 << x for x in points(n, val, free))
        return sum(1 << o for o in range(m) if s & ~on[o] == 0)
    P, full = [], (1 << n) - 1
    for free in range(1 << n):
        fixed = [b for b in range(n) if not free >> b & 1]
        for k in range(1 << len(fixed)):
            val = sum(1 << b for i, b in enumerate(fixed) if k >> i & 1)
            o = outs(val, free)
            if o and all(outs(val & ~(1 << b), free | 1 << b) != o for b in fixed):
                P.append((val, free, o))
    return P


def check(name, C, say):
    n, m, on = TABLES[name](); P = primes(n, m, on); den = C["den"]
    need = {(x, o) for o in range(m) for x in range(1 << n) if on[o] >> x & 1}
    w = {(x, o): F(k, den) for x, o, k in C["w"]}
    say(f"{name}: every weight sits on a pair that must be 1, and none is below zero", set(w) <= need and all(v > 0 for v in w.values()))
    got = lambda val, free, o: sum(w.get((x, q), 0) for x in points(n, val, free) for q in range(m) if o >> q & 1)
    worst = max(got(*p) for p in P)
    say(f"{name}: {len(P)} candidate terms, and none collects more than 1 (the most is {worst})", worst <= 1)
    total = sum(w.values()); least = -(-total.numerator // total.denominator)
    say(f"{name}: the weights add to {total}, so at least {least} terms", (str(total), least) == (C["sum"], C["least"]))
    cover = [tuple(t) for t in C["cover"]]
    fits = all(val & free == 0 and o and all(sum(1 << x for x in points(n, val, free)) & ~on[q] == 0 for q in range(m) if o >> q & 1) for val, free, o in cover)
    done = {(x, q) for val, free, o in cover for x in points(n, val, free) for q in range(m) if o >> q & 1}
    say(f"{name}: our circuit has {len(cover)} terms, each one allowed, and it gets every output right", fits and done == need and len(set(cover)) == len(cover) == least)
    # the tests this must fail
    say(f"{name}: with one term taken out, an output goes wrong", all({(x, q) for val, free, o in cover[:i] + cover[i + 1:] for x in points(n, val, free) for q in range(m) if o >> q & 1} != need for i in range(len(cover))))
    tight = next(p for p in P if got(*p) == 1); x0 = points(n, tight[0], tight[1])[0]; q0 = next(q for q in range(m) if tight[2] >> q & 1)
    w[(x0, q0)] = w.get((x0, q0), 0) + F(1, den)
    say(f"{name}: with one weight raised by 1/{den}, a term collects more than 1 and the proof is refused", got(*tight) > 1)


if __name__ == "__main__":
    bad = 0

    def say(text, ok):
        global bad
        bad += not ok
        print("PASS" if ok else "FAIL", text)

    D = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "boolean_certs.json")))
    for name in TABLES:
        check(name, D[name], say)
    print("ALL PASS" if not bad else f"{bad} FAILED")
    sys.exit(bool(bad))
