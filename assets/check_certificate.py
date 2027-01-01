# Made by Loia Labs LLC. Credit line only: no copyright claim is made in this file;
# licence terms are in the LICENSE of the record that carries it.
"""Checks a certificate from loialabs.com/check.html without using any of our code.

    python3 check_certificate.py certificate.json

Only the Python standard library, only whole numbers and fractions. It reads the claim
itself, works the polynomial out again, and redoes every step the verdict rests on."""
import json, re, sys
from fractions import Fraction as F
from math import comb


def value(text, x):
    """The claim's own text, worked out at one point x."""
    text = re.sub(r"(\d),(?=\d{3}(\D|$))", r"\1", text)
    for a, b in (("×", "*"), ("·", "*"), ("÷", "/"), ("−", "-"), ("–", "-"), ("**", "^")):
        text = text.replace(a, b)
    text = re.sub("[²³⁴⁵⁶⁷⁸⁹]", lambda m: "^" + str("²³⁴⁵⁶⁷⁸⁹".index(m[0]) + 2), text)
    text = re.sub(r"(\d)\s*%", r"\1/100", text)
    T, i = re.findall(r"\d+\.?\d*|\.\d+|[A-Za-z]|[-+*/^()]", text), 0

    def peek():
        return T[i] if i < len(T) else ""

    def take():
        nonlocal i
        i += 1
        return T[i - 1]

    def total():
        v = product()
        while peek() in ("+", "-") and peek():
            v = v + product() if take() == "+" else v - product()
        return v

    def product():
        v = signed()
        while peek() and peek() not in "+-)^":
            if peek() == "*":
                take(); v *= signed()
            elif peek() == "/":
                take(); v /= signed()
            else:
                v *= power()
        return v

    def signed():
        if peek() == "-":
            take(); return -signed()
        if peek() == "+":
            take(); return signed()
        return power()

    def power():
        t = take()
        if t == "(":
            v = total(); take()
        else:
            v = x if t.isalpha() else F(t)
        if peek() == "^":
            take(); v = v ** int(signed())
        return v

    v = total()
    assert i == len(T), "could not read the claim"
    return v


def at(p, x):
    v = F(0)
    for c in reversed(p):
        v = v * x + c
    return v


def rest(p, q):
    """What is left over when p is divided by q."""
    p = p[:]
    while len(p) >= len(q) and any(p):
        k, f = len(p) - len(q), p[-1] / q[-1]
        p = [c - f * q[j - k] if j >= k else c for j, c in enumerate(p)][:-1]
        while p and not p[-1]:
            p.pop()
    return p


def zeros_between(p, a, b):
    """How many different zeros p has above a and up to b (Sturm, 1829). a and b may not be double zeros."""
    chain = [p, [c * k for k, c in enumerate(p)][1:]]
    while len(chain[-1]) > 1:
        r = rest(chain[-2], chain[-1])
        if not r:
            break
        chain.append([-c for c in r])

    def turns(x):
        s = [v > 0 for v in (at(q, x) for q in chain) if v]
        return sum(u != v for u, v in zip(s, s[1:]))
    return turns(a) - turns(b)


def check(c):
    assert c["format"] == "loialabs-certificate-1", "not one of these certificates"
    a, b = F(c["from"]), F(c["to"])
    assert a < b, "the stretch is empty"
    bits = [s.strip() for s in re.split(r"(<=|>=|<|>|=)", c["claim"].replace("≤", "<=").replace("≥", ">="))]
    todo = list(range(1, len(bits), 2))
    assert todo and c["parts"], "nothing to check"
    assert c["verdict"] == "broken" or len(c["parts"]) == len(todo), "a part of the claim is missing"
    for part in c["parts"]:
        p, sign = [F(v) for v in part["p"]], part["sign"]
        good = (lambda v: v > 0) if sign in "<>" else (lambda v: v >= 0)
        # the polynomial really is the claim's two sides, one taken from the other
        for j in todo:
            left, right = (bits[j - 1], bits[j + 1]) if sign[0] in ">=" else (bits[j + 1], bits[j - 1])
            if bits[j] == sign and all(at(p, x) == value(left, x) - value(right, x) for x in map(F, range(50))):
                todo.remove(j)
                break
        else:
            raise AssertionError("the polynomial is not the one in the claim")
        if c["verdict"] == "broken":
            if "fails_at" in part:
                x = F(part["fails_at"])
                assert a <= x <= b, "the point is outside the stretch"
                v = at(p, x)
                assert v != 0 if sign == "=" else not good(v), "it does not fail there"
                print(f"  fails at {x}: the difference there is {v}")
            else:
                lo, hi = (F(v) for v in part["zero_between"])
                assert sign in "<>" and a <= lo < hi <= b and at(p, lo) and at(p, hi) and zeros_between(p, lo, hi) > 0, "no zero there"
                print(f"  the two sides are equal at a point between {float(lo):.9f} and {float(hi):.9f}")
            return "broken"
        if part.get("identity"):
            assert sign == "=" and not any(p), "the two sides are not the same"
            print("  the two sides are the same polynomial")
        elif "pieces" in part:
            edge = a
            for s in part["pieces"]:
                lo, hi, N = F(s["from"]), F(s["to"]), [F(v) for v in s["numbers"]]
                n = len(N) - 1
                assert lo == edge and lo < hi and n >= len(p) - 1, "the pieces do not join up"
                edge = hi
                for k in range(n + 1):           # n + 1 points fix a polynomial of power n
                    t = F(k, max(n, 1))
                    mix = sum(comb(n, i) * t**i * (1 - t)**(n - i) * N[i] for i in range(n + 1))
                    assert mix == at(p, lo + (hi - lo) * t), "the numbers do not belong to this polynomial"
                assert all(good(v) for v in N), "a number is on the wrong side"
            assert edge == b, "the pieces stop short"
            print(f"  {len(part['pieces'])} piece(s), every number on the right side")
        else:
            assert sign in ("<=", ">="), "a zero breaks a strict claim"
            looks = [F(v) for v in part["never_below_at"]]
            assert looks and all(a <= x <= b and at(p, x) > 0 for x in looks), "a look is not above zero"
            # between two neighbouring marks the sign is then known everywhere
            marks = sorted({a, *looks, b})
            for lo, hi in zip(marks, marks[1:]):
                q = p
                for end in (lo, hi):             # set zeros at the ends aside first
                    while at(q, end) == 0:
                        new = [F(0)] * (len(q) - 1)
                        for k in range(len(q) - 1, 0, -1):
                            new[k - 1] = q[k] + (end * new[k] if k < len(q) - 1 else 0)
                        q = new
                # one zero between two places above zero is a touch. Next to a zero at an end, none is allowed
                assert zeros_between(q, lo, hi) <= (1 if at(p, lo) and at(p, hi) else 0), "a gap nobody looked in"
            print(f"  {part['zeros']} zero(s), and above zero on both sides of each")
    return "proved"


if __name__ == "__main__":
    try:
        cert = json.load(open(sys.argv[1], encoding="utf-8"))
        print(f"claim    {cert['claim']}\nfrom     {cert['from']} to {cert['to']}")
        print(f"CERTIFICATE HOLDS: {check(cert)}")
    except IndexError:
        sys.exit("usage: python3 check_certificate.py certificate.json")
    except (AssertionError, KeyError, ValueError, ZeroDivisionError) as why:
        sys.exit(f"CERTIFICATE FAILS: {why}")
