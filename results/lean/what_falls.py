# Made by Loia Labs LLC. Credit line only: no copyright claim is made in this file;
# licence terms are in the LICENSE of the record that carries it.
"""Which lemmas hold up the theorem in LRI.lean, and what falls when one is pulled.

    python3 what_falls.py                    the count
    python3 what_falls.py LRT.up_12          what rests on that lemma

Reads the Lean file as text and looks, in each proof, for the names of other lemmas. Python's standard library only."""
import json, os, re, sys

T = r"[A-Za-z_\u0370-\uFFFF][\w\u2070-\u209C!?'.\u00b9\u00b2\u00b3]*"
K = re.compile(r"(?m)^[ \t]*(?:(namespace)\s+(\S+)|((?:noncomputable[ \t]+)?section\b|mutual\b).*|(end)\b[ \t]*\S*[ \t]*$|open\s+([^\n]+?)(?:\s+in)?[ \t]*$"
               r"|(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec)\s+)*(theorem|lemma|def|abbrev|instance)\s+(\S+)"
               r"|(?:#\S+|variable|example|set_option|macro|syntax|elab|run_cmd)\b.*)")


def read(path):
    """Every declaration: its full name, kind, namespaces, opened namespaces, and where its text starts and ends."""
    s, blank = open(path, encoding="utf-8").read(), lambda m: re.sub(r"[^\n]", " ", m.group(0))
    c = re.sub(r"--[^\n]*", blank, re.sub(r"/-.*?-/", blank, s, flags=re.S))
    st, ops, dec, live = [], [[]], [], False
    for m in K.finditer(c):
        if live:
            dec[-1]["z"], live = m.start(), False
        if m.group(1):
            st.append(m.group(2)); ops.append([])
        elif m.group(3):
            st.append(None); ops.append([])
        elif m.group(4):
            if st:
                st.pop(); ops.pop()
        elif m.group(5):
            ops[-1] += m.group(5).split()
        elif m.group(6):
            ns = [x for x in st if x]
            dec.append(dict(n=".".join(ns + [m.group(7)]), th=m.group(6) in ("theorem", "lemma"), ns=ns, op=[o for L in ops for o in L], s=m.start(6), a=m.end(), z=len(c))); live = True
    return c, dec


def links(c, dec):
    """For each declaration, the earlier ones its text names. A name the proof uses for something of its own is not counted."""
    at, out = {d["n"]: i for i, d in enumerate(dec)}, []
    def find(tok, d):
        p = tok.strip(".").split(".")
        for L in range(len(p), 0, -1):
            q = ".".join(p[:L])
            for r in [".".join(d["ns"][:k] + [q]) for k in range(len(d["ns"]), -1, -1)] + [o + "." + q for o in d["op"]]:
                if r in at:
                    return at[r]
    for i, d in enumerate(dec):
        x, u = c[d["a"]:d["z"]], set()
        for t in set(re.findall(T, x)):
            j = find(t, d)
            if j is None or j >= i or j in u:
                continue
            b = re.escape(dec[j]["n"].split(".")[-1])
            own = re.search(r"(?:\b(?:have|set|let|fun|intro|intros|rintro|rcases|obtain|with|case|next)|λ|∀|∃)\s[^\n:=,]*(?<![\w.])" + b + r"(?![\w'.])", x) or re.search(r"[({]\s*(?:[\w']+\s+)*" + b + r"(?:\s+[\w']+)*\s*:(?!=)", x)
            if not own:
                u.add(j)
        out.append(u)
    return out


def under(top, E):
    seen, q = {top}, [top]
    while q:
        for j in E[q.pop()]:
            if j not in seen:
                seen.add(j); q.append(j)
    return seen


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    c, dec = read(os.path.join(os.path.dirname(os.path.abspath(__file__)), "LRI.lean"))
    E = links(c, dec); top = next(i for i, d in enumerate(dec) if d["n"] == "LRT.cornerLR"); S = under(top, E); lem = [i for i in sorted(S) if dec[i]["th"]]
    # lemma to lemma, straight or through a definition
    def lemmas(i, seen=()):
        r = set()
        for j in E[i]:
            r |= {j} if dec[j]["th"] else lemmas(j)
        return r
    P = {i: lemmas(i) for i in lem}; lev = {}
    for i in lem:
        lev[i] = 1 + max([lev[j] for j in P[i]], default=-1)
    order = sorted(lem, key=lambda i: (lev[i], i)); num = {i: k for k, i in enumerate(order)}
    if "--js" in sys.argv:   # the picture on loialabs.com
        print("// Made by Loia Labs LLC. Credit line only: no copyright claim is made in this file;\n// licence terms are in the LICENSE of the record that carries it.\n// written by results/lean/what_falls.py --js: the lemmas under LRT.cornerLR in LRI.lean, lowest first; for each, the ones its proof names, and its height\nconst LEAN = " + json.dumps(dict(n=[dec[i]["n"] for i in order], p=[sorted(num[j] for j in P[i]) for i in order], h=[lev[i] for i in order]), separators=(",", ":"), ensure_ascii=False) + ";\nif (typeof module !== 'undefined') module.exports = LEAN;")
        sys.exit()
    print(f"{sum(d['th'] for d in dec)} theorems and lemmas in the file; {len(lem) - 1} of them hold up {dec[top]['n']}")
    for a in args:
        i = next((i for i in lem if dec[i]["n"] == a), None)
        if i is None:
            print(a, "does not hold up the theorem"); continue
        down = {i}
        for k in order:
            if P[k] & down:
                down.add(k)
        print(f"pull {a}: {len(down) - 1} fall with it, {dec[top]['n']} " + ("among them" if top in down else "not among them"))
