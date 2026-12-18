#!/usr/bin/env python3
"""Search for a certificate tree proving: unitary perfect n with v2(n)=a is in {6,60,90,87360}.
Mirrors the checker in Erdos1052UnitaryPerfect/Checker.lean. Usage: erdos1052_search.py [--lean]"""
import sys
from math import isqrt
sys.setrecursionlimit(100000)
SOLS = {6, 60, 90, 87360}

def factor(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f

def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def next_undecided(keys):
    p = 2
    while True:
        if is_prime(p) and p not in keys:
            return p
        p += 1

stats = {"nodes": 0, "maxdepth": 0}

def search(fixed, opens, excl, depth=0):
    """fixed: dict p->e (e>=1), opens: dict p->E, excl: set. returns cert as nested tuple"""
    stats["nodes"] += 1
    stats["maxdepth"] = max(stats["maxdepth"], depth)
    if depth > 400:
        raise RuntimeError("too deep %r %r %r" % (fixed, opens, excl))
    keys = set(fixed) | set(opens) | excl
    D = 1
    Q = 1
    for p, e in fixed.items():
        D *= p ** e + 1
        Q *= p ** e
    a = fixed.get(2, 0)
    if D > 2 * Q:
        return ("big",)
    if D == 2 * Q:
        assert Q in SOLS, Q
        return ("sol",)
    Dp = D * 2 ** len(opens)
    fD = factor(Dp)
    for r, v in sorted(fD.items()):
        ext = 1 if r == 2 else 0
        if r in fixed and v > fixed[r] + ext:
            return ("div", r, fixed[r] + ext + 1, isqrt(r))
        if r in excl and v > ext:
            return ("div", r, ext + 1, isqrt(r))
    # small leaf
    B = next_undecided(keys)
    k = a + 1 - fD.get(2, 0)
    assert k >= 0
    lhs = D * (B + 1) ** k
    rhs = 2 * Q * B ** k
    for p, E in opens.items():
        lhs *= p ** E + 1
        rhs *= p ** E
    if lhs < rhs:
        return ("small", B, k)
    # forced splits
    for r, v in sorted(fD.items()):
        if r == 2:
            continue
        if r not in keys:
            return do_split(r, fixed, opens, excl, depth)
        if r in opens and opens[r] < v:
            return do_split(r, fixed, opens, excl, depth)
    # heuristic
    cands = [(p ** E, p) for p, E in opens.items()] + [(B, B)]
    _, p = min(cands)
    return do_split(p, fixed, opens, excl, depth)

def do_split(p, fixed, opens, excl, depth):
    if p in opens:
        E = opens[p]
        o2 = dict(opens); del o2[p]
        f2 = dict(fixed); f2[p] = E
        c1 = search(f2, o2, excl, depth + 1)
        o3 = dict(opens); o3[p] = E + 1
        c2 = search(fixed, o3, excl, depth + 1)
    else:
        c1 = search(fixed, opens, excl | {p}, depth + 1)
        o3 = dict(opens); o3[p] = 1
        c2 = search(fixed, o3, excl, depth + 1)
    return ("split", p, c1, c2)

def to_lean(c):
    out = []
    stack = [c]
    # iterative prefix print
    def go(c):
        t = c[0]
        if t == "big": return ".big"
        if t == "sol": return ".sol"
        if t == "div": return "(.div %d %d %d)" % c[1:]
        if t == "small": return "(.small %d %d)" % c[1:]
        return "(.split %d %s %s)" % (c[1], go(c[2]), go(c[3]))
    return go(c)

if __name__ == "__main__":
    certs = {}
    for a in range(0, 7):
        stats["nodes"] = 0; stats["maxdepth"] = 0
        if a == 0:
            c = search({}, {}, {2})
        else:
            c = search({2: a}, {}, set())
        certs[a] = c
        print("a=%d nodes=%d depth=%d" % (a, stats["nodes"], stats["maxdepth"]), file=sys.stderr)
    if "--lean" in sys.argv:
        for a in range(7):
            print("def cert%d : Cert :=\n  %s\n" % (a, to_lean(certs[a])))
