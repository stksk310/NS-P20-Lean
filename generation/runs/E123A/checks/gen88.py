"""Translate E88 global certificate selections into Chk123 Tree terms with cycle witnesses."""
import json, sys
L = "axijk"
def build(tab, plan):
    words = []; nv = 0; lb2 = []
    for row, fam in enumerate(plan.split()):
        for sup in fam.split("+"):
            co = []
            for s in sup:
                nv += 1; co.append((L.index(s), nv))
                if row == 0: lb2.append(nv)
            words.append((row // 5 == 1, row % 5, co))
    return words, nv, lb2
def form(words, neg, pos, adj):
    f = []
    for i in pos:
        s, inp, co = words[i]
        f += [(1, v, c) for c, v in co] + [(-1, None, inp)]
    if neg is not None:
        s, inp, co = words[neg]
        f += [(-1, v, c) for c, v in co] + [(1, None, inp)]
    if adj is not None:
        f += [(1, None, adj[0]), (-1, None, adj[1])]
    return f
def edges_of(f, c):
    cst = sum(k for k, v, cc in f if cc == c and v is None)
    pv = [v for k, v, cc in f if cc == c and k == 1 and v is not None]
    nvv = [v for k, v, cc in f if cc == c and k == -1 and v is not None]
    assert len(nvv) <= 1
    vt = nvv[0] if nvv else 0
    if not pv: return [(0, vt, cst + 1)]
    return [(u, vt, cst + len(pv)) for u in pv]
def find_cycle(es, n):
    V = range(n + 1)
    dist = {v: 0 for v in V}; par = {v: None for v in V}
    last = None
    for it in range(n + 2):
        last = None
        for (a, b, w) in es:
            if dist[a] + w > dist[b]:
                dist[b] = dist[a] + w; par[b] = (a, w); last = b
        if last is None: return None
    v = last
    for _ in range(n + 1): v = par[v][0]
    cyc = [v]; u = par[v][0]
    while u != v: cyc.append(u); u = par[u][0]
    cyc.append(v); cyc.reverse()
    # verify with best edges
    tot = 0
    for a, b in zip(cyc, cyc[1:]):
        tot += max(w for (x, y, w) in es if x == a and y == b)
    assert tot >= 1, (cyc, tot)
    return cyc
def lean_list(xs): return "[" + ", ".join(xs) + "]"
def tree(words, nv, node, cs, forb):
    neg, pos, off, ban, kids = node
    neg = None if neg == -1 else neg
    adj = None if (off, ban) == ("-", "-") else (L.index(off), L.index(ban))
    if adj is not None:
        side = sum(1 if words[i][0] else 0 for i in pos) - (1 if neg is not None and words[neg][0] else 0)
        forb.add((side == 1, adj[0], adj[1]))
    f = form(words, neg, pos, adj)
    ks = []; cy = []
    for c in range(5):
        es = cs + edges_of(f, c)
        if L[c] in kids:
            ks.append(f"({c}, {tree(words, nv, kids[L[c]], es, forb)})")
        else:
            cyc = find_cycle(es, nv)
            assert cyc is not None, ("no cycle", c)
            cy.append(f"({c}, {lean_list(map(str, cyc))})")
    negs = "none" if neg is None else f"(some {neg})"
    adjs = "none" if adj is None else f"(some ({adj[0]}, {adj[1]}))"
    return f".node {negs} {lean_list(map(str,pos))} {adjs} {lean_list(ks)} {lean_list(cy)}"
def emit(tab, plan, cert, name):
    words, nv, lb2 = build(tab, plan)
    cs = [(0, v, 2 if v in lb2 else 1) for v in range(1, nv + 1)]
    forb = set()
    t = tree(words, nv, cert, cs, forb)
    W = lean_list(f"⟨{'true' if s else 'false'}, {inp}, {lean_list(f'({c}, {v})' for c, v in co)}⟩" for s, inp, co in words)
    F = lean_list(f"({'true' if s else 'false'}, {a}, {b})" for s, a, b in sorted(forb))
    C = lean_list(f"⟨{a}, {b}, {w}⟩" for a, b, w in cs)
    return f"""def W_{name} : List Word := {W}
def F_{name} : List (Bool × Nat × Nat) := {F}
def C_{name} : List Edge := {C}
def T_{name} : Tree := {t}
theorem ok_{name} : checkT W_{name} F_{name} C_{name} T_{name} = true := by decide
"""
if __name__ == "__main__":
    d = json.load(open(sys.argv[1]))
    tabs = sorted(d)
    lo, hi = int(sys.argv[2]), int(sys.argv[3])
    print("import Chk123\nnamespace P20.Chk\n")
    k = 0
    for ti, tab in enumerate(tabs):
        for pi, plan in enumerate(sorted(p for p in d[tab] if d[tab][p] is not None)):
            if lo <= k < hi:
                print(emit(tab, plan, d[tab][plan], f"t{ti}_{pi}"))
            k += 1
    print("end P20.Chk")
