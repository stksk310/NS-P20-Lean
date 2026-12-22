"""Per-table Lean files for the E88 chain certificates (E131P table_all.json).
Usage: python3 gen133.py <E88 global_certificate.json> <E131P table_all.json> t  -> Lean on stdout.
Bound edges are recomputed here exactly as Bound133.boundEdges (mirror), and the certificate's own
bound edges are checked to be among them."""
import json, sys, itertools, os
sys.path.insert(0, sys.argv[4] if len(sys.argv) > 4 else '.')
from gen88 import build, tree as mktree, lean_list, find_cycle
from simsel import options, valid, canon
L = "axijk"; CHUNK = 30000
def lsel(sel): return lean_list(lean_list(lean_list(map(str, s)) for s in f) for f in sel)
def bound_edges(rows, words):
    bits = lambda r: set(L.index(c) for c in rows[r])
    rowof = lambda w: (5 if w[0] else 0) + w[1]
    if not words or words[0][0] or words[0][1] != 0 or len(words[0][2]) != 1 or words[0][2][0][0] != 1: return []
    m = words[0][2][0][1]
    need = bits(1) | {0, 1}
    E = []
    for w in words:
        r = rowof(w); R = bits(r)
        ex = []
        if r != 0:
            for c, v in w[2]:
                if c == 1:
                    if not ({0, 1} <= R): ex.append((v, m, 1))
                    if not (need <= R): ex.append((v, m, 0))
        px = []
        if len(w[2]) == 1:
            c, v = w[2][0]
            if r != 0 and c == 1 and len(R) >= 2: px.append((m, v, 1))
        pp = []
        if len(w[2]) == 1:
            c, v = w[2][0]
            if r != 0 and c != 1 and len(R) == 2:
                for w2 in words:
                    if len(w2[2]) == 1:
                        c2, v2 = w2[2][0]; r2 = rowof(w2)
                        if c2 == c and r2 != r and r2 != 0 and len(bits(r2)) >= 2: pp.append((v, v2, 0))
        E += ex + px + pp
    return E
def emit(d, ch, ti):
    tabs = sorted(d); tab = tabs[ti]; rows = tab.split()
    U = lean_list(lean_list('true' if L[c] in r else 'false' for c in range(5)) for r in rows)
    supps = [sorted(L.index(c) for c in r) for r in rows]
    mine = {}
    for sel in itertools.product(*[options(s) for s in supps]):
        if valid(sel): mine[canon(sel)] = sel
    certs, resid = [], []
    for plan in sorted(d[tab]):
        sel = [[sorted(L.index(c) for c in w) for w in fam.split('+')] for fam in plan.split()]
        if d[tab][plan] is None:
            assert plan not in ch.get(tab, {}); resid.append(lsel(mine[canon(sel)])); continue
        c = ch[tab][plan]
        words, nv, lb2 = build(tab, plan)
        cs = [(0, v, 2 if v in lb2 else 1) for v in range(1, nv + 1)]
        B = bound_edges(rows, words)
        assert all(tuple(e) in set(B) for e in c['bounds']), (tab, plan)
        if c['tree'] is None:
            cyc = find_cycle(cs + B, nv); assert cyc is not None, (tab, plan)
            certs.append(f"({lsel(sel)}, none, {lean_list(map(str, cyc))})")
        else:
            certs.append(f"({lsel(sel)}, some ({mktree(words, nv, c['tree'], cs + B, set())}), [])")
    chunks, cur, size = [], [], 0
    for c in certs:
        if cur and size + len(c) > CHUNK: chunks.append(cur); cur, size = [], 0
        cur.append(c); size += len(c)
    if cur: chunks.append(cur)
    o = [f"import Bound133\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace P20.Chk.C{ti}\nopen P20.Chk\n",
         f"def U : Tab := {U}", f"def R : List (List (List (List Nat))) := {lean_list(resid)}"]
    for n, chk in enumerate(chunks):
        o.append(f"def K{n} : List Cert133 := {lean_list(chk)}")
        o.append(f"theorem ok{n} : K{n}.all (certOK133 U) = true := by decide +kernel")
    allK = " ++ ".join(f"K{n}" for n in range(len(chunks))) or "[]"
    o.append(f"def K : List Cert133 := {allK}")
    o.append("theorem sels : (selsOf U).all (fun sel => !validSel sel || R.contains sel ||\n"
             "    K.any fun ct => covered ct.1 sel) = true := by decide +kernel")
    o.append(f"theorem ok : tableOK133 U K R = true := by\n  unfold tableOK133\n"
             f"  rw [sels, Bool.and_true]\n  simp only [K, List.all_append, Bool.and_eq_true]\n"
             f"  exact {mkand(len(chunks))}")
    o.append(f"end P20.Chk.C{ti}")
    return "\n\n".join(o)
def mkand(n):
    if n == 0: return "rfl"
    s = "ok0"
    for k in range(1, n): s = f"⟨{s}, ok{k}⟩"
    return s
if __name__ == "__main__":
    print(emit(json.load(open(sys.argv[1])), json.load(open(sys.argv[2])), int(sys.argv[3])))
