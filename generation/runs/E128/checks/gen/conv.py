"""Convert E89 pair33 chain certificates into Chk128 chains with explicit positive cycles."""
import sys, json, importlib.util
from pathlib import Path
R = Path(__file__).resolve().parents[3]
spec = importlib.util.spec_from_file_location('ind89', R / 'E89/checks/independent.py')
ind = importlib.util.module_from_spec(spec); sys.modules['ind89'] = ind; spec.loader.exec_module(ind)
ALPHA = ind.ALPHA
VEC = [(0, 1, 0), (1, -1, 0), (0, 0, 1), (1, 0, -1)]
TGT = VEC + [(1, 0, 0)]

def var(r, a): return 5 * r + a + 1

def rows_of(one, two, labels):
    """rows: list of (layer, h, letters-in-order); also full supports and beta."""
    rows, full, beta = [], {}, {}
    for shift, cells, alphabet in [(0, one, ALPHA), (2, two, labels)]:
        conv = {c: ALPHA.index(alphabet[ALPHA.index(c)]) for c in ALPHA}
        for tier in range(2):
            layer = shift + tier
            for h in range(5):
                local = alphabet.index(ALPHA[h])
                cell = cells[5 * tier + local]
                full[layer, h] = set()
                for word in cell.split('+'):
                    ls = [conv[c] for c in word]
                    full[layer, h].update(ls)
                    rows.append((layer, h, ls))
                if not tier and not local:
                    beta[conv['x']] = (len(rows) - 1, h)
    return rows, full, beta

def init_edges(rows, full, beta):
    E = []
    for r, (layer, h, ls) in enumerate(rows):
        for a in ls:
            E.append((0, var(r, a), 2 if len(ls) == 1 else 1))
            if a in beta and len(full[layer, h]) == 2:
                pr, src = beta[a]
                E.append((var(r, a), var(pr, a), int(src not in full[layer, h])))
    return E

def pos_cycle(edges):
    """Find a positive cycle (list of vertices, closed) or None. Edge (u,v,w): x_v >= x_u + w; x_0 = 0, all x >= 0."""
    verts = {0} | {u for u, _, _ in edges} | {v for _, v, _ in edges}
    NEG = None
    dist = {v: NEG for v in verts}; pred = {v: None for v in verts}
    dist[0] = 0
    n = len(verts)
    for it in range(n + 1):
        changed = None
        for u, v, w in edges:
            if dist[u] is not None and (dist[v] is None or dist[v] < dist[u] + w):
                dist[v] = dist[u] + w; pred[v] = (u, w); changed = v
                if v == 0:
                    break
        if changed is None:
            return None
        if changed == 0 or it == n:
            x = changed
            for _ in range(n + 1):
                x = pred[x][0]
            cyc = [x]; y = pred[x][0]
            while y != x:
                cyc.append(y); y = pred[y][0]
            cyc.append(x); cyc.reverse()
            return cyc
    return None

def best(edges, a, b):
    ws = [w for u, v, w in edges if u == a and v == b]
    return max(ws) if ws else None

def cyc_ok(edges, cyc):
    if len(cyc) < 2 or cyc[0] != cyc[-1]: return False
    tot = 0
    for a, b in zip(cyc, cyc[1:]):
        w = best(edges, a, b)
        if w is None: return False
        tot += w
    return tot >= 1

def node_terms(rows, neg, pos, adj):
    """Chk123 term list (k, var or None, atom)."""
    T = []
    for r in pos:
        layer, h, ls = rows[r]
        T += [(1, var(r, a), a) for a in ls] + [(-1, None, h)]
    layer, h, ls = rows[neg]
    T += [(-1, var(neg, a), a) for a in ls] + [(1, None, h)]
    if adj: T += [(1, None, adj[0]), (-1, None, adj[1])]
    return T

def edges_of(T, c):
    cst = sum(k for k, v, a in T if a == c and v is None)
    posV = [v for k, v, a in T if a == c and k == 1 and v is not None]
    negV = [v for k, v, a in T if a == c and k == -1 and v is not None]
    hd = negV[0] if negV else 0
    if not posV: return [(0, hd, cst + 1)]
    return [(u, hd, cst + len(posV)) for u in posV]

def convert(one, two, labels, proof):
    rows, full, beta = rows_of(one, two, labels)
    cs = init_edges(rows, full, beta)
    E0 = list(cs)
    chain = []
    for k, (neg, i, j, third, add, ban) in enumerate(proof):
        pos = [i, j] if third == -1 else [i, j, third]
        adj = None if (add, ban) == (-1, -1) else (add, ban)
        vec = tuple(sum(VEC[rows[r][0]][t] for r in pos) - VEC[rows[neg][0]][t] for t in range(3))
        assert vec in TGT if adj is None else vec in VEC
        if adj: assert ban not in full[VEC.index(vec), add]
        T = node_terms(rows, neg, pos, adj)
        live, cycs = [], []
        for c in range(5):
            ex = edges_of(T, c)
            cy = pos_cycle(cs + ex)
            if cy is None: live.append((c, ex))
            else:
                assert cyc_ok(cs + ex, cy), (cy,)
                cycs.append((c, cy))
        if k == len(proof) - 1:
            assert not live, 'last'
            kid = None
        else:
            assert len(live) == 1, ('forced', k, live)
            kid = live[0][0]; cs = cs + live[0][1]
        chain.append((neg, pos, adj, kid, cycs))
    return rows, full, beta, E0, chain

def main():
    cases = ind.domain(True)
    kept = {i: words for i, (_, words) in enumerate(cases) if i not in set(range(11)) | {21}}
    keys = ind.representatives(kept)
    proof = json.loads((R / 'E89/checks/pair33_certificate.json').read_bytes())
    lim = int(sys.argv[1]) if len(sys.argv) > 1 else 10**9
    n = 0; out = {}
    for key, (i, j, perm) in keys.items():
        if key == '14 14 xaikj': continue
        rows, full, beta, E0, chain = convert(kept[i], kept[j], perm, proof[key])
        out[key] = chain
        n += 1
        if n >= lim: break
    print('converted', n, 'cycles', sum(len(c[4]) for ch in out.values() for c in ch))
    return out

if __name__ == '__main__':
    main()
