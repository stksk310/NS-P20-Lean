"""Convert E89 midpoint chain certificates (mid_certificate.json) into Chk128 chains.

Rows: the first (non-midpoint) colour in layers 0, 1 as for pairs; the midpoint colour twice,
in layers 2 and 3 (both have value f = F/2 once the basis is (F, p, f)).  Only cells with keep
mask 1 give rows; full supports are taken from all five cells of the midpoint selection.
Formal vectors are in coordinates (F, p, r) with r := f, so a vector (A, B, C) has the value
(2A + C) f + B p.  Its class is p, q = F - p, f or F.
"""
import sys, json, importlib.util
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import conv
from conv import var, pos_cycle, cyc_ok, node_terms, edges_of, ALPHA, R

spec = importlib.util.spec_from_file_location('indmid89', R / 'E89/checks/independent_mid.py')
sys.path.insert(0, str(R / 'E89/checks'))
indm = importlib.util.module_from_spec(spec); spec.loader.exec_module(indm)

VEC = [(0, 1, 0), (1, -1, 0), (0, 0, 1), (1, 0, -1)]


def cls(v):
    """Layer of the value class (0 p, 1 q, 2 f) or 4 for F, None otherwise."""
    A, B, C = v
    u = 2 * A + C
    return {(0, 1): 0, (2, -1): 1, (1, 0): 2, (2, 0): 4}.get((u, B))


def words(entry):
    return entry.split('+')


def rows_of(one, mid, keep, labels):
    """one: 10 cells of the first colour; mid: 5 cells (chosen plan); keep: mask on role cells."""
    rows, full, beta = [], {}, []
    convI = {c: ALPHA.index(c) for c in ALPHA}
    for tier in range(2):
        for h in range(5):
            cell = one[5 * tier + h]
            full[tier, h] = set()
            for w in words(cell):
                ls = [convI[c] for c in w]
                full[tier, h].update(ls)
                rows.append((tier, h, ls))
            if tier == 0 and h == 0:
                beta.append((1, len(rows) - 1, 0))
    conv2 = {c: ALPHA.index(labels[ALPHA.index(c)]) for c in ALPHA}
    for layer in (2, 3):
        for h in range(5):
            local = labels.index(ALPHA[h])
            cell = mid[local]
            full[layer, h] = {conv2[c] for c in cell.replace('+', '')}
            if keep[local] == '1':
                for w in words(cell):
                    rows.append((layer, h, [conv2[c] for c in w]))
                if local == 0:
                    beta.append((conv2['x'], len(rows) - 1, h))
    return rows, full, beta


def init_edges(rows, full, beta):
    E = []
    for r, (layer, h, ls) in enumerate(rows):
        for a in ls:
            E.append((0, var(r, a), 2 if len(ls) == 1 else 1))
            if len(full[layer, h]) == 2:
                for ax, pr, src in beta:
                    if ax == a:
                        E.append((var(r, a), var(pr, a), int(src not in full[layer, h])))
    return E


def convert(one, mid, keep, labels, proof, used):
    rows, full, beta = rows_of(one, mid, keep, labels)
    cs = init_edges(rows, full, beta)
    chain = []
    for k, (neg, i, j, third, add, ban) in enumerate(proof):
        pos = [i, j] if third == -1 else [i, j, third]
        adj = None if (add, ban) == (-1, -1) else (add, ban)
        vec = tuple(sum(VEC[rows[r][0]][t] for r in pos) - VEC[rows[neg][0]][t] for t in range(3))
        c = cls(vec)
        assert c is not None
        if adj:
            assert c != 4 and ban not in full[c, add]
        used.add((vec, c))
        T = node_terms(rows, neg, pos, adj)
        live, cycs = [], []
        for a in range(5):
            ex = edges_of(T, a)
            cy = pos_cycle(cs + ex)
            if cy is None:
                live.append((a, ex))
            else:
                assert cyc_ok(cs + ex, cy), (cy,)
                cycs.append((a, cy))
        if k == len(proof) - 1:
            assert not live, 'last'
            kid = None
        else:
            assert len(live) == 1, ('forced', k, live)
            kid = live[0][0]
            cs = cs + live[0][1]
        chain.append((neg, pos, adj, kid, cycs))
    return rows, chain


def load():
    first = conv.ind.domain(True)
    tables, plans, counts = indm.middle()
    cert = json.loads((R / 'E89/checks/mid_certificate.json').read_bytes())
    return first, tables, plans, cert


def main():
    first, tables, plans, cert = load()
    kept = set(range(11, 21)) | set(range(22, 33))
    used, n, steps = set(), 0, 0
    for key, proof in cert.items():
        a, b, p, keep = key.split()
        i, j = int(a), int(b)
        if i not in kept or plans[j][0] >= 6:
            continue
        convert(first[i][1], plans[j][1], keep, p, proof, used)
        n += 1; steps += len(proof)
    print('converted', n, 'steps', steps, 'formal vectors', sorted(used))


if __name__ == '__main__':
    main()
