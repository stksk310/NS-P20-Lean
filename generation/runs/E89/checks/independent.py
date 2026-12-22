"""Independent checker for non-midpoint pairs. No search or generator imports."""
import hashlib
import itertools
import json
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parents[2] / 'E88'
ALPHA = 'axijk'
AXES = range(5)
# Value of each signed row in the formal coordinates F,p,r.
LAYERS = ((0, 1, 0), (1, -1, 0), (0, 0, 1), (1, 0, -1))
FROB = (1, 0, 0)


def require(ok, error):
    if not ok:
        raise ValueError(error)


def unique(entries):
    result = dict(entries)
    require(len(entries) == len(result), 'duplicate key')
    return result


def domain(all33):
    # Obtain 33 choices in text order and compare to a separate consumer's receipt.
    text = (BASE / 'proofs/global.md').read_text()
    rows = text.split('~~~text\n')[1].split('~~~')[0].splitlines()
    receipt = json.loads((BASE / 'receipts/independent_O0.json').read_bytes())
    rep = json.loads(receipt['stdout'])
    require(rep['status'] == 'PASS' and not receipt['exit'] and not receipt['stderr'], 'E88')
    entries = {v: key.split() for key, plans in rep['residual'] for v in plans}
    require(len(entries) == len(rows) == 33, 'E88 size')
    picked = []
    for line in rows:
        number, words = line.split(' ', 1)
        unions = entries.pop(words)
        cells = words.split()
        require(len(cells) == len(unions) == 10 and cells[0] == 'x', 'E88 shape')
        for w, full in zip(cells, unions):
            require(set(w.replace('+', '')) == set(full) <= set(ALPHA), 'union')
        if all33 or all(len(u) != 2 or '+' not in w for w, u in zip(cells, unions)):
            picked.append((int(number), cells))
    require(len(picked) == (33 if all33 else 25), 'filtered size')
    return picked


def representatives(cases):
    result = {}
    # Every ordered pair and all identifications, excluding a common pure column.
    for i, j in itertools.product(cases, repeat=2):
        for labels in itertools.permutations(ALPHA):
            if labels[1] == 'x':
                continue
            key = ''.join(labels)
            inv = ''.join(ALPHA[key.index(c)] for c in ALPHA)
            u, v, mapping = min((i, j, key), (j, i, inv))
            result[f'{u} {v} {mapping}'] = (u, v, mapping)
    return result


def setup(one, two, labels):
    # Full support is the union of all selected words in the cell.
    full, inputs, layers, supports = {}, [], [], []
    beta = {}
    for shift, cells, alphabet in [(0, one, ALPHA), (2, two, labels)]:
        convert = dict(zip(ALPHA, (ALPHA.index(c) for c in alphabet)))
        for tier in range(2):
            layer = shift + tier
            for h in AXES:
                local = alphabet.index(ALPHA[h])
                cell = cells[5 * tier + local]
                full[layer, h] = set()
                for word in cell.split('+'):
                    letters = {convert[c] for c in word}
                    require(h not in letters and len(letters) == len(word) > 0, 'word')
                    full[layer, h].update(letters)
                    inputs.append(h)
                    layers.append(layer)
                    supports.append(letters)
                if not tier and not local:
                    require(cell == 'x', 'pure slot')
                    beta[convert['x']] = (len(inputs), h)  # row+1, pure input
    require(len(beta) == 2, 'different pure columns')

    # Each atom has its own difference graph, vertices indexed by row+1, 0 fixed.
    graphs = [[] for _ in AXES]
    for vertex, (h, layer, word) in enumerate(zip(inputs, layers, supports), 1):
        for axis in word:
            graphs[axis].append((0, vertex, 2 if len(word) == 1 else 1))
            if axis in beta and len(full[layer, h]) == 2:
                pure, src = beta[axis]
                graphs[axis].append((vertex, pure, int(src not in full[layer, h])))
    return full, inputs, layers, supports, graphs


def possible(n, edges):
    # Recompute integer lower bounds without sentinels. Vertex zero is fixed.
    bound = [0] * n
    for _ in range(n):
        changed = False
        for u, v, d in edges:
            if bound[v] < bound[u] + d:
                if v == 0:
                    return False
                bound[v] = bound[u] + d
                changed = True
        if not changed:
            return True
    return False  # an increase in pass n proves a positive cycle


def verify(one, two, labels, proof):
    full, src, layers, support, graphs = setup(one, two, labels)
    for k, instr in enumerate(proof):
        require(type(instr) is list and len(instr) == 6 and
                all(type(t) is int for t in instr), instr)
        neg, i, j, third, add, ban = instr
        pos = (i, j) if third == -1 else (i, j, third)
        require(all(0 <= r < len(src) for r in (*pos, neg)), instr)
        val = tuple(sum(LAYERS[layers[r]][a] for r in pos) - LAYERS[layers[neg]][a]
                    for a in range(3))
        require(val in LAYERS or val == FROB, instr)
        const = [0] * 5
        if (add, ban) != (-1, -1):
            require(add in AXES and ban in AXES and val in LAYERS, instr)
            require(ban not in full[LAYERS.index(val), add], instr)
            const[add] += 1
            const[ban] -= 1
        const[src[neg]] += 1
        for r in pos:
            const[src[r]] -= 1
        candidates = []
        for a in AXES:
            v = neg + 1 if a in support[neg] else 0
            positive = [r + 1 for r in pos if a in support[r]]
            d = const[a] + max(1, len(positive))
            extra = [(u, v, d) for u in positive or (0,)]
            if possible(len(src) + 1, graphs[a] + extra):
                candidates.append((a, extra))
        if k == len(proof) - 1:
            require(not candidates, ('unproved last step', k, instr, candidates))
        else:
            require(len(candidates) == 1, ('not forced', k, instr, candidates))
            a, edges = candidates[0]
            graphs[a].extend(edges)


def main(group):
    require(group in ('pair', 'pair25', 'pair33'), group)
    path = Path(__file__).with_name(group + '_certificate.json')
    plans = domain(group == 'pair33')
    tables = {32, 100} if group == 'pair' else None
    selected = {i: plan for i, (t, plan) in enumerate(plans)
                if tables is None or t in tables}
    require(selected and (tables is None or tables == {plans[i][0] for i in selected}), tables)
    keys = representatives(selected)
    raw = Path(path).read_bytes()
    cert = json.loads(raw, object_pairs_hook=unique)
    require(type(cert) is dict and cert.keys() == keys.keys(), 'pair coverage')
    residual = []
    for key, proof in cert.items():
        i, j, labels = keys[key]
        require(type(proof) is list, key)
        if not proof:
            residual.append(key)
        else:
            try:
                verify(selected[i], selected[j], labels, proof)
            except ValueError as exc:
                raise ValueError(key, exc) from exc
    print(json.dumps(dict(status='PASS', mode=sys.flags.optimize, choices=list(selected), group=group,
                          ordered=len(selected)**2 * 96, systems=len(cert),
                          closed=len(cert) - len(residual), open=len(residual), residual=residual,
                          steps=sum(map(len, cert.values())), longest=max(map(len, cert.values())),
                          bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest()), sort_keys=True))


if __name__ == '__main__':
    require(len(sys.argv) == 2, 'pair | pair25 | pair33')
    main(sys.argv[1])
