"""Independent midpoint/non-midpoint certificate coverage and arithmetic."""
import hashlib
import itertools
import json
import sys
from pathlib import Path

from independent import BASE, ALPHA, domain, require, unique, possible


def covers(full):
    # Certificate order, checked below against all minimal set covers.
    ordered = [full]
    if len(full) == 2 and 'x' not in full:
        ordered.append('+'.join(full))
    if len(full) == 3:
        others = [full.replace(c, '') for c in full]
        ordered.extend(c + '+' + pair for c, pair in zip(full, others))
        ordered.extend(x + '+' + y for x, y in itertools.combinations(others, 2))
        ordered.append('+'.join(full))
    subsets = [''.join(sub) for n in range(1, len(full) + 1)
               for sub in itertools.combinations(full, n)]
    minimal = set()
    for n in range(1, len(full) + 1):
        for words in itertools.combinations(subsets, n):
            if set(''.join(words)) != set(full):
                continue
            if any(set(''.join(w for w in words if w != old)) == set(full) for old in words):
                continue
            if len(full) == 2 and 'x' in full and n == 2:
                continue
            minimal.add(frozenset(words))
    require({frozenset(w.split('+')) for w in ordered} == minimal, full)
    return ordered


def middle():
    text = (BASE / 'proofs/leaf.md').read_text()
    tables = [tuple(c.strip() for c in row.split('|')[2:7]) for row in text.splitlines()
              if row.startswith(('| 単独 |', '| 共有 |'))]
    require(len(set(tables)) == len(tables) == 8, 'E88 midpoint tables')
    plans = []
    counts = []
    for t, tab in enumerate(tables):
        require(tab[0] == 'x' and all(len(x) in (2, 3) for x in tab[1:]), tab)
        n = len(plans)
        for option in itertools.product(*(covers(full) for full in tab)):
            separate = [full for full, words in zip(tab, option)
                        if len(full) == 2 and '+' in words]
            if len(set(''.join(separate))) != 2 * len(separate):
                continue
            plans.append((t, option))
        counts.append(len(plans) - n)
    require(len(plans) == 131, counts)
    return tables, plans, counts


def expand(one, tab, chosen, perm, keep, proof):
    # Use formal coordinates (f=F/2,p). No omitted row receives an index.
    values = ((0, 1), (2, -1), (1, 0), (1, 0))
    support = {}
    rows, pure = [], []
    graph = [[] for _ in ALPHA]
    for tier in range(4):
        labels = ALPHA if tier < 2 else perm
        rename = dict(zip(ALPHA, labels))
        for h, atom in enumerate(ALPHA):
            cell = labels.index(atom)
            if tier < 2:
                entry = one[tier * 5 + cell]
                full = entry.replace('+', '')
            else:
                entry = chosen[cell] if keep[cell] == '1' else None
                full = tab[cell]
            letter = lambda c: ALPHA.index(rename[c])
            union = {letter(c) for c in full}
            require(h not in union, 'input atom')
            support[values[tier], h] = union
            if entry is not None:
                require({letter(c) for c in entry.replace('+', '')} == union, 'union')
                for word in entry.split('+'):
                    letters = {letter(c) for c in word}
                    rows.append((values[tier], h, letters))
                    if len(union) == 1:
                        pure.append((next(iter(union)), h, len(rows)))
    require(len(pure) == 3 and pure[1][:2] == pure[2][:2], 'duplicated pure row')
    for vertex, (value, h, letters) in enumerate(rows, 1):
        for y in letters:
            graph[y].append((0, vertex, 2 if len(letters) == 1 else 1))
            union = support[value, h]
            if len(union) == 2:
                for axis, source, beta in pure:
                    if axis == y:
                        graph[y].append((vertex, beta, int(source not in union)))

    for k, step in enumerate(proof):
        require(type(step) is list and len(step) == 6 and all(type(x) is int for x in step), step)
        neg, i, j, third, plus, minus = step
        pos = (i, j) if third == -1 else (i, j, third)
        require(all(0 <= r < len(rows) for r in (*pos, neg)), step)
        degree = tuple(sum(rows[r][0][a] for r in pos) - rows[neg][0][a] for a in (0, 1))
        require(degree in values or degree == (2, 0), step)
        if (plus, minus) != (-1, -1):
            require(degree in values and plus in range(5) and minus in range(5), step)
            require(minus not in support[degree, plus], step)
        remaining = []
        for y in range(5):
            c = ((y == rows[neg][1]) + (y == plus) - (y == minus)
                 - sum(y == rows[r][1] for r in pos))
            v = neg + 1 if y in rows[neg][2] else 0
            sources = [r + 1 for r in pos if y in rows[r][2]]
            add = [(u, v, c + len(sources)) for u in sources] or [(0, v, c + 1)]
            if possible(len(rows) + 1, graph[y] + add):
                remaining.append((y, add))
        if k + 1 == len(proof):
            require(not remaining, ('unproved step', k, step, remaining))
        else:
            require(len(remaining) == 1, ('not forced', k, step, remaining))
            y, add = remaining[0]
            graph[y].extend(add)


def main():
    first = domain(True)
    tables, mid, counts = middle()
    perms = {''.join(p) for p in itertools.permutations(ALPHA) if p[1] != 'x'}
    require(len(perms) == 96, 'mappings')
    expected = {(i, p): set(range(len(mid))) for i in range(len(first)) for p in perms}
    raw = Path(__file__).with_name('mid_certificate.json').read_bytes()
    cert = json.loads(raw, object_pairs_hook=unique)
    require(type(cert) is dict, 'object')
    residual = []
    covered, closed = 0, 0
    for key, proof in cert.items():
        a, b, p, keep = key.split(' ')
        i, j = int(a), int(b)
        require((i, p) in expected and 0 <= j < len(mid), key)
        require(len(keep) == 5 and keep[0] == '1' and set(keep) <= {'0', '1'}, key)
        t, chosen = mid[j]
        group = {k for k, (other, words) in enumerate(mid) if t == other and
                 all(w == u or mask == '0' for w, u, mask in zip(chosen, words, keep))}
        require(j in group and group <= expected[i, p], ('ambiguous key', key))
        expected[i, p] -= group
        covered += len(group)
        require(type(proof) is list, key)
        if not proof:
            residual.extend(f'{i} {k} {p}' for k in sorted(group))
            continue
        try:
            expand(first[i][1], tables[t], chosen, p, keep, proof)
        except ValueError as exc:
            raise ValueError(key, exc) from exc
        closed += len(group)
    require(not any(expected.values()) and covered == 33 * 131 * 96, 'uncovered')
    print(json.dumps(dict(status='PASS', mode=sys.flags.optimize, counts=counts,
                          compressed=len(cert), systems=covered, closed=closed,
                          open=len(residual), residual=residual, steps=sum(map(len, cert.values())),
                          longest=max(map(len, cert.values())), bytes=len(raw),
                          sha256=hashlib.sha256(raw).hexdigest()), sort_keys=True))


if __name__ == '__main__':
    main()
