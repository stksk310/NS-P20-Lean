"""Emit Sel128.lean and one Lean file per ordered pair (u <= v) of kept selections."""
import sys, json, itertools
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
import conv
from conv import ind, ALPHA, R
from emit import lsel, lstep

def translate(selu, perm, steps):
    """Steps proved for (u, u, inv) transported to (u, u, perm): swap the colours, rename atoms."""
    inv = ''.join(ALPHA[perm.index(c)] for c in ALPHA)
    B, _, _ = conv.rows_of(selu, selu, perm)
    A, _, _ = conv.rows_of(selu, selu, inv)
    for sig in itertools.permutations(range(5)):
        cnt = {}
        img = []
        for (layer, h, ls) in B:
            img.append((layer ^ 2, sig[h], tuple(sig[a] for a in ls)))
        Akeys = [(l, h, tuple(ls)) for l, h, ls in A]
        # match rows in order within each cell
        pos = {}
        for n, k in enumerate(Akeys):
            pos.setdefault((k[0], k[1]), []).append(n)
        phi, ok, used = [], True, {}
        for k in img:
            c = used.get((k[0], k[1]), 0); used[(k[0], k[1])] = c + 1
            lstA = pos.get((k[0], k[1]), [])
            if c >= len(lstA) or set(Akeys[lstA[c]][2]) != set(k[2]): ok = False; break
            phi.append(lstA[c])
        if ok and sorted(phi) == list(range(len(A))):
            break
    else:
        raise ValueError('no renaming')
    back = {a: b for b, a in enumerate(phi)}
    sinv = {s: n for n, s in enumerate(sig)}
    out = []
    for neg, i, j, third, add, ban in steps:
        t = -1 if third == -1 else back[third]
        ad, bn = (-1, -1) if (add, ban) == (-1, -1) else (sinv[add], sinv[ban])
        out.append([back[neg], back[i], back[j], t, ad, bn])
    return out

def main(out_dir, only=None):
    cases = ind.domain(True)
    sel = [cells for _, cells in cases]
    keptI = [i for i in range(len(cases)) if i not in set(range(11)) | {21}]
    kept = {i: cases[i][1] for i in keptI}
    keys = ind.representatives(kept)
    proof = json.loads((R / 'E89/checks/pair33_certificate.json').read_bytes())
    perms = [p for p in (''.join(t) for t in itertools.permutations(ALPHA)) if p[1] != 'x']
    P = lambda s: [ALPHA.index(c) for c in s]
    src = ('import Pair128\nnamespace P20.Chk\n/-- The 33 residual selections of E88 global, in text order (E89 `domain`). -/\n'
           'def sel89 : List (List (List (List Nat))) := [\n' + ',\n'.join('  ' + lsel(c) for c in sel) + ']\n'
           '/-- The 96 renamings of the second colour (its pure column is not `x`). -/\n'
           'def P96 : List (List Nat) := [' + ', '.join(str(P(p)) for p in perms) + ']\n'
           '/-- The 21 selections outside family A (E120 §3). -/\n'
           f'def kept89 : List Nat := {keptI}\nend P20.Chk\n')
    open(f'{out_dir}/Sel128.lean', 'w').write(src)
    byPair = {}
    for key, (u, v, perm) in keys.items():
        byPair.setdefault((u, v), []).append((key, perm))
    names = []
    for (u, v), lst in sorted(byPair.items()):
        if only and (u, v) not in only: continue
        if u == v:
            have = {perm for _, perm in lst}
            full = []
            for perm in perms:
                if perm in have:
                    full.append((f'{u} {v} {perm}', perm))
                else:
                    inv = ''.join(ALPHA[perm.index(c)] for c in ALPHA)
                    full.append((('T', f'{u} {v} {inv}'), perm))
            lst = full
        lines = []
        for key, perm in lst:
            if key == '14 14 xaikj': continue
            if isinstance(key, tuple):
                if key[1] == '14 14 xaikj': continue
                steps = translate(kept[u], perm, proof[key[1]])
            else:
                steps = proof[key]
            _, _, _, _, chain = conv.convert(kept[u], kept[v], perm, steps)
            lines.append(f'  ({P(perm)}, [' + ', '.join(lstep(s) for s in chain) + '])')
        name = f'Pair_{u}_{v}'
        names.append(name)
        SZ = 24
        parts = [lines[n:n + SZ] for n in range(0, len(lines), SZ)]
        body = f'import Sel128\nnamespace P20.Chk\nset_option maxRecDepth 100000\n'
        for k, part in enumerate(parts):
            body += (f'def {name}.d{k} : List (List Nat × List Step) := [\n' + ',\n'.join(part) + ']\n'
                     f'theorem {name}.ok{k} : partOK sel89 {u} {v} {name}.d{k} = true := by\n  decide +kernel\n')
        cat = ' ++ '.join(f'{name}.d{k}' for k in range(len(parts)))
        body += f'def {name}.data : List (List Nat × List Step) := {cat}\n'
        okv = f'{name}.ok0'
        for k in range(1, len(parts)):
            okv = f'partOK_append sel89 {u} {v} _ _ ({okv}) {name}.ok{k}'
        body += (f'theorem {name}.ok : partOK sel89 {u} {v} {name}.data = true := {okv}\n'
                 f'theorem {name}.cover : coverOK P96 {u} {v} ({name}.data.map (·.1)) = true := by\n  decide +kernel\n'
                 f'end P20.Chk\n')
        open(f'{out_dir}/{name}.lean', 'w').write(body)
    open(f'{out_dir}/pairs.txt', 'w').write('\n'.join(names) + '\n')
    print('files', len(names), 'reps', sum(len(l) for l in byPair.values()))

if __name__ == '__main__':
    main(sys.argv[1])
