"""E139 (S13): emit one Lean file per ordered pair (u <= v) of kept selections, holding only the
E89 certificates of renamings whose two single colours share their empty column (`keep139.keepC`).
The certificates themselves are E89's, converted exactly as in E128 (`emit2.py`, read-only)."""
import sys, json, pathlib
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[2] / 'E128/checks/gen'))
import conv
from conv import ind, ALPHA, R
from emit import lstep
from emit2 import translate
from keep139 import keepC
import itertools

def main(out_dir):
    cases = ind.domain(True)
    keptI = [i for i in range(len(cases)) if i not in set(range(11)) | {21}]
    kept = {i: cases[i][1] for i in keptI}
    keys = ind.representatives(kept)
    proof = json.loads((R / 'E89/checks/pair33_certificate.json').read_bytes())
    perms = [p for p in (''.join(t) for t in itertools.permutations(ALPHA)) if p[1] != 'x']
    P = lambda s: [ALPHA.index(c) for c in s]
    byPair = {}
    for key, (u, v, perm) in keys.items():
        byPair.setdefault((u, v), []).append((key, perm))
    names, total = [], 0
    for (u, v), lst in sorted(byPair.items()):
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
            if (key[1] if isinstance(key, tuple) else key) == '14 14 xaikj': continue
            if not keepC(u, v, P(perm)): continue
            steps = translate(kept[u], perm, proof[key[1]]) if isinstance(key, tuple) else proof[key]
            _, _, _, _, chain = conv.convert(kept[u], kept[v], perm, steps)
            lines.append(f'  ({P(perm)}, [' + ', '.join(lstep(s) for s in chain) + '])')
        total += len(lines)
        name = f'PairC_{u}_{v}'
        names.append(name)
        SZ = 24
        parts = [lines[n:n + SZ] for n in range(0, len(lines), SZ)] or [[]]
        body = f'import Pair139\nnamespace P20.Chk\nset_option maxRecDepth 100000\n'
        for k, part in enumerate(parts):
            body += (f'def {name}.d{k} : List (List Nat × List Step) := [\n' + ',\n'.join(part) + ']\n'
                     f'theorem {name}.ok{k} : partOK sel89 {u} {v} {name}.d{k} = true := by\n  decide +kernel\n')
        cat = ' ++ '.join(f'{name}.d{k}' for k in range(len(parts)))
        body += f'def {name}.data : List (List Nat × List Step) := {cat}\n'
        okv = f'{name}.ok0'
        for k in range(1, len(parts)):
            okv = f'partOK_append sel89 {u} {v} _ _ ({okv}) {name}.ok{k}'
        body += (f'theorem {name}.ok : partOK sel89 {u} {v} {name}.data = true := {okv}\n'
                 f'theorem {name}.cover : coverC P96 {u} {v} ({name}.data.map (·.1)) = true := by\n  decide +kernel\n'
                 f'end P20.Chk\n')
        open(f'{out_dir}/{name}.lean', 'w').write(body)
    open(f'{out_dir}/pairs.txt', 'w').write('\n'.join(names) + '\n')
    print('files', len(names), 'certificates', total)

if __name__ == '__main__':
    main(sys.argv[1])
