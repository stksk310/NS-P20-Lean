import sys, json
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
import conv
from conv import ind, ALPHA, R

def lsel(cells):
    return '[' + ', '.join('[' + ', '.join('[' + ', '.join(str(ALPHA.index(c)) for c in w) + ']' for w in cell.split('+')) + ']' for cell in cells) + ']'

def lstep(s):
    neg, pos, adj, kid, cycs = s
    a = 'none' if adj is None else f'some ({adj[0]}, {adj[1]})'
    cy = '[' + ', '.join(f'({c}, {cyc})' for c, cyc in cycs) + ']'
    return f'⟨{neg}, {pos}, {a}, {kid if kid is not None else 0}, {cy}⟩'

def main(out_dir, size, limit=None):
    cases = ind.domain(True)
    sel = [cells for _, cells in cases]
    kept = {i: words for i, (_, words) in enumerate(cases) if i not in set(range(11)) | {21}}
    keys = ind.representatives(kept)
    proof = json.loads((R / 'E89/checks/pair33_certificate.json').read_bytes())
    src = 'import Pair128\nnamespace P20.Chk\n/-- The 33 residual selections of E88 global, in text order (E89 `domain`). -/\ndef sel89 : List (List (List (List Nat))) := [\n'
    src += ',\n'.join('  ' + lsel(c) for c in sel) + ']\nend P20.Chk\n'
    open(f'{out_dir}/Sel128.lean', 'w').write(src)
    items = [k for k in keys if k != '14 14 xaikj']
    if limit: items = items[:limit]
    chunks = [items[n:n + size] for n in range(0, len(items), size)]
    for c, ks in enumerate(chunks):
        lines = []
        for key in ks:
            i, j, perm = keys[key]
            _, _, _, _, chain = conv.convert(kept[i], kept[j], perm, proof[key])
            pl = [ALPHA.index(ch) for ch in perm]
            lines.append(f'  ({i}, {j}, {pl}, [' + ', '.join(lstep(s) for s in chain) + '])')
        name = f'PairC{c:03d}'
        body = (f'import Sel128\nnamespace P20.Chk\nset_option maxRecDepth 100000\n'
                f'def {name}.data : List (Nat × Nat × List Nat × List Step) := [\n' + ',\n'.join(lines) + ']\n'
                f'theorem {name}.ok : {name}.data.all (fun c => pairOK (sel89.getD c.1 []) (sel89.getD c.2.1 []) c.2.2.1 c.2.2.2) = true := by\n  decide +kernel\nend P20.Chk\n')
        open(f'{out_dir}/{name}.lean', 'w').write(body)
    print('chunks', len(chunks), 'keys', len(items))

if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else None)
