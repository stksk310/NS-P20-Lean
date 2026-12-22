"""Emit the E89 midpoint certificate files MidC_u_s.lean (u kept first selection, s slice of 16 renamings)
and MidAll128.lean.  Usage: emit_mid.py OUT_DIR M121_TXT
M121_TXT: output of `#eval P20.Chk.M121` (E123A), used to name the 121 midpoint selections in Lean
form; it is cross-checked against E89's own list of plans (same tables, same word sets)."""
import sys, json, itertools, ast, re
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import conv_mid as cm
from conv import ALPHA
from emit import lstep

KEPT = [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
SL = 16


def lean_rows_mid(pat, keep, labels):
    """Mid rows (layers 2, 3) of the Lean definition (colourRows of maskD), as (layer, h, set)."""
    out = []
    for layer in (2, 3):
        for h in range(5):
            local = labels.index(ALPHA[h])
            if keep[local] == '1':
                for w in pat[local]:
                    out.append((layer, h, frozenset(ALPHA.index(labels[c]) for c in w)))
    return out


def lb(keep):
    return '[' + ', '.join('true' if c == '1' else 'false' for c in keep) + ']'


def main(out_dir, m121):
    M = ast.literal_eval(re.sub(r'\s+', ' ', Path(m121).read_text().split('\n[[')[0]))
    assert len(M) == 121
    first, tables, plans, cert = cm.load()
    key = lambda t, cells: (t, tuple(frozenset(frozenset(w) for w in c) for c in cells))
    pk = {key(t, [[[ALPHA.index(ch) for ch in w] for w in c.split('+')] for c in opt]): j
          for j, (t, opt) in enumerate(plans)}
    toM = {}
    for mm, (t, cells) in enumerate(M):
        j = pk[key(t, cells)]
        toM[j] = mm
    assert sorted(toM) == list(range(121))
    perms = [p for p in (''.join(t) for t in itertools.permutations(ALPHA)) if p[1] != 'x']
    P = lambda s: [ALPHA.index(c) for c in s]
    groups = {}
    for k, proof in cert.items():
        a, b, p, keep = k.split()
        i, j = int(a), int(b)
        if i in KEPT and plans[j][0] < 6:
            groups.setdefault((i, p), []).append((j, keep, proof))
    names = []
    for u in KEPT:
        for s0 in range(0, 96, SL):
            name = f'MidC_{u}_{s0 // SL}'
            body = 'import MidDefs128\nnamespace P20.Chk\nset_option maxRecDepth 100000\n'
            for n in range(s0, s0 + SL):
                p = perms[n]
                ents, wit = [], [None] * 121
                for e, (j, keep, proof) in enumerate(groups[u, p]):
                    t, pat = M[toM[j]]
                    # coverage: every selection of the same table agreeing on the kept cells
                    for m2, (t2, c2) in enumerate(M):
                        if t2 == t and all(keep[r] == '0' or c2[r] == pat[r] for r in range(5)):
                            assert wit[m2] is None
                            wit[m2] = e
                    used = set()
                    rows, chain = cm.convert(first[u][1], plans[j][1],
                                             keep, p, proof, used)
                    # E89 row order -> Lean row order (first colour identical; midpoint by cell and word set)
                    nfirst = sum(1 for r in rows if r[0] < 2)
                    lr = lean_rows_mid(pat, keep, p)
                    sig = []
                    for r, (layer, h, ls) in enumerate(rows):
                        if layer < 2:
                            sig.append(r)
                        else:
                            sig.append(nfirst + lr.index((layer, h, frozenset(ls))))
                    assert sorted(sig) == list(range(len(rows)))
                    def vmap(v):
                        return 0 if v == 0 else 5 * sig[(v - 1) // 5] + (v - 1) % 5 + 1
                    ch2 = [(sig[neg], [sig[q] for q in pos], adj, kid, [(c, [vmap(v) for v in cyc]) for c, cyc in cycs])
                           for neg, pos, adj, kid, cycs in chain]
                    ents.append(f'⟨{t}, {lb(keep)}, {repr(pat)}, [' + ', '.join(lstep(x) for x in ch2) + ']⟩')
                assert None not in wit
                body += (f'def {name}.g{n} : List MEntry := [\n  ' + ',\n  '.join(ents) + ']\n'
                         f'def {name}.w{n} : List Nat := {wit}\n'
                         f'theorem {name}.ok{n} : groupOK {u} (P96.getD {n} []) {name}.g{n} {name}.w{n} = true := by\n'
                         f'  decide +kernel\n')
            body += 'end P20.Chk\n'
            open(f'{out_dir}/{name}.lean', 'w').write(body)
            names.append(name)
    # assembly
    o = [f'import {n}' for n in names] + ['import BridgeMid128', 'namespace P20.Chk', '']
    o.append('/-- Every kept first selection and every renaming has covering midpoint certificates. -/')
    o.append('def MidCert (u n : Nat) : Prop := ∃ g w, groupOK u (P96.getD n []) g w = true\n')
    for u in KEPT:
        o.append(f'theorem midU_{u} : ∀ n, n < 96 → MidCert {u} n')
        for n in range(96):
            o.append(f'  | {n}, _ => ⟨_, _, MidC_{u}_{n // SL}.ok{n}⟩')
        o.append('  | _ + 96, h => absurd h (by omega)\n')
    o.append('theorem midAll89 (u : Nat) (hu : u ∈ kept89) (n : Nat) (hn : n < 96) : MidCert u n := by')
    o.append('  simp only [kept89, List.mem_cons, List.mem_nil_iff, or_false] at hu')
    o.append('  rcases hu with ' + '|'.join(['rfl'] * len(KEPT)))
    for u in KEPT:
        o.append(f'  · exact midU_{u} n hn')
    o.append('\nend P20.Chk')
    open(f'{out_dir}/MidAll128.lean', 'w').write('\n'.join(o) + '\n')
    open(f'{out_dir}/mids.txt', 'w').write('\n'.join(names) + '\n')
    print('files', len(names))


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
