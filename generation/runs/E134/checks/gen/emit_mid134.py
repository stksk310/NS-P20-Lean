"""E134 (S5): emit the E89 midpoint certificate files MidE_u_s.lean, keeping only the renamings that
survive the empty-column condition (the midpoint's pure column is not the single colour's empty
column, `keepM`), and MidAllE134.lean.  Usage: emit_mid134.py OUT_DIR M121_TXT
Certificates are converted exactly as in E128 `emit_mid.py` (read-only import)."""
import sys, itertools, ast, re
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[2] / 'E128/checks/gen'))
import conv_mid as cm
from conv import ALPHA
from emit import lstep
from emit_mid import lean_rows_mid, lb, KEPT
from keep134 import empties

SL = 16


def keepM(u, perm):
    """`perm[c]` is the single colour's atom equal to midpoint atom c; the midpoint's pure column is
    atom 1, which is full, so it is not the single colour's empty column."""
    return any(perm[1] != e for e in empties(u))


def main(out_dir, m121):
    M = ast.literal_eval(re.sub(r'\s+', ' ', Path(m121).read_text().split('\n[[')[0]))
    assert len(M) == 121
    first, tables, plans, cert = cm.load()
    key = lambda t, cells: (t, tuple(frozenset(frozenset(w) for w in c) for c in cells))
    pk = {key(t, [[[ALPHA.index(ch) for ch in w] for w in c.split('+')] for c in opt]): j
          for j, (t, opt) in enumerate(plans)}
    toM = {pk[key(t, cells)]: mm for mm, (t, cells) in enumerate(M)}
    assert sorted(toM) == list(range(121))
    perms = [p for p in (''.join(t) for t in itertools.permutations(ALPHA)) if p[1] != 'x']
    P = lambda s: [ALPHA.index(c) for c in s]
    groups = {}
    for k, proof in cert.items():
        a, b, p, keep = k.split()
        i, j = int(a), int(b)
        if i in KEPT and plans[j][0] < 6:
            groups.setdefault((i, p), []).append((j, keep, proof))
    names, where, nent = [], {}, 0
    for u in KEPT:
        ns = [n for n in range(96) if keepM(u, P(perms[n]))]
        for s in range(0, len(ns), SL):
            name = f'MidE_{u}_{s // SL}'
            body = 'import MidDefs128\nnamespace P20.Chk\nset_option maxRecDepth 100000\n'
            for n in ns[s:s + SL]:
                where[u, n] = name
                p = perms[n]
                ents, wit = [], [None] * 121
                for e, (j, keep, proof) in enumerate(groups[u, p]):
                    t, pat = M[toM[j]]
                    for m2, (t2, c2) in enumerate(M):
                        if t2 == t and all(keep[r] == '0' or c2[r] == pat[r] for r in range(5)):
                            assert wit[m2] is None
                            wit[m2] = e
                    rows, chain = cm.convert(first[u][1], plans[j][1], keep, p, proof, set())
                    nfirst = sum(1 for r in rows if r[0] < 2)
                    lr = lean_rows_mid(pat, keep, p)
                    sig = [r if layer < 2 else nfirst + lr.index((layer, h, frozenset(ls)))
                           for r, (layer, h, ls) in enumerate(rows)]
                    assert sorted(sig) == list(range(len(rows)))
                    def vmap(v):
                        return 0 if v == 0 else 5 * sig[(v - 1) // 5] + (v - 1) % 5 + 1
                    ch2 = [(sig[neg], [sig[q] for q in pos], adj, kid, [(c, [vmap(v) for v in cyc]) for c, cyc in cycs])
                           for neg, pos, adj, kid, cycs in chain]
                    ents.append(f'⟨{t}, {lb(keep)}, {repr(pat)}, [' + ', '.join(lstep(x) for x in ch2) + ']⟩')
                assert None not in wit
                nent += len(ents)
                body += (f'def {name}.g{n} : List MEntry := [\n  ' + ',\n  '.join(ents) + ']\n'
                         f'def {name}.w{n} : List Nat := {wit}\n'
                         f'theorem {name}.ok{n} : groupOK {u} (P96.getD {n} []) {name}.g{n} {name}.w{n} = true := by\n'
                         f'  decide +kernel\n')
            body += 'end P20.Chk\n'
            open(f'{out_dir}/{name}.lean', 'w').write(body)
            names.append(name)
    o = [f'import {n}' for n in names] + ['import MidE134', 'namespace P20.Chk', '']
    o.append('/-- Every kept first selection and every renaming that survives `keepM` has covering midpoint certificates. -/')
    o.append('def MidCertE (u n : Nat) : Prop := ∃ g w, groupOK u (P96.getD n []) g w = true\n')
    for u in KEPT:
        o.append(f'theorem midUE_{u} : ∀ n, n < 96 → keepM {u} (P96.getD n []) = true → MidCertE {u} n')
        for n in range(96):
            if (u, n) in where:
                o.append(f'  | {n}, _, _ => ⟨_, _, {where[u, n]}.ok{n}⟩')
            else:
                o.append(f'  | {n}, _, h => absurd h (by decide)')
        o.append('  | _ + 96, h, _ => absurd h (by omega)\n')
    o.append('theorem midAllE134 (u : Nat) (hu : u ∈ kept89) (n : Nat) (hn : n < 96)')
    o.append('    (hk : keepM u (P96.getD n []) = true) : MidCertE u n := by')
    o.append('  simp only [kept89, List.mem_cons, List.mem_nil_iff, or_false] at hu')
    o.append('  rcases hu with ' + '|'.join(['rfl'] * len(KEPT)))
    for u in KEPT:
        o.append(f'  · exact midUE_{u} n hn hk')
    o.append('\nend P20.Chk')
    open(f'{out_dir}/MidAllE134.lean', 'w').write('\n'.join(o) + '\n')
    open(f'{out_dir}/mids.txt', 'w').write('\n'.join(names) + '\n')
    print('files', len(names), 'renamings', len(where), 'certificates', nent)


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
