"""E138N: mid-colour certificate modules (stage 2).
usage: mkmid.py ../data/mid_certs.json.gz OUTDIR [N=30]
The data file keeps every family of `midFams` ([table, split, words, steps], steps FAIL when open),
the open representatives under j/k swap (`reps`), and the non-midpoint families whose certificate
needs stage 2 (`surv2`).
Writes MidSurv138.lean (midOpen, midReps, survM, surv2), MC_<n>.lean (MC.mods), MidIdx138.lean."""
import json, gzip, sys, os
D, OD = sys.argv[1], sys.argv[2]
N = int(sys.argv[3]) if len(sys.argv) > 3 else 30
d = json.load(gzip.open(D, 'rt'))
os.makedirs(OD, exist_ok=True)
js = lambda x: json.dumps(x).replace(' ', '')
key = lambda e: f'  ({js(e[0])}, {e[1]}, {js(e[2])})'
opens = [e for e in d['certs'] if e[3] == 'FAIL']


def deflist(name, ty, doc, es):
    return [f'/-- {doc} -/', f'def {name} : List ({ty}) := [', ',\n'.join(key(e) for e in es) + ']', '']


TY = 'List Nat × Nat × List (List Nat)'
L = ['namespace P20.E138', '']
L += deflist('midOpen', TY, 'mid families with no certificate (five cells)', opens)
L += deflist('midReps', TY, 'the open mid families up to the swap of `j` and `k`', d['reps'])
L += deflist('surv2', TY, 'non-midpoint families whose certificate needs a non-midpoint neighbour', d['surv2'])
L += ['end P20.E138']
open(f'{OD}/MidSurv138.lean', 'w').write('\n'.join(L) + '\n')
grp = {}
for e in d['certs']:
    if e[3] != 'FAIL':
        grp.setdefault(json.dumps(e[0]), []).append(e)
mods, cur, size = [], [], 0
for t, es in grp.items():
    if cur and size + len(es) > N:
        mods.append(cur); cur, size = [], 0
    cur.append((t, es)); size += len(es)
mods.append(cur)
names = []
for n, ts in enumerate(mods):
    m = f'MC_{n}'
    L = ['import MidCert138', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0',
         'namespace P20.E138', 'open P20.Chk202 P20.Builder202', '', f'def {m} : List Group := [']
    L.append(',\n'.join(f'  ({t}, [\n    ' + ',\n    '.join(f'({sp}, {js(ws)}, 2, {st})' for _, sp, ws, st in es) + '])'
                        for t, es in ts) + ']')
    L += ['', f'theorem {m}_ok : midGroupOK {m} = true := by decide +kernel', '', 'end P20.E138']
    open(f'{OD}/{m}.lean', 'w').write('\n'.join(L) + '\n')
    names.append(m)
open(f'{OD}/MC.mods', 'w').write('\n'.join(names) + '\n')
L = [f'import {m}' for m in names] + ['', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0',
     'namespace P20.E138', '', 'def allMC : List Group :=', '  ' + ' ++\n  '.join(names), '',
     'theorem allMC_ok : midGroupOK allMC = true := by',
     '  simp only [allMC, midGroupOK_append, ' + ', '.join(f'{m}_ok' for m in names) + ', Bool.and_self]', '',
     'theorem allMC_cov : midCovB allMC = true := by decide +kernel', '',
     'theorem midCov138 : MidCov := midCov_of allMC_ok allMC_cov', '', 'end P20.E138']
open(f'{OD}/MidIdx138.lean', 'w').write('\n'.join(L) + '\n')
print(len(names), 'modules', sum(map(len, grp.values())), 'certs', len(opens), 'open', file=sys.stderr)
