"""E138N: pair-stage modules, one per survivor pair (A, B) with A <= B.
usage: mkpair.py FULLDIR TAILCASES.json TAILTRACES.json OUTDIR [SURV.json]
   or: mkpair.py ../data/pair_certs.json.gz - - OUTDIR   (from the kept certificates)
(with SURV.json, different-edge cases failing the bounds filter bndOK are left out; needs fits.py on PYTHONPATH)
Writes P_<n>_<b>.lean: certificates E_n_b_k (one kernel theorem V_n_b_k each), the list C_n_b,
coverage C_n_b_cov (covB, no certificate evaluation) and validity C_n_b_valid (ValidP);
P.mods; PairIdx138.lean (pairCov138 : PairCov)."""
import json, glob, sys, os, collections
FD, TC, TT, OD = sys.argv[1:5]
SURV = json.load(open(sys.argv[5])) if len(sys.argv) > 5 else None
SAME = [[2, 1, 0, 3, 4], [2, 1, 0, 4, 3]]


def union(ws):
    m = 0
    for w in ws:
        m |= w
    return m


def pop(m):
    return bin(m).count('1')


def transfer10(words):
    """mirror of Builder202.transfer10 (computeSupport20 on words.map wordsUnion, broad=false, cells 10..19)"""
    from fits import transfer10 as t10
    return t10(words)


def trM(ms, pm):
    from fits import trM as t
    return t(ms, pm)


def bnd_shift(lA, hA, lB, hB, sh):
    for c in range(10):
        d = (c + sh) % 10
        a = hA[c] & hB[d]
        if (lA[c] | lB[d]) & ~a or a == 0:
            return False
    return True


def bnd_ok(wA, wB, pm):
    """mirror of Bounds138.bndOK"""
    lA, hA = transfer10(wA)
    lB0, hB0 = transfer10(wB)
    lB, hB = trM(lB0, pm), trM(hB0, pm)
    return bnd_shift(lA, hA, lB, hB, 0) or bnd_shift(lA, hA, lB, hB, 5)
os.makedirs(OD, exist_ok=True)
grp = collections.defaultdict(list)
if FD.endswith('.json.gz'):
    # the certificates kept in the repository: [[A, B, perm, extra, steps], ...]
    import gzip
    for A, B, pm, ex, st in json.load(gzip.open(FD, 'rt')):
        grp[(A, B)].append((pm, ex, st))
    TC = None
for f in ([] if TC is None else sorted(glob.glob(f'{FD}/c*.json'))):
    n = f.split('/')[-1][1:4]
    if not os.path.exists(f'{FD}/t{n}.json'):
        print('missing', n, file=sys.stderr); continue
    C = json.load(open(f)); T = json.load(open(f'{FD}/t{n}.json'))
    assert len(C) == len(T)
    for c, t in zip(C, T):
        if t['steps'] == 'FAIL' or c['A'] > c['B']:
            continue
        if SURV is not None and c['perm'] not in SAME and not bnd_ok(SURV[c['A']][2], SURV[c['B']][2], c['perm']):
            continue
        grp[(c['A'], c['B'])].append((c['perm'], None, t['steps']))
for c, t in ([] if TC is None else zip(json.load(open(TC)), json.load(open(TT)))):
    assert t['steps'] != 'FAIL'
    if c['A'] <= c['B']:
        grp[(c['A'], c['B'])].append((c['perm'], c['extra'], t['steps']))
H = ['import PairCov138', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0',
     'namespace P20.E138', 'open P20.Chk202 P20.Builder202', '']
mods = []
NS = 33
ncert = 0
for A in range(NS):
    for B in range(A, NS):
        m = f'P_{A}_{B}'
        L = list(H)
        es = grp[(A, B)]
        names = []
        for k, (pm, ex, st) in enumerate(es):
            exs = 'none' if ex is None else f'some ({ex[0]}, {ex[1]})'
            e = f'E_{A}_{B}_{k}'
            names.append(e)
            L.append(f'def {e} : PEnt := ({pm}, {exs},\n  {st})')
            L.append(f'theorem V_{A}_{B}_{k} : checkPairCase (survO.getD {A} default).2.2 (survO.getD {B} default).2.2')
            L.append(f'    {e}.1 false (samePerms.contains {e}.1) {e}.2.1 {e}.2.2 = true := by decide +kernel')
            L.append('')
        ncert += len(es)
        L.append(f'def C_{A}_{B} : List PEnt := [' + ', '.join(names) + ']')
        L.append('')
        L.append(f'theorem C_{A}_{B}_cov : covB (survO.getD {A} default).1 (survO.getD {B} default).1 '
                 f'(survO.getD {A} default).2.2 (survO.getD {B} default).2.2 C_{A}_{B} = true := by')
        L.append('  decide +kernel')
        L.append('')
        L.append(f'theorem C_{A}_{B}_valid : ValidP (survO.getD {A} default).2.2 (survO.getD {B} default).2.2 C_{A}_{B} := by')
        L.append('  intro c hc')
        if names:
            L.append(f'  simp only [C_{A}_{B}, List.mem_cons, List.not_mem_nil, or_false] at hc')
            if len(names) == 1:
                L.append('  subst hc')
                L.append(f'  exact V_{A}_{B}_0')
            else:
                L.append('  rcases hc with ' + ' | '.join('rfl' for _ in names))
                for k in range(len(names)):
                    L.append(f'  · exact V_{A}_{B}_{k}')
        else:
            L.append(f'  simp [C_{A}_{B}] at hc')
        L += ['', 'end P20.E138']
        open(f'{OD}/{m}.lean', 'w').write('\n'.join(L) + '\n')
        mods.append(m)
import gzip
with gzip.open(f'{OD}/pair_certs.json.gz', 'wt') as fo:
    json.dump([[A, B, pm, ex, st] for (A, B), es in sorted(grp.items()) for pm, ex, st in es], fo, separators=(',', ':'))
open(f'{OD}/P.mods', 'w').write('\n'.join(mods) + '\n')
L = [f'import {m}' for m in mods] + ['', 'namespace P20.E138', '']
L.append('def pairRows : List (List (List PEnt)) := [')
L.append(',\n'.join('  [' + ', '.join(('C_%d_%d' % (A, B)) if B >= A else '[]' for B in range(NS)) + ']' for A in range(NS)) + ']')
L.append('')
for A in range(NS):
    L.append(f'theorem pairRow_{A} : ∀ b < {NS}, {A} ≤ b →')
    L.append(f'    covB (survO.getD {A} default).1 (survO.getD b default).1 (survO.getD {A} default).2.2 '
             f'(survO.getD b default).2.2 ((pairRows.getD {A} []).getD b []) = true ∧')
    L.append(f'    ValidP (survO.getD {A} default).2.2 (survO.getD b default).2.2 ((pairRows.getD {A} []).getD b []) := by')
    L.append('  intro b hb hab')
    L.append('  rcases (by omega : ' + ' ∨ '.join(f'b = {B}' for B in range(A, NS)) + ') with ' +
             ' | '.join('rfl' for _ in range(A, NS)))
    for B in range(A, NS):
        L.append(f'  · exact ⟨C_{A}_{B}_cov, C_{A}_{B}_valid⟩')
    L.append('')
L.append('theorem survO_len : survO.length = 33 := rfl')
L.append('')
L.append('theorem pairCov138 : PairCov := by')
L.append('  apply pairCov_of (fun n b => (pairRows.getD n []).getD b [])')
L.append('  intro n hn b hb hnb')
L.append('  rw [survO_len] at hn hb')
L.append('  rcases (by omega : ' + ' ∨ '.join(f'n = {A}' for A in range(NS)) + ') with ' +
         ' | '.join('rfl' for _ in range(NS)))
for A in range(NS):
    L.append(f'  · exact pairRow_{A} b hb hnb')
L += ['', 'end P20.E138']
open(f'{OD}/PairIdx138.lean', 'w').write('\n'.join(L) + '\n')
print(len(mods), 'modules', ncert, 'certs', file=sys.stderr)
