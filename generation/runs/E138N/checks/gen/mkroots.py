"""E138N: coverage modules V_<m>.lean (every group covers its table), Keys138.lean (numeric keys of the
group tables), per-root modules R_<y>_<n>.lean and RootsAll138.lean.
usage: mkroots.py OUTDIR GROUPDIR   (compile C.mods, then Keys138, then R.mods, then RootsAll138)"""
import sys, os, re, gzip
OD, GD = sys.argv[1:3]
os.makedirs(OD, exist_ok=True)
def eligible(y): return [c for c in [1, 2, 3, 4, 5, 6, 8, 9] if c % 5 != y]
def markSets(y):
    e = eligible(y)
    return [[c] for c in e] + [[c, d] for c in e for d in e if c < 5 <= d and c != d - 5]
O = ['set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'namespace P20.E138', '']
G = open(f'{GD}/G.mods').read().split()
keys, C = [], []
for i in range(0, len(G), 27):
    part = G[i:i + 27]
    m = f'V_{i // 27}'
    C.append(m)
    L = ['import RootCov138', 'import Surv138'] + [f'import {g}' for g in part] + O
    for g in part:
        L += [f'theorem {g}_cov : {g}.all (coverG survO) = true := by decide +kernel']
        for t in re.finditer(r'^  \(\[([0-9, ]+)\], \[$', open(f'{GD}/{g}.lean').read(), re.M):
            k = 0
            for v in reversed(t[1].split(',')):
                k = 32 * k + int(v)
            keys.append(k)
    open(f'{OD}/{m}.lean', 'w').write('\n'.join(L + ['', 'end P20.E138']) + '\n')
open(f'{OD}/C.mods', 'w').write('\n'.join(C) + '\n')
L = ['import Idx138'] + [f'import {m}' for m in C] + O
L += ['theorem allG_cov : allG.all (coverG survO) = true := by',
      '  simp only [allG, List.all_append, ' + ', '.join(f'{g}_cov' for g in G) + ', Bool.and_self]', '',
      'def keysL : List Nat := [' + ', '.join(map(str, keys)) + ']', '',
      'theorem allG_keys : allG.map (fun e => key10 e.1) = keysL := by decide +kernel', '',
      'theorem allG_wf : allG.all (fun e => wfT e.1) = true := by decide +kernel', '', 'end P20.E138']
open(f'{OD}/Keys138.lean', 'w').write('\n'.join(L) + '\n')
H = ['import Keys138', 'set_option maxRecDepth 100000',
     'set_option maxHeartbeats 0', 'namespace P20.E138', '']
names, per = [], {}
# osKey of every enumerated table, one line per root (order of markSets)
RK = iter(gzip.open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../data/root_keys.txt.gz'), 'rt').read().splitlines())
for y in [0, 2, 3, 4]:
    per[y] = []
    for n, ms in enumerate(markSets(y)):
        m = f'R_{y}_{n}'
        L = H + ['open P20.Chk202 P20.Builder202',
                 f'def {m}_keys : List (Option (Nat × Nat)) := {next(RK)}', '',
                 f'theorem {m}_tabs : (runRoot (rootOf {y} {ms})).map osKey = {m}_keys := by decide +kernel', '',
                 f'theorem {m}_hit : {m}_keys.all (keyHit keysL) = true := by decide +kernel', '',
                 f'theorem {m} : rootOK allG survO (rootOf {y} {ms}) = true :=',
                 '  rootOK_of allG_cov allG_wf allG_keys '
                 f'{m}_tabs {m}_hit', '', 'end P20.E138']
        open(f'{OD}/{m}.lean', 'w').write('\n'.join(L) + '\n')
        names.append(m); per[y].append((m, ms))
open(f'{OD}/R.mods', 'w').write('\n'.join(names) + '\n')
L = [f'import {m}' for m in names] + ['', 'namespace P20.E138', '',
     '/-- the coverage check holds for every root -/', 'theorem allRoots : AllRootsOK allG survO := by',
     '  intro y hy', '  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy',
     '  rcases hy with rfl | rfl | rfl | rfl']
for y in [0, 2, 3, 4]:
    ms_lit = '[' + ', '.join(str(ms) for _, ms in per[y]) + ']'
    alts = ' | '.join('rfl' for _ in per[y])
    L += [f'  · intro ms hms',
          f'    have e : markSets {y} = {ms_lit} := by decide',
          f'    rw [e] at hms',
          f'    simp only [List.mem_cons, List.not_mem_nil, or_false] at hms',
          f'    rcases hms with {alts}',
          '    ' + ' \n    '.join(f'· exact {m}' for m, _ in per[y])]
L += ['', 'end P20.E138']
open(f'{OD}/RootsAll138.lean', 'w').write('\n'.join(L) + '\n')
print(len(names))
