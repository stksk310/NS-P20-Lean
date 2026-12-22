"""E138N: grouped single-colour certificate modules (non-midpoint).
usage: group.py DATADIR OUTDIR [N=60]
Reads the case/trace JSON (.json.gz) of all single-colour families, groups the certificates by
table, writes Lean modules G_<n>.lean (`def G_n : List Group` + `groupOK false G_n = true`),
the index module Idx138.lean and the survivor list Surv138.lean."""
import json, gzip, sys, os, collections
D, OD = sys.argv[1], sys.argv[2]
N = int(sys.argv[3]) if len(sys.argv) > 3 else 60
def load(n): return json.load(gzip.open(f'{D}/{n}.json.gz'))
ent, surv = [], []
def add(c, t, stage=None):
    steps = '[]' if t['steps'] is None else t['steps']
    ent.append((tuple(c['tab']), c['split'], c['words'], c['stage'] if stage is None else stage, steps))
tf = {t['key']: t for t in load('tfam')}
for c in load('cfam'):
    if c['route'] in ('C', 'D', 'F'):
        add(c, tf[c['key']])
for c, t in zip(load('cx'), load('tx')):
    assert c['key'] == t['key']; add(c, t)
for c, t in zip(load('co'), load('to')):
    assert c['key'] == t['key']
    if t['steps'] == 'FAIL':
        surv.append((tuple(c['tab']), c['split'], c['words']))
    else:
        add(c, t)
cu3 = load('cu3'); tu3 = load('tu3')
f1 = {t['key']: t for t in load('tu3f')}; c1 = {c['key']: c for c in load('cu3f')}
f2 = {t['key']: t for t in load('tu3g')}; c2 = {c['key']: c for c in load('cu3g')}
for c, t in zip(cu3, tu3):
    assert c['key'] == t['key']
    if t['steps'] != 'FAIL':
        add(c, t)
    elif f1[c['key']]['steps'] != 'FAIL':
        add(c1[c['key']], f1[c['key']])
    else:
        add(c2[c['key']], f2[c['key']])
assert all(e[4] != 'FAIL' for e in ent)
keys = [(e[0], e[1], json.dumps(e[2])) for e in ent]
assert len(keys) == len(set(keys)), 'duplicate family'
grp = collections.defaultdict(list)
for e in ent:
    grp[e[0]].append(e)
tabs = sorted(grp)
os.makedirs(OD, exist_ok=True)
mods, cur, size = [], [], 0
for t in tabs:
    if cur and size + len(grp[t]) > N:
        mods.append(cur); cur, size = [], 0
    cur.append(t); size += len(grp[t])
mods.append(cur)
H = ['import Cert138', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0',
     'namespace P20.E138', 'open P20.Chk202 P20.Builder202', '']
names = []
for n, ts in enumerate(mods):
    m = f'G_{n}'
    L = list(H) + [f'def {m} : List Group := [']
    gs = []
    for t in ts:
        cs = ',\n    '.join(f'({sp}, {json.dumps(ws).replace(" ", "")}, {st}, {steps})' for (_, sp, ws, st, steps) in grp[t])
        gs.append(f'  ({list(t)}, [\n    {cs}])')
    L.append(',\n'.join(gs) + ']')
    L += ['', f'theorem {m}_ok : groupOK false {m} = true := by decide +kernel', '', 'end P20.E138']
    open(f'{OD}/{m}.lean', 'w').write('\n'.join(L) + '\n')
    names.append(m)
open(f'{OD}/G.mods', 'w').write('\n'.join(names) + '\n')
# index
L = [f'import {m}' for m in names] + ['', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0',
     'namespace P20.E138', '',
     '/-- all grouped single-colour certificates (non-midpoint) -/',
     'def allG : List Group :=', '  ' + ' ++\n  '.join(names), '',
     'theorem allG_ok : groupOK false allG = true := by',
     '  simp only [allG, groupOK_append, ' + ', '.join(f'{m}_ok' for m in names) + ', Bool.and_self]', '',
     'end P20.E138']
open(f'{OD}/Idx138.lean', 'w').write('\n'.join(L) + '\n')
L = ['namespace P20.E138', '', '/-- single-colour families with no certificate (E102 O-survivors) -/',
     'def survO : List (List Nat × Nat × List (List Nat)) := [']
L.append(',\n'.join(f'  ({list(t)}, {sp}, {json.dumps(ws).replace(" ", "")})' for (t, sp, ws) in surv) + ']')
L += ['', 'end P20.E138']
open(f'{OD}/Surv138.lean', 'w').write('\n'.join(L) + '\n')
print(len(ent), 'certs', len(tabs), 'tables', len(mods), 'modules', len(surv), 'survivors',
      collections.Counter(e[3] for e in ent), file=sys.stderr)
