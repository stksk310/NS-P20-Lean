"""E138N: pair-stage modules of the mid colour (open mid family A < 17, thin survivor B < 73).
usage: mkmn.py ../data/mn_certs.json.gz OUTDIR [N=12]
The data file holds [[A, B, perm, extra, steps], ...].  A module Q_<A>_<n> takes consecutive B with
about N certificates: certificates E_A_B_k with one kernel theorem V_A_B_k each, the list C_A_B,
its coverage and validity.  Also Q.mods and MNIdx138.lean (mnCov138 : MNCov)."""
import json, gzip, sys, os, collections
F, OD = sys.argv[1], sys.argv[2]
N = int(sys.argv[3]) if len(sys.argv) > 3 else 12
NA, NB = 17, 73
os.makedirs(OD, exist_ok=True)
grp = collections.defaultdict(list)
for A, B, pm, ex, st in json.load(gzip.open(F, 'rt')):
    grp[(A, B)].append((pm, ex, st))
H = ['import MNCov138', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0',
     'namespace P20.E138', 'open P20.Chk202 P20.Builder202', '']


def stmt(A, B):
    return (f'covM (Nat.blt {B} survO.length) (survM.getD {A} default).1 (survB.getD {B} default).1 '
            f'(survM.getD {A} default).2.2\n      (survB.getD {B} default).2.2 ',
            f'ValidM (survM.getD {A} default).2.2 (survB.getD {B} default).2.2 ')


def pair(A, B):
    L, names = [], []
    for k, (pm, ex, st) in enumerate(grp[(A, B)]):
        exs = 'none' if ex is None else f'some ({ex[0]}, {ex[1]})'
        e = f'EM_{A}_{B}_{k}'
        names.append(e)
        L += [f'def {e} : PEnt := ({pm}, {exs},\n  {st})',
              f'theorem VM_{A}_{B}_{k} : checkPairCase (survM.getD {A} default).2.2 (survB.getD {B} default).2.2',
              f'    {e}.1 true (samePerms.contains {e}.1) {e}.2.1 {e}.2.2 = true := by decide +kernel', '']
    c = f'CM_{A}_{B}'
    cov, val = stmt(A, B)
    L += [f'def {c} : List PEnt := [' + ', '.join(names) + ']', '',
          f'theorem {c}_ok : {cov}{c} = true ∧\n    {val}{c} := by',
          '  refine ⟨by decide +kernel, fun c hc => ?_⟩',
          f'  simp only [{c}, List.mem_cons, List.not_mem_nil, or_false] at hc']
    if len(names) == 1:
        L += ['  subst hc', f'  exact VM_{A}_{B}_0']
    else:
        L += ['  rcases hc with ' + ' | '.join('rfl' for _ in names)]
        L += [f'  · exact VM_{A}_{B}_{k}' for k in range(len(names))]
    return L + ['']


mods = []
for A in range(NA):
    blocks, cur, size = [], [], 0
    for B in range(NB):
        assert grp[(A, B)]
        if cur and size + len(grp[(A, B)]) > N:
            blocks.append(cur); cur, size = [], 0
        cur.append(B); size += len(grp[(A, B)])
    blocks.append(cur)
    for n, bs in enumerate(blocks):
        L = list(H)
        for B in bs:
            L += pair(A, B)
        L += ['end P20.E138']
        open(f'{OD}/Q_{A}_{n}.lean', 'w').write('\n'.join(L) + '\n')
        mods.append(f'Q_{A}_{n}')
open(f'{OD}/Q.mods', 'w').write('\n'.join(mods) + '\n')
L = [f'import {m}' for m in mods] + ['', 'set_option maxRecDepth 100000', 'namespace P20.E138', '',
     'def mnRows : List (List (List PEnt)) := [',
     ',\n'.join('  [' + ', '.join(f'CM_{A}_{B}' for B in range(NB)) + ']' for A in range(NA)) + ']', '']
for A in range(NA):
    L += [f'theorem mnRow_{A} : ∀ b < {NB},',
          f'    covM (Nat.blt b survO.length) (survM.getD {A} default).1 (survB.getD b default).1 (survM.getD {A} default).2.2',
          f'      (survB.getD b default).2.2 ((mnRows.getD {A} []).getD b []) = true ∧',
          f'    ValidM (survM.getD {A} default).2.2 (survB.getD b default).2.2 ((mnRows.getD {A} []).getD b []) := by',
          '  intro b hb',
          '  rcases (by omega : ' + ' ∨ '.join(f'b = {B}' for B in range(NB)) + ') with ' +
          ' | '.join('rfl' for _ in range(NB))]
    L += [f'  · exact CM_{A}_{B}_ok' for B in range(NB)] + ['']
L += [f'theorem survM_len : survM.length = {NA} := rfl', f'theorem survB_len : survB.length = {NB} := rfl', '',
      'theorem mnCov138 : MNCov := by', '  apply mnCov_of (fun n b => (mnRows.getD n []).getD b [])',
      '  intro n hn b hb', '  rw [survM_len] at hn', '  rw [survB_len] at hb',
      '  rcases (by omega : ' + ' ∨ '.join(f'n = {A}' for A in range(NA)) + ') with ' +
      ' | '.join('rfl' for _ in range(NA))]
L += [f'  · exact mnRow_{A} b hb' for A in range(NA)] + ['', 'end P20.E138']
open(f'{OD}/MNIdx138.lean', 'w').write('\n'.join(L) + '\n')
print(len(mods), 'modules', sum(map(len, grp.values())), 'certs', file=sys.stderr)
