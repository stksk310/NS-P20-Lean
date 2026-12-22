"""E134 (S5): which E89 renamings survive the empty-column condition, in Lean index conventions.

Atoms are indexed a=0, x=1, i=2, j=3, k=4 (`atomF`).  `perm[c]` is the atom of the first colour
that equals atom `c` of the second (`permFrames`).  Selection u has an empty column among `empties(u)`
(E123A `resS*`, E125H schema B/C; S24: K_a or K_j).  The pure column of each colour is its `x`,
which is full, so a renaming survives iff some choice e1, e2 has perm[1] != e1 and perm[e2] != 1."""

def empties(u):
    if u in (23, 25, 26): return [4]
    if u == 24: return [0, 3]
    return [2]

def keepE(u, v, perm):
    return any(perm[1] != e1 and perm[e2] != 1 for e1 in empties(u) for e2 in empties(v))

def keepM(u, perm):
    """Midpoint partner: perm maps single-colour atoms to midpoint atoms; set by the mid generator."""
    raise NotImplementedError
