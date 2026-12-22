"""E139 (S13): renamings kept when the two single colours must share their empty column.
Conventions as in E134 keep134.py: atoms a=0, x=1, i=2, j=3, k=4; perm[c] is the atom of the
first colour equal to atom c of the second (`permFrames`)."""
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[3] / "E134/checks/gen"))
from keep134 import empties


def keepC(u, v, perm):
    return any(perm[e2] == e1 and perm[1] != e1 for e1 in empties(u) for e2 in empties(v))
