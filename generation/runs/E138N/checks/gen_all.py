"""E138N: write every generated module of NN129 / MN129 from checks/data.
usage: gen_all.py OUT   -> OUT/{single,roots,pair,mid,mn}/*.lean
Pass these five folders to E145B/checks/build_p20.py with --override-dir (see build_final.sh)."""
import subprocess, sys
from pathlib import Path
H = Path(__file__).resolve().parent
O = Path(sys.argv[1]).resolve()
D = H / 'data'


def run(script, *a):
    subprocess.run([sys.executable, '-B', H / 'gen' / script, *map(str, a)], check=True)


O.mkdir(parents=True, exist_ok=True)
run('group.py', D, O / 'single')
run('mkroots.py', O / 'roots', O / 'single')
run('mkpair.py', D / 'pair_certs.json.gz', '-', '-', O / 'pair')
run('mkmid.py', D / 'mid_certs.json.gz', O / 'mid')
run('mkmn.py', D / 'mn_certs.json.gz', O / 'mn')
