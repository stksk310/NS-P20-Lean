"""Rebuild every generated module from the certificate data and compare it with P20/Certificates.

usage: python3 generation/regenerate.py        (about 1 to 2 minutes, standard library only)

This is a reproducibility check. It is not needed for the proof: Lean reads only the .lean files.
The scripts and data under runs/ are copied unchanged from the research repository.
"""
import re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.dont_write_bytecode = True
from fastproof import fast

HERE = Path(__file__).resolve().parent
RUNS = HERE / "runs"
CERT = HERE.parent / "P20/Certificates"

def py(script, *args):
    r = subprocess.run([sys.executable, "-B", str(RUNS / script), *map(str, args)], capture_output=True, text=True)
    if r.returncode: sys.exit(f"FAIL {script}\n{r.stdout[-2000:]}\n{r.stderr[-2000:]}")
    return r.stdout

def ported(t, folder):
    """The generated text with the module header of this package and the faster checkers of P20/Fast."""
    L, i = t.split("\n"), 0
    while i < len(L) and (L[i].startswith("import ") or not L[i].strip()): i += 1
    return fast(folder, "\n".join(["module", ""] + ["public " + l for l in L[:i] if l.strip()]
                                  + ["", "@[expose] public section", ""] + L[i:]))

def main():
    with tempfile.TemporaryDirectory() as t:
        out = Path(t); gen = out / "gen"; side = out / "side"
        for d in (gen, side / "a", side / "b"): d.mkdir(parents=True)
        def chain(n):
            (gen / f"C{n}.lean").write_text(py("E133S/checks/gen133.py", RUNS / "E88/checks/global_certificate.json",
                RUNS / "E131P/receipts/table_all.json", n, RUNS / "E123A/checks"))
        with ThreadPoolExecutor(4) as ex:
            jobs = [ex.submit(chain, n) for n in range(104)]
            jobs.append(ex.submit(py, "E128/checks/gen/emit2.py", side / "a"))
            jobs.append(ex.submit(py, "E134/checks/gen/emit_mid134.py", gen, RUNS / "E145B/checks/m121.txt"))
            jobs.append(ex.submit(py, "E139/checks/gen/emit139.py", gen))
            jobs.append(ex.submit(py, "E139/checks/gen/emit139b.py", gen))
            jobs.append(ex.submit(py, "E138N/checks/gen_all.py", out / "gen_all"))
            for j in jobs: j.result()
        made = {f.stem: f for f in gen.glob("*.lean")}
        made["Sel128"] = side / "a/Sel128.lean"
        for f in (out / "gen_all").glob("*/*.lean"): made[f.stem] = f
        bad, n = [], 0
        for f in sorted(CERT.rglob("*.lean")):
            n += 1
            # only the module header and the module paths in the import lines differ
            short = lambda t: re.sub(r"^public import P20\.(\S+\.)?", "public import ", t, flags=re.M)
            if f.stem not in made or short(ported(made[f.stem].read_text(), f.parent.name)) != short(f.read_text()): bad.append(f.stem)
        if bad: sys.exit(f"{len(bad)} of {n} modules differ: {bad[:20]}")
        print(f"all {n} generated modules agree with P20/Certificates")

main()
