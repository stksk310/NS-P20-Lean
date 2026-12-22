"""Source audit: python3 scripts/check_sources.py

1. every module below P20/ is reached from P20.lean, and the external imports are exactly the three expected ones;
2. no source contains sorry, admit, axiom, native_decide or a construct that bypasses the kernel;
3. SHA256SUMS lists every distributed file, and every file agrees with it.
"""
import hashlib, re, sys
from pathlib import Path

EXTERNAL = {"Std", "Lean.Elab.Tactic.Basic", "Lean.Meta.Tactic.Clear"}
ROOT = Path(__file__).resolve().parents[1]
BAD = re.compile(rb"\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom|unsafe|run_cmd|run_elab"
                 rb"|implemented_by|extern|addDecl\w*|skipKernelTC)\b")
seen, ext, todo = set(), set(), ["P20"]
while todo:
    m = todo.pop()
    if m in seen: continue
    seen.add(m)
    f = ROOT / (m.replace(".", "/") + ".lean")
    if not f.exists(): sys.exit(f"missing module {m}")
    b = f.read_bytes()
    if BAD.search(b): sys.exit(f"forbidden token {BAD.search(b)[0].decode()} in {m}")
    for d in re.findall(r"^import (\S+)", b.decode(), re.M):
        (todo.append if d.split(".")[0] == "P20" else ext.add)(d)
have = {".".join(f.relative_to(ROOT).with_suffix("").parts) for f in (ROOT / "P20").rglob("*.lean")} | {"P20"}
if have != seen: sys.exit(f"not reached from P20.lean: {sorted(have - seen)[:10]}")
if ext != EXTERNAL: sys.exit(f"unexpected external imports: {sorted(ext ^ EXTERNAL)}")
sums = [l.split("  ", 1) for l in (ROOT / "SHA256SUMS").read_text().splitlines()]
files = {str(f.relative_to(ROOT)) for f in ROOT.rglob("*") if f.is_file() and f.name != "SHA256SUMS"
         and not {".git", ".lake", "__pycache__"} & set(f.relative_to(ROOT).parts)}
if files != {n for _, n in sums}: sys.exit(f"files and SHA256SUMS differ: {sorted(files ^ {n for _, n in sums})[:10]}")
for h, n in sums:
    if hashlib.sha256((ROOT / n).read_bytes()).hexdigest() != h: sys.exit(f"sha256 mismatch: {n}")
print(f"OK: {len(seen)} modules, external imports {sorted(ext)}, {len(sums)} checksums")
