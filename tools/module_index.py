"""Index this project's simple one-import-per-line Lean syntax. No type checking.
python3 -I tools/module_index.py --index rebuilt-index.tsv
"""
from pathlib import Path
from hashlib import sha256
import argparse, ast, re
from zipfile import ZipFile

if not __debug__:
    raise SystemExit("Enable Python assertions.")
root=Path(__file__).resolve().parents[1]
pkg=root/"lean/UD-Lean-v2"
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--index",type=Path,help="Optional output file for the TSV index")
args=parser.parse_args()

files={'.'.join(p.relative_to(pkg).with_suffix('').parts):p for p in [*pkg.glob("*.lean"),*pkg.glob("RichCircles/*.lean")]}
modules=(pkg/"modules.txt").read_text(encoding="utf-8").split()
names=set(modules)
assert len(modules)==len(names)==244 and names<=files.keys()
roots=ast.literal_eval(re.search(r"^roots = (\[.*\])$",(pkg/"lakefile.toml").read_text(encoding="utf-8"),re.M).group(1))
assert set(roots)=={m for m in names if "." not in m}
raw={k:p.read_text(encoding="utf-8") for k,p in files.items()}
deps={}
for k,s in raw.items():
    lines=[l for l in s.splitlines() if re.match(r"^(?:public |meta )*import\b",l)]
    assert all(re.fullmatch(r"(?:public )?import [\w.]+\s*",l) for l in lines),k
    deps[k]={l.split()[-1] for l in lines}
local={k:ds & files.keys() for k,ds in deps.items()}
for m in names:
    assert local[m]<=names,m
external=set().union(*(deps[k]-names for k in names))
assert all(d.startswith("Mathlib.") for d in external)
def closure(start):
    found=set()
    def visit(k,active):
        if k in active: raise ValueError("Cycle involving "+k)
        if k not in found:
            for m in local[k]: visit(m,active|{k})
            found.add(k)
    for k in start: visit(k,set())
    return found
assert closure(roots)==names
quant=closure(["QuantCheck"])&names
plain=closure(["PlainCheck"])&names
assert names-quant=={"SquareExact","RichCircles"}
assert len(plain)==140
with ZipFile(root/"references/rich.zip") as original:
    rows=["module\tfile\tsha256\tupstream_status\tQuantCheck_imports\tPlainCheck_imports\tdirect_project_imports\tdirect_external_imports"]
    for name in modules:
        rel=files[name].relative_to(pkg).as_posix()
        data=files[name].read_bytes()
        status="changed" if original.read("RichUnitCircles-Lean/"+rel)!=data else "unchanged"
        rows.append("\t".join([name,rel,sha256(data).hexdigest(),status,
                                "yes" if name in quant else "no","yes" if name in plain else "no",
                                " ".join(sorted(local[name]))," ".join(sorted(deps[name]-names))]))
text="\n".join(rows)+"\n"
if args.index: args.index.write_bytes(text.encode("utf-8"))
else: assert (root/"reports/final/module-index.tsv").read_bytes()==text.encode("utf-8")
print("Static project import index. No kernel or compiler invoked.")
print("Explicit Lake roots:",len(roots),"| local replay-list closure:",len(names))
print("Direct local import edges:",sum(len(local[m]) for m in names))
print("Distinct direct external modules for replay-list files:",len(external))
print("QuantCheck transitively imports",len(quant),"of",len(names),"local modules.")
print("Outside its imports but on the replay list:",", ".join(sorted(names-quant)))
print("PlainCheck transitively imports",len(plain),"of",len(names),"local modules.")
print("This index tracks source import statements, not dependencies of individual theorem proofs.")
print("Index SHA-256:",sha256(text.encode("utf-8")).hexdigest())
