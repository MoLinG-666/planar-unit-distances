"""Cross-check the delivered sources, upstream archive, and optional local work tree.
Use python3 tools/check_sources.py [--work path/to/precompiled/root].
This file checks provenance and timestamps only. It does not replace Lean.
"""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import argparse, difflib, re

if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--work",type=Path)
opts=parser.parse_args()
root=Path(__file__).resolve().parents[1]
pkg=root/"lean/UD-Lean-v2"
def digest(p):
    return sha256(p.read_bytes()).hexdigest()
def lean_files(p):
    return {f.relative_to(p).as_posix():f for f in [*p.glob("*.lean"),*p.glob("RichCircles/*.lean")]}
files=lean_files(pkg)
assert len(files)==256
names=(pkg/"modules.txt").read_text().split()
assert len(names)==len(set(names))==244
module_files={n:files[n.replace(".","/")+".lean"] for n in names}
print("Lean source files:",len(files),"| unique replay modules:",len(names))
extras=sorted(f.name for f in set(files.values())-set(module_files.values()))
print("Files outside replay list:",", ".join(extras))
upstream=root/"references/rich.zip"
assert digest(upstream)=="d81db8733bfd68789effa55f7df01d6cc32437ba8352aeb92b0f803d4aa19def"
print("Original source ZIP SHA-256:",digest(upstream))
with ZipFile(upstream) as z:
    assert z.testzip() is None
    pre="RichUnitCircles-Lean/"
    old={n[len(pre):]:z.read(n) for n in z.namelist() if n.startswith(pre) and n.endswith(".lean")}
    assert not (old.keys()-files.keys())
    added=files.keys()-old.keys()
    changed=sorted(k for k in old if old[k]!=files[k].read_bytes())
    assert len(changed)==23 and added=={"TestInit.lean"}
    print("Changed upstream .lean files:",len(changed))
    print("Additional diagnostic file outside replay:",*added)
    diffs=""
    for key in sorted(files):
        a=old.get(key,b"").decode().splitlines(True)
        b=files[key].read_text().splitlines(True)
        diffs+="".join(difflib.unified_diff(a,b,fromfile="a/"+key if a else "/dev/null",tofile="b/"+key))
    assert diffs==(pkg/"change.patch").read_text()
    print("Full unified diff agrees with change.patch.")
cfg=["modules.txt","lean-toolchain","lakefile.toml","lake-manifest.json","cache-modules.txt","check.sh"]
for k in cfg:
    print(digest(pkg/k),k)
if opts.work:
    w=opts.work
    other=lean_files(w)
    assert files.keys()==other.keys()
    for key,f in files.items():
        assert other[key].read_bytes()==f.read_bytes(),key
    for k in cfg:
        assert (pkg/k).read_bytes()==(w/k).read_bytes(),k
    print("Local work tree matches all 256 Lean sources and six configuration/check files byte for byte.")
    mods={k:w/f.relative_to(pkg) for k,f in module_files.items()}
    def modified(f):
        return f.stat().st_mtime_ns
    for k,f in mods.items():
        t=modified(f.with_suffix(".olean"))
        assert t>=modified(f),k
        deps=set(re.findall(r"^(?:(?:public|meta) )*import +([\w.]+)",f.read_text(),re.M)) & mods.keys()
        for dep in deps:
            assert t>=modified(mods[dep].with_suffix(".olean")),(k,dep)
    print("244 .olean files present. No stale timestamp against source or parsed local imports.")
    print("Timestamp checks supplement the kernel replay. They do not prove binary provenance.")
md="\n\n".join(p.read_text().strip() for p in sorted((root/"baseNext").glob("[0-9][0-9].md")))+"\n"
assert md==(root/"proof36/UD-36.md").read_text()
print("Joined Markdown exactly matches UD-36.md.")
for script in ["check36.py","cert4.py","cert4ind.py"]:
    assert (root/"proof36"/script).read_bytes()==(root/"utilities"/script).read_bytes()
print("All three exact arithmetic scripts match their archived working sources.")
print("Source checks passed.")
