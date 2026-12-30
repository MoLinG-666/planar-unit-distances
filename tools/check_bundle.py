#!/usr/bin/env python3
"""Offline reproducibility checks. This program does not invoke the Lean kernel."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
import sys, subprocess, os, re, json, argparse

if not __debug__:
    raise SystemExit("Disable -O and PYTHONOPTIMIZE before checking.")
root=Path(__file__).resolve().parents[1]
pkg=root/"lean/UD-Lean-v2"
reports=root/"reports/final"
proof=root/"proof36"
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--no-root-manifest",action="store_true",help="Only for preparing a new release before generating its root manifest")
opt=parser.parse_args()

def check_manifest(folder):
    lines=(folder/"SHA256SUMS").read_text(encoding="utf-8").splitlines()
    seen=set()
    for line in lines:
        dg,path=line.split("  ",1)
        assert re.fullmatch("[0-9a-f]{64}",dg),line
        assert path not in seen and not Path(path).is_absolute() and ".." not in Path(path).parts,path
        file=folder/path
        assert file.is_file() and not file.is_symlink(),path
        assert sha256(file.read_bytes()).hexdigest()==dg,path
        seen.add(path)
    print("SHA256 OK",folder.relative_to(root) if folder!=root else "root",len(seen),"files")
    return seen

if not opt.no_root_manifest: check_manifest(root)
for f in [pkg,proof,root/"archive/proof52",root/"archive/UD-Lean-v1"]: check_manifest(f)
sys.stdout.flush()
subprocess.run([sys.executable,"-I",str(root/"tools/check_sources.py")],check=True)
idx=subprocess.check_output([sys.executable,"-I",str(root/"tools/module_index.py")])
assert idx.replace(b"\r\n",b"\n")==(reports/"module-index.log").read_bytes()
print(idx.decode("utf-8"),end="")
T=10**45
B=Q(151,50)
L=2*10**33
lean=Q(1,2700*T**3)
prior=Q(1,2700*(5*10**48)**3)
assert lean==Q(1,27*10**137)
assert prior==Q(1,3375*10**146)
assert lean/prior==125000000000
assert Q(4,3)-Q(5,4)==Q(1,12)
assert 0<prior<lean<Q(1,10**36)<(B-3)/(9*L-6*B)<Q(1,12)
assert 2*B-4==Q(51,25)
assert Q(323051315641,11812500000)<Q(274,10)
print("Exponent arithmetic OK; Lean saving / baseline saving =",int(lean/prior))
versions=json.loads((pkg/"lake-manifest.json").read_text())["packages"]
mathlib,=[x for x in versions if x["name"]=="mathlib"]
assert mathlib["inputRev"]=="v4.37.1" and mathlib["rev"]=="58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
assert (pkg/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.37.1"
assert "version 4.37.1" in (reports/"version.txt").read_text()
full=(reports/"full.log").read_text()
for stem,expected in [("QuantCheck",57),("PlainCheck",1)]:
    log=(reports/(stem+".txt")).read_text()
    assert log in full
    src=(pkg/(stem+".lean")).read_text()
    ax=[x for x in log.splitlines() if "depends on axioms:" in x]
    assert len(ax)==expected==len(re.findall("^#print axioms ",src,re.M))
    assert all(x.endswith("depends on axioms: [propext, Classical.choice, Quot.sound]") for x in ax)
    assert f"{stem} passed {expected} axiom checks." in full
    if stem=="QuantCheck":
        assert "'unit_distances' depends on axioms:" in log
        assert "'RichCircles.Quant.unit_distance_explicit' depends on axioms:" in log
    print(stem,"saved axiom reports OK:",len(ax))
assert "sorryAx" not in full and "error:" not in full
assert "A * ↑P.card ^ (4 / 3 - 1 / (2.7 * 10 ^ 138))" in full
assert "Sym2.lift" in full and "P.sym2" in full
replay=(reports/"kernel-replay.txt").read_text()
assert replay.strip().splitlines()==["Replaying 5809 declarations in 244 local modules","Kernel replay succeeded."]
assert replay in full and full.rstrip().endswith("Lean replay and axiom checks passed.")
for name in ("PlainCheck.txt","QuantCheck.txt","kernel-replay.txt","version.txt"):
    assert (reports/name).read_bytes()==(pkg/"reports"/name).read_bytes()
assert (reports/"verify-times.txt").read_text().rstrip().endswith("Exit status 0")
extra=(reports/"extra-checks.log").read_text()
supp=0
supp_names=set()
for stem in ["ActualCheck","Audit","EndCheck","FirstCheck","GridCheck","PlaceCheck","SquareCheck","WalkCheck","TestInit"]:
    log=(reports/"extra"/(stem+".txt")).read_text()
    src=(pkg/(stem+".lean")).read_text()
    count=len(re.findall("^#print axioms ",src,re.M))
    assert f"{stem} OK | exit 0 | axiom reports {count} / {count}" in extra
    assert "sorryAx" not in log and "error:" not in log
    lines=[x for x in log.splitlines() if "depends on axioms:" in x or "does not depend on any axioms" in x]
    assert len(lines)==count
    for x in lines:
        supp_names.add(x.split("'")[1])
        if "depends on axioms:" in x:
            assert set(x.split("[")[-1].rstrip("]").split(", "))<={"propext","Classical.choice","Quot.sound"}
    supp+=count
assert supp==520 and len(supp_names)==506
assert f"Supplementary axiom reports: {supp} | distinct printed declaration names: {len(supp_names)}" in extra
print("Recorded supplemental checks OK:",supp,"axiom reports across eight reader files, plus TestInit.")
print("Recorded Lean outputs match the earlier v2 run. No Lean process was started by this program.")
md=(proof/"UD-36.md").read_text()
assert [int(n) for n in re.findall(r"^## (\d+)\.",md,re.M)]==list(range(1,14))
style=(root/"utilities/style.typ").read_text()
tsrc=(proof/"UD-36.typ").read_text()
assert tsrc.startswith(style)
typ=root/"manuscript"
joined=style+"\n"+(typ/"front.typ").read_text()+"\n"+tsrc[len(style):]+"\n"+(typ/"end.typ").read_text()+"\n"
assert joined==(typ/"UD-Final.typ").read_text()
assert sha256((typ/"UD-Final.pdf").read_bytes()).hexdigest() in (reports/"typeset.log").read_text()
assert len(re.findall(r"^#eqn\(",tsrc,re.M))==158
reprod=(reports/"pdf-reproduction.log").read_text()
for src in (proof/"UD-36.md",proof/"UD-36.typ",typ/"UD-Final.typ"):
    assert sha256(src.read_bytes()).hexdigest() in reprod,src
assert "22/22 page boxes, text and RGB rasterizations match" in reprod
assert "20/20 page boxes, text and RGB rasterizations match" in reprod
print("Manuscript source assembly OK: 13 sections; 158 display equations in UD-36.")
out=b""
for s in ["check36","cert4","cert4ind"]:
    print("Running",s+".py",flush=True)
    data=subprocess.check_output([sys.executable,"-I","-X","utf8",s+".py"],cwd=proof)
    normalized=data.replace(b"\r\n",b"\n")
    assert normalized==(reports/(s+".log")).read_bytes(),s
    out+=normalized
assert out==(proof/"checks.txt").read_bytes()==(reports/"arithmetic.log").read_bytes()
print(out.decode("utf-8"),end="")
print("All offline source, report, and arithmetic checks passed.")
print("To rerun Lean, use bash check.sh in lean/UD-Lean-v2.")
