#!/usr/bin/env python3
"""Check the additional upstream reader files separately, after a build.
Run as: python3 tools/extra_lean_checks.py --out extra-recheck
Optional --work direct-mode for an existing tree on LEAN_PATH.
"""
from pathlib import Path
import re,subprocess,sys,argparse
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("--work",type=Path,help="direct-mode directory with compiled .olean files on LEAN_PATH")
p.add_argument("--out",type=Path,default=Path("extra-recheck"))
args=p.parse_args()
out=args.out.resolve()
out.mkdir(parents=True,exist_ok=True)
base=Path(__file__).resolve().parents[1]/"lean/UD-Lean-v2"
work=args.work.resolve() if args.work else base
allowed={"propext","Classical.choice","Quot.sound"}
names=["ActualCheck","Audit","EndCheck","FirstCheck","GridCheck","PlaceCheck","SquareCheck","WalkCheck","TestInit"]
failures=[]
count=0
decls=set()
for name in names:
    source=name+".lean"
    if (work/source).read_bytes()!=(base/source).read_bytes(): raise SystemExit("Source mismatch for "+source)
    expected=len(re.findall(r"^#print axioms ",(work/source).read_text(),re.M))
    cmd=([] if args.work else ["lake","env"])+["lean","-j","2","-DwarningAsError=true",source]
    run=subprocess.run(cmd,cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (out/(name+".txt")).write_bytes(run.stdout)
    log=run.stdout.decode()
    reports=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",log,re.M)
    found=set()
    for decl,ax in reports:
        decls.add(decl)
        if ax: found.update(x.strip() for x in ax.split(","))
    ok=run.returncode==0 and not (found-allowed) and expected==len(reports) and "sorryAx" not in log and "error:" not in log
    count+=len(reports)
    if not ok: failures.append(name)
    print(name,"OK" if ok else "FAILED","| exit",run.returncode,"| axiom reports",len(reports),"/",expected,"|",", ".join(sorted(found)) or "none",flush=True)
print("Supplementary axiom reports:",count,"| distinct printed declaration names:",len(decls))
if failures: raise SystemExit("Inspect: "+", ".join(failures))
print("All supplemental reader checks passed. These are separate from the 244-module kernel replay.")
