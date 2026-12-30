#!/usr/bin/env python3
from pathlib import Path
import os, shutil, difflib, zipfile, hashlib,sys,subprocess
tag=sys.argv[1] if len(sys.argv)>1 else "v1"
root=Path.cwd()
orig=Path(os.environ["RCD"])
work=Path(os.environ["WORK"])
out=root/"lean"/("UD-Lean-"+tag)
if out.exists():
    assert out.parent == root/"lean" and tag in ("v1","v2","v3","v4")
    shutil.rmtree(out)
shutil.copytree(orig,out,ignore=shutil.ignore_patterns("reports","SHA256SUMS"))
shutil.move(out/"README.md",out/"README-original.md")
shutil.copytree(root/"reports"/tag,out/"reports")
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
diff=""
for f in sorted([*work.glob("*.lean"),*work.glob("RichCircles/*.lean")]):
    assert f.relative_to(work).as_posix()==str(f.relative_to(work))
    name=str(f.relative_to(work))
    dst=out/name
    a=(dst.read_text()).splitlines(True) if dst.exists() else []
    b=f.read_text().splitlines(True)
    if a!=b:
        diff+=''.join(difflib.unified_diff(a,b,fromfile='a/'+name if a else '/dev/null',tofile='b/'+name))
        shutil.copy(f,dst)
for f in sorted(out.rglob("*.lean")):
    assert f.read_bytes() == (work/f.relative_to(out)).read_bytes()
for name in ("check.sh","lakefile.toml","lake-manifest.json","lean-toolchain","modules.txt","cache-modules.txt"):
    assert (out/name).read_bytes()==(work/name).read_bytes()
(out/"change.patch").write_text(diff)
(out/"README.md").write_text((root/"lean"/("README-"+tag+".md")).read_text()+"\n\n原发布包 rich.zip 的 SHA-256 为 "+sha(root/"references"/"rich.zip")+"。\n")
assert 'Kernel replay succeeded.' in (out/"reports"/"kernel-replay.txt").read_text()
files=lambda:sorted(f for f in out.rglob("*") if f.is_file())
(out/"SHA256SUMS").write_text(''.join(sha(f)+'  '+str(f.relative_to(out))+'\n' for f in files()))
dest=Path('/mnt/data')/(out.name+'.zip')
dest.parent.mkdir(parents=True,exist_ok=True)
with zipfile.ZipFile(dest,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for f in files(): z.write(f,str(f.relative_to(out.parent)))
print(tag,len(files()),dest,dest.stat().st_size,sha(dest))
with zipfile.ZipFile(dest) as z:
    assert z.testzip()==None
for f in files():
    if f.suffix=='.lean' and (orig/f.relative_to(out)).exists() and sha(f)!=sha(orig/f.relative_to(out)): print(f.name)

