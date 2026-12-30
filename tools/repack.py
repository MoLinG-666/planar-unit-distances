#!/usr/bin/env python3
"""Make a reproducible, manifest-limited archive of this release.
Ordinary use: python3 -I tools/repack.py ../UD-copy.zip
"""
from pathlib import Path, PurePosixPath
from hashlib import sha256
import re,sys,zipfile,argparse,stat

root=Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("dest",type=Path)
parser.add_argument("--create-manifest",action="store_true",help="Release preparation only, in a clean staging directory with no manifest.")
opt=parser.parse_args()
dest=opt.dest.absolute()
sidecar=dest.with_name(dest.name+".sha256")
if dest.suffix.lower()!=".zip" or dest.exists() or sidecar.exists():
    raise SystemExit("Use a new output name ending in .zip.")
if dest.is_relative_to(root) and ".." not in dest.parts:
    raise SystemExit("Choose a destination outside the deliverable directory.")
manifest=root/"SHA256SUMS"
def digest(data):return sha256(data).hexdigest()
def stop_when(cond,msg):
    if cond: raise SystemExit(msg)
if opt.create_manifest:
    stop_when(manifest.exists(),"Refusing to replace an existing root manifest.")
    allpaths=sorted(root.rglob("*"))
    for f in allpaths:
        stop_when(f.is_symlink() or set(f.parts)&{".git",".venv","__pycache__",".lake"} or f.suffix in {".pyc",".olean",".deb",".so"},"Unexpected file in staging tree: "+str(f))
    body="".join(digest(f.read_bytes())+"  "+f.relative_to(root).as_posix()+"\n" for f in allpaths if f.is_file())
    manifest.write_text(body,encoding="utf-8")
table={}
for line in manifest.read_text(encoding="utf-8").splitlines():
    h,p=line.split("  ",1)
    rel=PurePosixPath(p)
    stop_when(not re.fullmatch("[a-f0-9]{64}",h) or str(rel)!=p or ".." in rel.parts or rel.is_absolute() or p in table or p=="SHA256SUMS" or "\\" in p,"Invalid manifest line "+line)
    table[p]=h
table["SHA256SUMS"]=digest(manifest.read_bytes())
data={}
for p in table:
    f=root/p
    stop_when(f.is_symlink() or not f.resolve().is_relative_to(root),"Invalid path: "+p)
    raw=f.read_bytes()
    stop_when(digest(raw)!=table[p],"Input checksum failed: "+p)
    data["UD-Final/"+p]=raw
print("Root manifest verified:",len(table)-1,"entries")
with zipfile.ZipFile(dest,"x",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for name,raw in sorted(data.items()):
        header=zipfile.ZipInfo(name,(2026,12,30,0,0,0))
        header.create_system=3
        perm=0o755 if name.endswith("/check.sh") else 0o644
        header.external_attr=(stat.S_IFREG|perm)<<16
        z.writestr(header,raw,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
with zipfile.ZipFile(dest) as z:
    stop_when(z.namelist()!=sorted(data),"ZIP member mismatch")
    stop_when(z.testzip() is not None,"CRC check failed")
    for name,raw in data.items():
        stop_when(z.read(name)!=raw,"ZIP file content differs: "+name)
print("Read-back OK, all member contents and CRCs matched:",len(data),"files including the root manifest.")
h=digest(dest.read_bytes())
sidecar.write_text(h+"  "+dest.name+"\n",encoding="utf-8")
print(dest.name, dest.stat().st_size,"bytes")
print("SHA-256",h)
