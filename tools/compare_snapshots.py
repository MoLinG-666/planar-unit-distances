"""Optional byte-level comparison of the release against the individual earlier ZIPs.
Usage: python3 -I tools/compare_snapshots.py DIRECTORY_WITH_FOUR_ZIPS
No individual ZIP is needed for the ordinary offline check or for a Lean build.
"""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import argparse

root=Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("directory",type=Path)
args=parser.parse_args()
pairs=[
    ("UD-Lean-v1","archive/UD-Lean-v1"),
    ("UD-Lean-v2","lean/UD-Lean-v2"),
    ("UD-36","proof36"),
    ("UD-52","archive/proof52"),
]
for name,folder in pairs:
    base=root/folder
    archive=args.directory/(name+".zip")
    digest=sha256(archive.read_bytes()).hexdigest()
    members={name+"/"+f.relative_to(base).as_posix(): f for f in base.rglob("*") if f.is_file()}
    with ZipFile(archive) as z:
        paths=[p for p in z.namelist() if not p.endswith("/")]
        if len(paths)!=len(members) or set(paths)!=members.keys() or z.testzip() is not None:
            raise SystemExit(f"ZIP member discrepancy or CRC failure in {archive.name}")
        for n in sorted(members):
            if members[n].read_bytes()!=z.read(n):
                raise SystemExit(f"Archived input differs from {n}")
    print(archive.name,"SHA-256",digest)
    print(f"{folder} matches all {len(members)} files byte for byte.")
print("All four earlier file sets preserved.")
