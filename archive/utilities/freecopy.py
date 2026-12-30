from pathlib import Path
import filecmp, os
p=Path('/dev/shm/udlean')
assert (p/'sq').is_mount()
for sub in ['lib','bin','include']:
    for base,ds,fs in os.walk(p/sub,topdown=False):
        for f in fs:
            src=Path(base)/f
            dst=p/'sq'/src.relative_to(p)
            if src.is_symlink():
                assert dst.is_symlink() and src.readlink()==dst.readlink()
            else:
                assert src.is_file() and dst.is_file() and filecmp.cmp(src,dst,shallow=False)
            src.unlink()
        if not any(Path(base).iterdir()):Path(base).rmdir()
