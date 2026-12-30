from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile,ZIP_DEFLATED
import sys,subprocess,shutil
base=Path(__file__).parent.parent
out=Path('/mnt/data')
out.mkdir(exist_ok=True)
s=sys.argv[1]
src=base/('proof'+s)
name='UD-'+s
check='check'+s+'.py'
scripts = [check] + (["cert4.py","cert4ind.py"] if s!="52" else [])
for item in scripts:
    shutil.copyfile(base/'utilities'/item,src/item)
log=b"".join(subprocess.check_output([sys.executable,script],cwd=src) for script in scripts)
(src/'checks.txt').write_bytes(log)
files=[src/(name+ext) for ext in ['.md','.pdf','.typ']]+[src/p for p in ['README.md',*scripts,'checks.txt']]
for ext in ['.pdf','.md']:
    shutil.copyfile(src/(name+ext),out/(name+ext))
sums=src/'SHA256SUMS'
sums.write_text(''.join(f"{sha256(f.read_bytes()).hexdigest()}  {f.name}\n" for f in files))
subprocess.run(['sha256sum','-c',sums.name],cwd=src,check=True)
with ZipFile(out/(name+'.zip'),'w',ZIP_DEFLATED,compresslevel=9) as fp:
    for f in [*files,sums]: fp.write(f,name+'/'+f.name)
with ZipFile(out/(name+'.zip')) as fp: assert not fp.testzip()
print(log.decode(),out/(name+'.zip'))
