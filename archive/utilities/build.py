from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import os,sys,subprocess,time,re
os.chdir(os.environ['WORK'])
start = time.time()
files = {str(f)[:-5].replace('/','.'):f for f in [*Path().glob('*.lean'), *Path('RichCircles').glob('*.lean')]}
deps = {n:set(re.findall(r'^(?:public )?(?:meta )?import +([\w.]+)', f.read_text(),re.M)) & files.keys() for n,f in files.items()}
base=set(Path('modules.txt').read_text().strip().split())
ns = set(sys.argv[1:] or list(base))
while not set.union(*(deps[n] for n in ns))<=ns: ns |= set.union(*(deps[n] for n in ns))
pending = ns.copy()
done=set()
Path('logs').mkdir(exist_ok=True)
def build(n):
 f=files[n]; target=f.with_suffix('.olean')
 dt=time.time()
 if target.is_file() and target.stat().st_mtime>max(p.stat().st_mtime for p in [f,*[files[m].with_suffix('.olean') for m in deps[n]]]):
  return 'cached'
 with open(f'logs/{n}.log','w') as fp:
  r=subprocess.run(['lean','-j','2','-DwarningAsError=true','-o',str(target),str(f)],stdout=fp,stderr=subprocess.STDOUT)
 if r.returncode:
  print('FAILED',n,r.returncode,Path(f'logs/{n}.log').read_text()[-1800:],flush=True)
  return False
 return str(round(time.time()-dt,1))+'s'
order={}
def depth(n):
 if n not in order:order[n]=1+max([depth(m) for m in ns if n in deps[m]],default=0)
 return order[n]
for n in ns:depth(n)
jobs=int(os.environ.get('WORKERS',5))
print(len(ns), 'modules,',jobs, 'workers',flush=True)
fails=set()
with ThreadPoolExecutor(max_workers=jobs) as ex:
 futures={}
 while pending or futures:
  ready=sorted((n for n in pending if deps[n]<=done),key=lambda n:(-order[n],n))
  for n in ready[:jobs-len(futures)]:
   futures[ex.submit(build,n)]=n;pending.remove(n)
  if not futures:break
  for res in wait(list(futures),return_when=FIRST_COMPLETED)[0]:
   n=futures.pop(res)
   stat=res.result()
   if stat:
    done.add(n)
    if stat!='cached':print(round(time.time()-start,1),len(done),'/',len(ns),n,stat,flush=True)
   else:fails.add(n)
print('Built',len(done),'in',round(time.time()-start,1),'s, failed',fails,'blocking',len(pending),'modules',flush=True)
if fails or pending:sys.exit(1)
