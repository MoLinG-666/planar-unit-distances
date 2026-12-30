import os, requests, threading, time,subprocess as sp, shutil, concurrent.futures
from pathlib import Path
temp=Path('/dev/shm/udlean/math')
temp.mkdir(exist_ok=True)
d=Path('/run/udlean')
target=temp/'cache'
target.mkdir(exist_ok=True)
th=threading.local()
def dl(x):
    m,h=x
    if not hasattr(th,'sess'): th.sess=requests.Session()
    f=target/h
    if f.is_file():return True
    for j in range(6):
        try:
            r=th.sess.get('https://cache.mathlib.org/mathlib4-master/f/'+h,timeout=40)
            if r.status_code!=200:
                if r.status_code==404: break
                time.sleep((j+1)**2)
                continue
            data=r.content
            if data[:3]!=b'LTR':raise ValueError(data[:20])
            f.write_bytes(data)
            return True
        except Exception as e:print(m,str(e)[:60],flush=True);time.sleep(1)
    print('Failed',m,h,flush=True)
    return False

a=[x.split() for x in (d/'hashlist').read_text().splitlines() if x.endswith('.ltar')]
print(len(a),flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=12) as ex:
    for i,r in enumerate(ex.map(dl,a)):
        if i%200==0: print(i, flush=True)
print(sum(x.stat().st_size for x in target.glob("*.ltar")))
