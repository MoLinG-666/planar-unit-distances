import os,subprocess as sp,shutil
from pathlib import Path
p=Path('/dev/shm/udlean/math')
b=p/'cache'
def getsize():
 return (shutil.disk_usage(p).free>>20)
os.chdir(p)
allm=sorted(b.glob('*.ltar'))
keep={'olean','ir','sig','server','private'}
for i in range(0,len(allm),180):
 chunk=allm[i:i+180]
 if getsize()<450: print('free left',getsize(),flush=True);break
 sp.run(['leantar','-x','--jobs','3',*chunk],check=True)
 print(i,getsize(), flush=True)
 for root,ds,fs in os.walk(p/'.lake'):
  for fil in fs:
   if fil.split('.')[-1] not in keep:(Path(root)/fil).unlink()
print('Finished',getsize())
