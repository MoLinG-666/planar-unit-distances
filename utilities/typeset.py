from pathlib import Path
import subprocess, re, os, sys, shutil
import typst,fitz
root=Path(__file__).parent.parent
os.chdir(root)
src=Path(sys.argv[1]) if len(sys.argv)>1 else Path('paper')
dst=Path(sys.argv[2]) if len(sys.argv)>2 else Path('proof52')
dst.mkdir(exist_ok=True)
pname=os.environ.get('DOCNAME','UD-52')
files=sorted(src.glob('[0-9][0-9].md'))
txt='\n\n'.join(f.read_text().strip() for f in files)+'\n'
(dst/(pname+'.md')).write_text(txt)
ptxt=re.sub(r'\\tag\{(\w+)\}',r'\\text{TAG\1END}',txt)
ptxt=re.sub(r'(?<![\w\d.])\.(\d+)',r'0.\1',ptxt)
ptxt=re.sub(r'([\^_])\.(\d+)',r'\g<1>0.\2',ptxt)
pandoc=shutil.which('pandoc') or '/dev/shm/udlean/doclib/pypandoc/files/pandoc'
p=subprocess.run([pandoc,'-f','markdown','-t','typst','--wrap=none'],input=ptxt,capture_output=True,text=True,check=True)
if p.stderr: print(p.stderr)
path=dst/(pname+'.typ')
body=p.stdout
body=re.sub(r'^(==+ .+)\n<[^>]+>',r'\1',body,flags=re.M)
body=body.replace('○','〇')
n=0
def eq(m):
    global n
    b=m[1].strip(); tag=''
    newb=re.sub(r'upright\("TAG(\w+)END"\)',r'',b)
    if newb!=b:tag=re.search(r'TAG(\w+)END',b)[1]
    n+=1
    return '#eqn(['+'$ '+newb.strip()+' $], "'+tag+'",'+str(n)+')'
body=re.sub(r'^\$ ([^$]+?) \$$',eq,body,flags=re.M)
body=body.replace('0.\\/', '.\\/')
srcpath=Path('utilities/style.typ')
p=srcpath.read_text()+'\n'+body
path.write_text(p)
print(n,'display formulas',body.count('TAG'),'unparsed tags',path)
try:
 out,warns=typst.compile_with_warnings(str(path))
except Exception as err:
 print(err.diagnostic if hasattr(err,'diagnostic') else str(err)); raise
if warns:
 for w in warns[:10]: print(w.diagnostic if hasattr(w,'diagnostic') else str(w))
 print(len(warns),'warnings')
(dst/(pname+'.pdf')).write_bytes(out)
doc=fitz.open(dst/(pname+'.pdf'))
print('pages',len(doc),'pdf',len(out))
alltexts=[]
for i,page in enumerate(doc):
    text=page.get_text()
    alltexts.append(text)
    for b in page.get_text('blocks'):
        a,l,z,d,btext=b[:5]
        if a<28 or z>page.rect.width-28 or d>page.rect.height-14 or l<12:
            print(i+1,round(a,1),round(z,1),btext[:60].replace('\n',' '))
    if i in (0,1,3): page.get_pixmap(matrix=fitz.Matrix(1.4,1.4)).save(dst/f'p{i+1}.png')
(dst/'extract.txt').write_text('\n'.join(alltexts))
