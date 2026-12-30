from pathlib import Path
import typst,fitz,re,os,sys,json
dst=Path(sys.argv[1]) if len(sys.argv)>1 else Path('proof52')
pname=os.environ.get('DOCNAME','UD-52')
path=dst/(pname+'.typ')
exec(Path('utilities/typeset.py').read_text().split('print(n,')[1].split('path)\n',1)[1])
data=json.loads(typst.query(str(path),'metadata'))
print(len(data),[item["value"] for item in data if item["value"][1]<.85])
