"""Assemble and render the archival paper from locally supplied files.
Run from any directory. Requires typst and PyMuPDF only.
"""
from pathlib import Path
import re,sys,os,json
import fitz,typst
from hashlib import sha256
if not __debug__: raise SystemExit("Enable assertions.")
root=Path(__file__).resolve().parents[1]
out=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else root/"rebuilt"
out.mkdir(parents=True,exist_ok=True)
paper=root/"proof36"
parts=root/"manuscript"
source=(paper/"UD-36.typ").read_text()
style=(root/"utilities/style.typ").read_text()
assert source.startswith(style)
body=source[len(style):]
front=(parts/"front.typ").read_text()
end=(parts/"end.typ").read_text()
full=style+"\n"+front+"\n"+body+"\n"+end+"\n"
assert full.count(body)==1
outsrc=out/"UD-Final.typ"
outsrc.write_text(full)
print("Python",sys.version.split()[0],"| typst",typst.__version__,"| PyMuPDF",fitz.VersionBind)
print("Manuscript body SHA-256",sha256(body.encode()).hexdigest())
print("Typst source SHA-256",sha256(full.encode()).hexdigest())
print("Body copied unchanged from UD-36.typ after stylesheet.")
try:
    rendered,warnings=typst.compile_with_warnings(str(outsrc))
except Exception as e:
    print(getattr(e,"diagnostic",str(e)))
    raise
for w in warnings: print(getattr(w,"diagnostic",str(w)))
print("Typst warnings:",len(warnings))
(out/"UD-Final.pdf").write_bytes(rendered)
base=fitz.open(paper/"UD-36.pdf")
doc=fitz.open(out/"UD-Final.pdf")
print("Base pages:",len(base),"| Archived pages:",len(doc))
assert len(doc)==len(base)+2
def prooftext(page):
    return page.get_text(clip=fitz.Rect(0,46,page.rect.width,page.rect.height-43))
match=0
for i,page in enumerate(doc):
    txt=page.get_text()
    assert not any(token in txt for token in ["\ufffd","TAG","�"]),(i+1,"text conversion problem")
    assert len(txt)>90,(i+1,"empty page")
    for x0,y0,x1,y1,val,*_ in page.get_text("blocks"):
        if x0<25 or x1>page.rect.width-25 or y0<10 or y1>page.rect.height-10:
            raise AssertionError((i+1,"block outside safety margins",x0,y0,x1,y1,val[:50]))
    if 0<i<len(doc)-1:
        first=prooftext(base[i-1]);last=prooftext(page)
        if first==last: match+=1
        else: print("Typesetting differs from original on page",i+1)
    if os.environ.get("PROOFSHEETS") and i in (0,1,len(doc)-2,len(doc)-1):
        page.get_pixmap(matrix=fitz.Matrix(1.4,1.4)).save(out/("preview-%d.png"%(i+1)))
print("Matching inner text blocks (headers/footers removed):",match,"/",len(base))
print("Display equations from UD-36:",len(re.findall(r"^#eqn\(",body,re.M)))
print("PDF outline entries:",len(doc.get_toc()))
print("No replacement characters, unresolved tag placeholders or margin overflows detected.")
print("PDF SHA-256",sha256(rendered).hexdigest())
