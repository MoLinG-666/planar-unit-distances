"""Rebuild the final paper and its body, compare the source, text and 72 dpi images.
Requirements: the fonts and packages listed in REPRODUCE.md, plus Pandoc on PATH.
No existing output is modified. Run: python3 tools/check_typeset.py
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import os, sys, shutil, subprocess
import fitz, typst
if not __debug__:
    raise SystemExit("Enable Python assertions.")
root=Path(__file__).resolve().parents[1]
pd=shutil.which("pandoc")
if not pd: raise SystemExit("This optional typesetting check requires Pandoc on PATH.")
print(subprocess.check_output([pd,"--version"],text=True).splitlines()[0])
print("Python",sys.version.split()[0],"| typst",typst.__version__,"| PyMuPDF",fitz.VersionBind)
def rebuild(src,out):
    env={**os.environ,"DOCNAME":"UD-36"}
    env.pop("PROOFSHEETS",None)
    r=subprocess.run([sys.executable,*src,str(out)],cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if r.returncode:
        print(r.stdout)
        r.check_returncode()
    if "utilities/typeset.py" in src:
        assert "158 display formulas 0 unparsed tags" in r.stdout,r.stdout
    else:
        assert "Matching inner text blocks (headers/footers removed): 20 / 20" in r.stdout,r.stdout
        assert "Typst warnings: 0" in r.stdout,r.stdout
def same_source(archived,copy):
    assert archived.read_bytes()==copy.read_bytes(),archived
    print("Identical source:",archived.relative_to(root),"SHA-256",sha256(archived.read_bytes()).hexdigest())
def same_pages(archived,copy,n):
    with fitz.open(archived) as initial, fitz.open(copy) as replay:
        assert len(initial)==len(replay)==n
        assert initial.get_toc()==replay.get_toc(),archived
        for i,(left,right) in enumerate(zip(initial,replay)):
            assert left.rect==right.rect,(archived,i+1,"page box")
            assert left.get_text()==right.get_text(),(archived,i+1,"text")
            pix1=left.get_pixmap(dpi=72,colorspace=fitz.csRGB,alpha=False)
            pix2=right.get_pixmap(dpi=72,colorspace=fitz.csRGB,alpha=False)
            assert pix1.samples==pix2.samples,(archived,i+1,"image")
        print(archived.relative_to(root),f"{n}/{n} page boxes, text and RGB rasterizations match at 72 dpi. Bookmarks match.")
with TemporaryDirectory(prefix="ud-typeset-") as tmp:
    base=Path(tmp)/"body"
    final=Path(tmp)/"final"
    rebuild(["utilities/typeset.py","baseNext"],base)
    for ext in ("md","typ"):
        name="UD-36."+ext
        same_source(root/"proof36"/name,base/name)
    same_pages(root/"proof36/UD-36.pdf",base/"UD-36.pdf",20)
    rebuild(["tools/make_manuscript.py"],final)
    same_source(root/"manuscript/UD-Final.typ",final/"UD-Final.typ")
    same_pages(root/"manuscript/UD-Final.pdf",final/"UD-Final.pdf",22)
print("Typesetting comparison passed. This checks reproduction, not mathematical correctness.")
