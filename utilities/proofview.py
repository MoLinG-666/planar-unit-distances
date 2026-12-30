import fitz, sys
from pathlib import Path
from PIL import Image, ImageDraw
of=Path(sys.argv[1])
doc=fitz.open(of)
canvas=Image.new('RGB',(4*280,400*((len(doc)+3)//4)),'#d7d7d7')
o=Path(of).parent
for i,page in enumerate(doc):
  image=page.get_pixmap(matrix=fitz.Matrix(1.5,1.5))
  image.save(o/f'p{i+1}.png')
  tmp=Image.frombytes('RGB',(image.width,image.height),image.samples)
  tmp.thumbnail((276,396))
  canvas.paste(tmp,(280*(i%4),400*(i//4)))
  text=page.get_text()
  if '\ufffd' in text or 'TAG' in text: print("check",i+1)
  formulas=[t[4] for t in page.get_text('words') if t[0]>510 and t[4].startswith('(')]
  print(i+1,len(text),' '.join(formulas))
canvas.save(o/'all.png')
