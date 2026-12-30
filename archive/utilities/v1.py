from pathlib import Path
import os
src = Path(os.environ['RCD'])
work = Path(os.environ['WORK'])
for name in 'QuantNumBase QuantVector QuantCheck QuantExplicit QuantBridge QuantComplete QuantNumBudget'.split():
 f=name+'.lean'
 s=(src/f).read_text().replace('5*10^48','4*10^48').replace('5 * 10^48','4 * 10^48').replace('3.375*10^149','1.728*10^149').replace('3375*10^146','1728*10^146').replace('1.5/10^24','1.55/10^24').replace('(7:ℝ)*10^16','(6.3:ℝ)*10^16')
 if (work/f).read_text()!=s:(work/f).write_text(s)
