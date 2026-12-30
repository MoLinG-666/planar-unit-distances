from pathlib import Path
import os
src=Path(os.environ['RCD'])
work=Path(os.environ['WORK'])
def replace(s,*pairs):
 for a,b in pairs:
  assert a in s,a
  s=s.replace(a,b)
 return s
def adjust(f):
 s=f.read_text()
 n=f.stem
 if not n.startswith("Q"):return s
 for a,b in [('5*10^48','10^45'),('5 * 10^48','10^45'),('3.375*10^149','2.7*10^138'),('3375*10^146','27*10^137'),('tStar^200','tStar^300'),('^210','^310'),('3/10^10','7.5/10^10'),('3 / 10^10','7.5 / 10^10'),('4/10^10','7.6/10^10'),('0.0001','0.00001'),('0.0006','0.00078'),('3*tau*(S+1)','(1.03/10^14)*(S+1)')]:
  s=s.replace(a,b)
 if n=='QuantNumBase':
  s=replace(s,('1 / 10^15','3 / 10^13'),('1.13 / 10^5','7.4 / 10^5'),('1.13/10^5','7.4/10^5'),('9/10^14','2.41/10^11'),('0.74*(S/50000)','4.9*(S/50000)'))
 if n=='QuantNumBudget':
  s=replace(s,("  unfold tau\n  constructor <;> linarith only [h1,h2,hS]","  constructor <;> linarith only [h1,h2,hS]"))
  s=replace(s,('1.5/10^24','9.5/10^23'),('2.5*10^24','3.2*10^22'),('(1.6:ℝ)/10^24','(1:ℝ)/10^22'),('(2:ℝ)*10^24','(3:ℝ)*10^22'),('(7:ℝ)*10^16','(1.72:ℝ)*10^16'),('4*tau*(S+1)+1/10^11','(1.04/10^14)*(S+1)+2.12/10^10'),('  unfold tau at h\n  linarith','  linarith'),('  unfold tau at h1 h2\n',''))
 if n=='QuantNumConclusion':
  s=replace(s,('0.74*(S/50000)','4.9*(S/50000)'))
 if n=='QuantNumDisk':
  s=replace(s,('3/4 + 2*tau','7.5/7.6 + 2*tau'),('0.0023','0.00301'),('0.003 < d.close','0.00302 < d.close'))
 if n=='QuantDiscSelect':
  s=replace(s,('10^4*a i','10^5*a i'),('10^10/4','10^10/7.6'))
 if n=='QuantNumGraph':
  s=replace(s,('((200:ℕ):ℝ)*0.01 = 2 by norm_num,Real.rpow_two','((300:ℕ):ℝ)*0.01 = 3 by norm_num,Real.rpow_ofNat'),('tStar^2 / 2^11','tStar^3 / 2^11'))
 if n=='QuantGroups':
  s=replace(s,('2 ≤ (200:ℕ)','2 ≤ (300:ℕ)'))
 if n=='QuantVector':
  s=replace(s,('4 ≤ 200','4 ≤ 300'))
 if n=='QuantTable':
  s=replace(s,('200 ≠ (0:ℕ)','300 ≠ (0:ℕ)'))
 if n in ['QuantDet','QuantTable','QuantRotation']:s=replace(s,('0.002','0.0027'))
 if n=='QuantRotation':
  s=replace(s,('≤ 5*(S/50000)','≤ 21*(S/50000)'),('+ 5*(S/50000)','+ 21*(S/50000)'),('≤ 6*(S/50000)','≤ 14*(S/50000)'),('≤ 800*(S/50000)','≤ 1950*(S/50000)'),('5.5*(S/50000)','13.5*(S/50000)'),('≤ 33*(S/50000)','≤ 81*(S/50000)'),('≤ 68*(S/50000)','≤ 83*(S/50000)'),('≤ 80*(S/50000)','≤ 111*(S/50000)'),('≤ 885*(S/50000)','≤ 2082*(S/50000)'),('8000*(S/50000)','16000*(S/50000)'),('80*e i + |h i-SR/2|','120*e i + |h i-SR/2| + (SR/2-h i)'),('exact add_nonneg (mul_nonneg (by norm_num) (nn i)) (abs_nonneg _)','linarith only [nn i, le_abs_self (h i-SR/2)]'),('only [a,abs_nonneg (h i-SR/2)]','only [a,big,le_abs_self (h i-SR/2)]'),('rw [Law.scale,Law.sub,Law.const,Law.add,Law.scale] at mk','rw [Law.scale,Law.sub,Law.const,Law.add,Law.add,Law.scale,Law.sub,Law.const] at mk'),('linarith only [mk,he,mh\',big]',"linarith only [mk,he,mh',big,lower,c.overlap,hi,(abs_le.mp w).1,(abs_le.mp m).2]"))
 return s
if __name__ == '__main__':
 for f in src.glob("*.lean"):
  g=work/f.name
  s=adjust(f)
  if g.read_text()!=s:
   print(f.name)
   g.write_text(s)
