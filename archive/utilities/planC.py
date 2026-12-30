import math
def cost(A,B,U,W,F,V,eps,Ca=1.02,Cu=1.02):
 # A,B,U squared point norms, W,F,V test norms, eps total error including 6/5
 c=[(a*Cu)**.5*(d*Ca/Cu)**(1/3) for a,d in zip((A,B,U),(W,F,V))]
 epsilons=[x*eps/sum(c) for x in c]
 t=[(3*math.sqrt(Ca*a*d)/e)**2 for a,d,e in zip((A,B,U),(W,F,V),epsilons)]
 l=[36*n*Cu/e for n,e in zip((A,B,U),epsilons)]
 return sum(5*n**2*m for n,m in zip(t,l)),[float('%.2g'%x) for x in t],[float('%.2g'%x) for x in l], [round(x/eps,3) for x in epsilons]
def cst(tau,ep,ss=5000,C=1,Tp=200,pv=32,Bv=8,Dv=13):
 T=C/tau+Tp/ss
 return cost(pv,Bv*C,T,4,T+5*C,Dv*C,ep/ss)
def energy(ta=.025,W=5000,s0=5000,badprice=.74,norm=3.77):
 good=1-2*ta
 arch=(.1875*good*good-2*ta*badprice-.000021)**2/norm
 shifts=1.2*80*ta/W
 d=arch-shifts
 return arch,shifts,cst(ta,d,s0,1,200+2*W)
def dense(s0=5000,theta=.002,C=1,tweak=0.0): # vary δ
 for e in [.02,.04,.08,.12,.16,.20,.25,.3,.4]:
  if e<=60*theta:continue
  d=0
  for _ in range(80):
   w=1.56+.02+60*theta+3*((8*(d+.62)*e)**.5+2.48)
   d=2*(4.54+e+w)
  sc=19*d+7*w+26*2.2
  L,t,l,fr=cst(theta,e-60*theta,s0,C)
  mx=.5*(1-sc/s0)-2.75*d/s0-1.7/s0-.02
  print('e=%s d=%.3g sc=%.4g maxj=%.4g L=%.2g'%(e,d,sc,mx/11,L),t,l)
if __name__=='__main__':
 for a in [.01,.02,.03,.04]:
  print(a,energy(a))
 print('s1')
 dense(theta=.001)
 dense(theta=.002)
 print('s2')
 for e in [1,3,5,10,25,50]:
  print(e,cst(.00001,e))

