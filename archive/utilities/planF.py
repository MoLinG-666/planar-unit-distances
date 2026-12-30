from math import sqrt, log,ceil
from planD import best
def calc(S=400,th=.0001,E=1,SC=None,W=500,mask=8,maj=32,factor=4.1,mu=1.005,alpha=1/6):
 if SC is None:SC=S
 Q=SC+4.5
 T=SC/th+2*(125+W)
 A=[maj*(S+2),mask*Q,T]; D=[4*(S+2),T+4*Q,(mask+4)*Q]
 return best(A,D,[1,1,1],E-(33*th/W)/(1-alpha),alpha=alpha,loss=mu,factor=factor)
def arch(S=400,th=.015,W=500,**kw):
 E=(.995-13.6*th)**2/27.4
 return calc(S,th,E,W=W,**kw)
def dmax(E,th,v=.7,c=.35,W=500,inner=1.25,end=160):
 # E=E_C+1.2 Delta_total
 # max r= (sqrt(E*inner+end*th)+sqrt(E*inner+end*th+2*(Delta+.7)))²/2
 q=inner*E+end*th+1e-6
 return (sqrt(q)+sqrt(q+2*v))**2/(2*c)
def G(E,th,mask=8,loss=.92,W=500,ls=.005,cf=26,**kw):
 d=dmax(E,th,W=W,**kw)
 return cf*d+7*ls+40*loss
def Sreq(E,th,W=500,ls=.005,loss=.92,cf=26,Y=1.04,X=4,j0=.75,ga=.33,jerr=80,**kw):
 d=dmax(E,th,W=W,**kw)
 sc=G(E,th,loss=loss,W=W,ls=ls,cf=cf,**kw)
 b=d/2+loss+2.1*th
 z=.5-(4*Y+X)*j0*th**ga-.004
 if z<=0:return 1e300
 return (sc*(z+.004)+1.5*b+(4*Y+X)*jerr*th+Y*(d+8*th)+6*th)/z
def opts(S,th,W=500,ls=.005,loss=.92,cf=26,Y=1.04,X=4,j0=.75,ga=.33,jerr=80,v=.7,c=.35,inner=1.25,end=160,**kw):
 l,r=0,S*.5
 for i in range(50):
  m=(l+r)*.5
  if Sreq(m,th,W=W,ls=ls,loss=loss,cf=cf,X=X,Y=Y,j0=j0,ga=ga,jerr=jerr,v=v,c=c,inner=inner,end=end)<S:l=m
  else:r=m
 if l<=40*th/W:return (1e300,None)
 return (*calc(S,th,l,W=W,**kw),th,l,S,dmax(l,th,v,c,W,inner,end))
def opt(S,W=500,**kw):
 return min(opts(S,10**(-5+i*.025),W=W,**kw) for i in range(70))
if __name__=='__main__':
 for s in [180,220,260,300,350,400,450,500,600,700]:
  a=arch(s,th=.0125,W=500)
  print('arch',s,a)
  print('opt',opt(s,W=20))

