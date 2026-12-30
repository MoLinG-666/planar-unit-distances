import numpy as np
from scipy.optimize import linprog
theta=np.linspace(0,np.pi,6001)
u=np.cos(theta)
co=np.cos(theta[None,:]*np.arange(30)[:,None])
z=np.maximum(2*u-1,0.)
f=abs(1-2*u)/(2*(2-u))
m=1/3-.232-2*.232**2+2/3*.232**3
for b in [0,.125,.25,.375,.5,.625,.75,.875,1,1.25,1.5]:
 k=(b+2)/(.232*2)
 F=np.minimum(f,(1+b)/4)
 F=np.minimum(F,np.where(u<.5,1,(1+b)*z*(z+2)/(2*(z*z+2*z+3))))
 for deg in [4,7,16,29]:
  c=linprog([-1]+[0]*deg,A_ub=co[:deg+1].T,b_ub=F)
  if c.success: print('b,k,deg,E',b,round(k,3),deg,round(c.fun**2/(k**2*8/81+8/9),5),np.round(c.x,6))

