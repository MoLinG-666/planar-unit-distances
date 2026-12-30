import numpy as np
from scipy.optimize import linprog
theta=np.linspace(0,np.pi,1001)
u=np.cos(theta)
x=np.linspace(0,1,1501)[:,None]
h=(1-x*x)**.5
B=np.maximum(x,np.abs(1-2*h*u))/(4-2*h*u)
G=x/(2-h*u)
co=np.cos(theta[None,:]*np.arange(12)[:,None])
for k in [2,2.5,3,3.5,4,4.5,5,5.5,6]:
 for m in [0,1]:
  F=(B + (k-4)*(G/4 if m==0 else x/6)).min(axis=0)
  c=linprog([-1]+[0]*11,A_ub=co.T,b_ub=F)
  if c.success: print(k,m,np.round(c.x,5),c.fun**2/(k**2*8/27+8/9))

