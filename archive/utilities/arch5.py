import numpy as np
from scipy.optimize import differential_evolution
def ratio(z,b,m):
 x,u=z; h=(1-x*x)**.5
 c=4*u**3-3*u
 return (max(x,abs(1-2*h*u))+b*x)/(2*(2-h*u)*max(1e-25,1+c*h**m))
if __name__=="__main__":
 for m in [2,3,4,5,6,8]:
  for b in [-.28,-.24,-.2,-.16,-.12,-.08,-.04,0,.04,.08,.12,.16,.2]:
   res=differential_evolution(ratio,[(0,1),(-1,1)],args=(b,m),tol=.000001,seed=0)
   x,u=res.x; c=min(res.fun,ratio((0,(1-3**.5)/2),b,m),ratio((.6,1),b,m),ratio((1,0),b,m))
   k=(b+2)/.464
   print(m,b,round(c,5),'k',round(k,3),'res',tuple(np.round([x,u],4)),round(c*c/(k*k*8/81+8/9),5))
