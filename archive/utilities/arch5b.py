import numpy as np
u=np.linspace(-1,1,1001)
x=np.linspace(0,1,501)[:,None]
h=np.sqrt(1-x*x)
c=4*u**3-3*u
c1=h*u
F=np.maximum(x,abs(1-2*c1))
G=2*(2-c1)
for m in [2,3,4,5,6,8,10,12,16]:
 best=(0.,0,0,0)
 H=G*np.maximum(1e-25,1+c*h**m)
 for i in range(-32,33,2):
  b=i/100
  Y=(F+b*x)/H;Y[0,750]=100
  a,d=np.unravel_index(Y.argmin(),Y.shape)
  k=(b+2)/.464;z=Y[a,d]
  best=max(best,(round(z*z/(k*k*8/81+8/9),6),b,round(z,5),x[a,0],u[d]))
 print(m,best,flush=True)

