from math import sqrt,log
def best(A,D,U,eps,alpha=1/6,loss=1.02,factor=1):
 # L minimized with eps=2sqrt(loss A D/t)+U*A/l/alpha; fixed t*l etc.
 # optimal allocate z_i /(sum z) of eps.
 z=[(a**3*d**2*u)**(1/6) for a,d,u in zip(A,D,U)]
 L=0;pr=[]
 for a,d,u,v in zip(A,D,U,z):
  e=eps*v/sum(z)*(1-alpha)
  t=loss*a*d*(2.5/e)**2
  l=5*loss*a*u/(e*alpha)
  L+=t*t*l*factor
  pr.append((int(t)+1,int(l)+1,e))
 return L,pr
def cost(theta,e,S=1e4,Q=1,Pv=22,Av=6,tweak=1,extra=2,factor=4.1,norm=4.1,alpha=1/6):
 T=Q/theta+extra
 A=[Pv,Av*Q,T]; D=[4,T+norm*Q,(Av+norm)*Q]
 return best(A,D,[1,1,1],e,alpha=alpha,factor=factor)
def cal(d,e,v=.6,l=.006,g=3,w=2,eps=1):
 W=l+3*(sqrt(8*e*(d+v))+w)
 return W,2*(e+g+W)*eps
def dfirst(e,v=.6,l=.006,g=3,w=2,eps=1):
 a=3*sqrt(8*e)
 c=2*(e+g+l+3*w)+v
 y=a+sqrt(a*a+c)
 return y*y-v,l+3*w+a*y
def state(S=5000,theta=.02,W=1000,fr=1,pri=False):
 J=(.995-13.6*theta)**2/27.4
 e=(J-25*theta/W)/(S+10)
 L,s=cost(theta,e,extra=2*(100+W)/(S+10),Pv=32,Av=8,norm=5)
 if pri:print("arch",S,theta,W,J,e,L,s)
 return L
def dd(e,S=5000,th=.001,g=3.5,w=2.5):
 return dfirst(e*S,g=g,l=.01*th*1e3+.03*e*S,w=w)
def coarse(S=5000,th=.0003,g=3.5,w=2.5,H=0.22,Y=2):
 l,r=0,.01
 for _ in range(75):
  e=(l+r)*.5
  d,W=dd(e,S,th,g,w)
  c=19*d+7*W+26*2
  b0=(d/2+1.5)/S
  h=(1-c/S)/2-1.5*b0-Y*.75*th**.33
  if h>H:l=e
  else:r=e
 L,pr=cost(th,l,extra=.4) if l else (1e100,[])
 return L,h,l,d/S,c/S,pr
def fine(S=5000,th=.00001,g=3.5,w=2.5,H=.22,K=1.6,J=3):
 emax=(H-.01)/K-J*th**.33
 if emax<.001:return (1e100,)
 l,r=0,.05
 for _ in range(75):
  e=(l+r)*.5
  d,W=dd(e,S,th,g,w)
  if d/S<emax:l=e
  else:r=e
 L,pr=cost(th,l,extra=.4) if l else (1e100,[])
 return L,l,d/S,pr
def opt(S=5000,g=3.5,w=2.5,K=1.6,J=3,Y=2):
 def trial(x):
  th1=10**(x[0]);th2=10**x[1];H=x[2]
  C=coarse(S,th1,g,w,H,Y);F=fine(S,th2,g,w,H,K,J)
  return max(C[0],F[0]),[S,H,th1,C,th2,F]
 b=1e200
 for i in range(-18,-8):
  for j in range(-27,-17):
   for h in (.2,.22,.24,.26,.28,.3,.32,.34,.36,.38):
    x=[i/4,j/4,h]
    L,R=trial(x)
    if L<b:b=L;R0=R;x0=x
 for h in [.1,.03,.01,.003]:
  a,u,v=x0
  for i in range(-4,5):
   for j in range(-4,5):
    for k in range(-2,3):
     x=[a+h*i,u+h*j,v+h*k*.1]
     L,R=trial(x)
     if L<b:b=L;R0=R;x0=x
 return b,R0
if __name__=='__main__':
 import sys
 for s in map(int,sys.argv[1:]):
  state(s,pri=True,theta=.016,W=s/2)
  b,r=opt(s)
  print('alt',b,r,flush=True)
