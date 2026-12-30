import numpy as np, clarabel, scipy.sparse as sp, itertools, os, sys
from math import sqrt
def df(i):
 return 1 if i<=0 else i*df(i-2)
def m(i,j):
 if i<0 or j<0 or i%2 or j%2:return 0
 return df(i-1)*df(j-1)/df(i+j+1)
def energy(a,b):
 i,j=a;r,s=b
 if (j+s)%2: return 0
 return 4*(i*r*m(i+r-2,j+s)+j*s*m(i+r,j+s-2)-(i+j)*(r+s)*m(i+r,j+s))/(1 if j%2 else 3)
def features(d,fancy=0):
 fs=[(i,j) for j in range(d+1) for i in range(d+1-j) if i+j>0]
 cs=[(3,v) for v in ([0,2,4,6,10,16] if fancy else [2,6,10])]
 if fancy==1:cs.extend((j,v) for j in [1,2,4,5,6,7,8,9,10] for v in [0,2,4,8])
 if fancy==2:cs.extend((j,v) for j in [1,2,4,5,6,7,8,9,10,11,12] for v in [0,1,2,3,4,6,8,12])
 if fancy==3:cs.extend((j,v) for j in [1,2,4,5,6,7] for v in [0,2,6])
 if fancy==4: return fs,[(3,2),(3,12),(2,8),(4,8),(5,8),(6,8)], [(-2,.25),(-2,.55),(1,1.),(-2,1.)],[0,.25,.55,1.]
 if fancy==5: return fs,[(3,2),(3,10),(2,6),(4,6),(5,6),(6,6)], [(-2,.3),(-2,.6),(1,1.),(-2,1.)],[0,.3,.6,1.]
 ts=[.1,.2,.35,.6,1.] if fancy else [.2,.4,1.]
 ls=[(e,t) for t in ts for e in ([1,2,3,5,8,10,-1,-2,-4,-10] if fancy else [1,2,4])]
 return fs,cs,ls,[0]+ts
def build(d,fancy,mp=80,mu=160):
 fs,cs,ls,ts=features(d,fancy)
 y=np.linspace(-1,1,mu+1); z=np.linspace(0,1,mp+1)
 p,u=np.meshgrid(z,y)
 p=p.reshape(-1);u=u.reshape(-1)
 h=(1-p*p)/(1+p*p);x=2*p/(1+p*p)
 A=(1+x)/(2*(2-h*u));B=(1-x)/(2*(2-h*u));C=1-A-B
 def col(a,b,c,i,j):return (3*a-1)**i * (sqrt(3)*(b-c))**j
 M=np.stack([col(A,B,C,i,j)-col(B,C,A,i,j) for i,j in fs],axis=-1)
 W=np.array([int(not(j%2)) for i,j in fs])
 H=np.stack([-h**k*np.cos(j*np.arccos(u)) for j,k in cs],axis=-1)
 L=np.stack([x**e if e>0 else 1-(1-x)**(-e) for e,t in ls],axis=-1)
 U=np.stack([[-min(t,t0)+(1-(1-t)**3)/3 for i,t in ls] for t0 in ts])
 def vadd(x0):
  vM=M[:,W==0]@x0[:len(fs)][W==0] + H@x0[len(fs):len(fs)+len(cs)]
  vQ=M[:,W==1]@x0[:len(fs)][W==1]
  vLg=L@(U*x0[len(fs)+len(cs):]).T
  return vM[:,None]+vQ[:,None]*np.array(ts)+vLg
 def get(r):
  idx,j=np.divmod(r,len(ts))
  return np.hstack([M[idx]*(1+(np.array(ts)[j,None]-1)*W),H[idx],L[idx]*U[j]])
 def query(r):
  idx,j=np.divmod(r,len(ts))
  return [p[idx],u[idx],np.array(ts)[j]]
 return vadd,get,query
def solve(d=3,fancy=0,mp=80,mu=160,reg=1e-6):
 fs,cs,ls,ts=features(d,fancy)
 n=len(fs);m=n+len(cs)+len(ls)
 D=np.zeros((m,m));D[:n,:n]=np.array([[energy(a,b) for a in fs] for b in fs])
 vadd,get,query=build(d,fancy,mp,mu)
 cons=set()
 for i in range(0,mp+1,max(1,mp//6)):
  for j in range(0,mu+1,max(1,mu//12)):
   for z in range(len(ts)):
    cons.add(((mp+1)*j+i)*len(ts)+z)
 settings=clarabel.DefaultSettings()
 settings.verbose=False
 settings.max_threads=1
 settings.tol_gap_rel=1e-9;settings.tol_gap_abs=1e-9
 for it in range(30):
  C=get(np.array(sorted(cons)))
  A=np.vstack([np.eye(m)[n:],C]); b=np.r_[np.zeros(m-n),np.ones(len(C))]
  model=clarabel.DefaultSolver(sp.csc_matrix(D+reg*np.eye(m)),np.zeros(m),sp.csc_matrix(-A),-b,[clarabel.NonnegativeConeT(len(b))],settings)
  sol=model.solve()
  if str(sol.status) not in ('Solved','AlmostSolved'):print(sol.status,flush=True)
  X=np.array(sol.x)
  V=vadd(X).reshape(-1); idx=V.argmin()
  val=X@D@X;res=V.min()*abs(V.min())/val
  print('d',d,'m',m,'it',it,'constraints',len(C),'min',round(V[idx],6),'pos',list(np.round(query(idx),4)),'poss',round(1/val,6),'got',round(res,6),flush=True)
  if V[idx]>.9999999:break
  add=np.argpartition(V,min(150,len(V)-1))[:150]
  cons.update(int(k) for k in add if V[k]<.99999998)
 terms=[(i,j) for i,j in fs]+[('c',j,k) for j,k in cs]+[('f',e,t) for e,t in ls]
 for i,((s,*r),val1) in enumerate(zip(terms,X)):
  if i<n:val1*=sqrt(3)**r[0]
  if abs(val1)>.0001:print(s,*r,'%.7g'%val1)
 np.savez('/run/udlean/opts%d%s.npz'%(d,fancy),d=d,fancy=fancy,X=X,D=D)
if __name__=='__main__':solve(*map(int,sys.argv[1:]))

