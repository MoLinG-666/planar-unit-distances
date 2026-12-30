import math
def estimates(tau=1e-5,R=10,s0=4000,t=1e21,l=1e13,c=2,C=.003,nmask=8,name=False,g=.33,g0=1.01,kappa=1,coef=6,weight=None,fudge=1,maj=16,scaled=0):
 s=s0
 # scaled=0: independent codebooks. Normalized r² E either 16 or 8 or 1/tau; bias tested against sqrt2, sqrt1/tau, sqrt(8+4*m)
 # estimate M_maj-W squared via Jensen ≤2 f +ι (4 in B). W_χ-M squared ≤8+4 (+ small)
 T=1/tau
 A=maj; B=nmask; U=T
 # representative
 arate=2+g0/t
 ix=1/t if False else 0
 if weight is None: weight=[1]*3
 sca=[A**.5/weight[0],B**.5/weight[1],U**.5/weight[2]]
 acorr=4
 # norm squared in marked actually ≤T + ∫||M||²
 test=[acorr,T+6,nmask+5]
 bs=(g0*sum(x*x for x in weight)*sum(a*a*b for a,b in zip(sca,test))/t)**.5
 var=(sum(x*x for x in weight)+.01)*(g0/t+1/l)*max(sca[0]**2,sca[1]**2+sca[2]**2) 
 if scaled:
  # separate components each with own t and l used for approximation; t and l refer to most expensive unmarked
  bs=sum((g0*a*b/(t*w))**.5 for a,b,w in zip((A,B,U),test,weight))
  var=sum((a+.01)*(g0/(t*w)+1/l) for a,w in zip((A,B,U),weight))
  L=4*t**2*l*sum(w*w for w in weight)
 else: L=4*t**2*l
 ir=5*tau
 cs=.75*tau**g + 404*ir/s
 # estimate signed score by exact bias against M with absorption into 2EB
 raw=50*tau
 # bounds v adjusted R=S+10
 e=((2*bs+5*var)*(s+R)+raw)/.8
 # if e>= C fail
 lbound=1.56+60*tau+1e-6*(s+R)
 d=0
 for i in range(100):
  W=lbound+3*((8*d*e)**.5+5.82)
  d=2*(e+11+W)
 SR=s-19*d-7*W-26*2.2
 Epr=d+4*cs*s+2*ir
 L_i=d/2+2.61
 Height=.5*(SR-ir-L_i)-2*cs*s-L_i-ir-.002*s
 profit=Height-c*Epr
 if name:
  print("tau",tau, "s0",s, "t l",t,l,"L",L)
  print("bs",bs,"var",var,"e",e,"l",lbound,"GAP",C-e)
  print("d/S",d/s,"W/S",W/s,"SR/S",SR/s,"Epr",Epr/s,"cR/S",cs,"h",Height/s,"profit",profit/s)
 return C-e,profit/s,L
if __name__=="__main__":
 for t,l in [(1e21,1e13),(2e21,1e13),(1e22,1e13),(3e21,4e13),(1e22,1e14)]:
  estimates(t=t,l=l,name=True)

