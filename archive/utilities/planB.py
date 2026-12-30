import math
def estimate(tau=1/40000,R=10,s0=2000,t=2e18,l=1e12,c=2,C=.009,nmask=8,name=False,g=.33,alpha=0.2,maj=32,A0=8,W0=4,M0=6,delta=1.01,angs=4.54,ps=.62,ks=2.48,sd=0,sl=0,sa=0):
 s=s0; T=1/tau
 if not sd:sd=T
 if not sl:sl=1
 if not sa:sa=1
 a=maj/sa;b=nmask/sl;u=sd
 A=(maj/a+nmask/b+T/u)
 bs=(delta*A*(a*W0+b*(T+M0)+u*(A0+M0))/t)**.5
 var=(delta*A/t+(A+.01)/l)*max(a,b+u)
 ir=5*tau
 cs=.75*tau**g + 404*ir/s
 raw=50*tau
 fac=(2*bs+var/alpha)/(1-alpha)
 e=fac*(s+R)+raw/(1-alpha)
 # B only bias via 2√[4 A approximation residual² /t], variance A
 lbound=1.56+60*tau+(2*(a*delta*A*W0/t)**.5+(delta*A/t+(A+.01)/l)*a)*(s+R)
 d=0
 for i in range(100):
  W=lbound+3*((8*(d+ps)*e)**.5+ks)
  d=2*(e+angs+W)
 SR=s-19*d-7*W-26*2.2
 Epr=d+4*cs*s+2*ir
 L_i=d/2+.39+ps+15*tau
 Height=.5*(SR-ir-L_i)-3*cs*s-L_i-ir-.0001*s
 profit=Height-c*Epr
 LL=4.01*t*t*l
 if name:
  print("tau",round(tau,8), "s0",s, "t l",t,l,"L",LL, "gain",.02/(9*LL))
  print("bs",bs,"var",var,"e",e,"l",lbound,"GAP",C-e, "fac",fac)
  print("d/S",d/s,"W/S",W/s, "SR/S",SR/s,"Epr",Epr/s,"cR/S",cs,"h",Height/s,"profit",profit/s)
 return C-e,profit/s,LL
if __name__=="__main__":
 for tau, s,t,l in [(1.6e-5,3800,1e19,3e12),(2.5e-5,2000,2e18,1e12),(2.5e-5,2200,2e18,6e11),(3.33e-5,2300,1e18,5e11),(5e-5,2500,2e18,5e11)]:
  estimate(tau=tau,s0=s,t=t,l=l,name=True)

