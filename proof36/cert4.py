#!/usr/bin/env python3
"""Exact integer Bernstein certificate for the degree-four infinite-place test.
Python 3.10+, standard library only. All comparisons are exact.
"""
from fractions import Fraction as Q
from math import comb,lcm
from collections import Counter

# Function coefficients are scaled by 10^4.
coef = [[0,47640,-4970,-2018,1719],
        [-6136,56533,13558,-41527],
        [14908,-6055,-25210], [40675,-33149], [9741]]
fourier = [(3,2,1791),(3,12,4928),(2,8,5113),(4,8,3172),(5,8,1135),(6,8,215)]
rankdata = [(5,5350),(11,22739),(20,34752)]
def oddfact(n):
    return 1 if n <= 0 else n*oddfact(n-2)
def moment(i,j):
    if min(i,j)<0 or i%2 or j%2: return Q(0)
    return Q(oddfact(i-1)*oddfact(j-1),3**(j//2)*oddfact(i+j+1))
def energy():
    total=Q(0)
    for j,row in enumerate(coef):
        for i,a in enumerate(row):
            for s,col in enumerate(coef):
                if (j+s)%2: continue
                for r,b in enumerate(col):
                    total += Q(4*a*b,10**8*(3 if j%2==0 else 1))*(
                       i*r*moment(i+r-2,j+s)+Q(j*s,3)*moment(i+r,j+s-2)
                       -(i+j)*(r+s)*moment(i+r,j+s))
    return total
class Poly(dict):
    """Bivariate integer polynomials in p and y."""
    def __add__(a,b):
        if type(b) is int: b = Poly({(0,0):b})
        c=Poly(a)
        for k,v in b.items():
            c[k]=c.get(k,0)+v
            if not c[k]: del c[k]
        return c
    __radd__=__add__
    def __neg__(a): return -1*a
    def __sub__(a,b): return a+(-b)
    def __rsub__(a,b): return -a+b
    def __mul__(a,b):
        if type(b) is int: return Poly({k:b*v for k,v in a.items() if b*v})
        c=Poly()
        for (i,j),v in a.items():
            for (r,s),w in b.items():
                k=(i+r,j+s)
                c[k]=c.get(k,0)+v*w
                if not c[k]: del c[k]
        return c
    __rmul__=__mul__
    def __pow__(a,n):
        assert type(n) is int and n>=0
        b=Poly({(0,0):1})
        for k in range(n): b=b*a
        return b
p=Poly({(1,0):1})
y=Poly({(0,1):1})
u=2*y-1
H=1+p*p
K=1-p*p
L=2*(2*H-K*u)
A=(1+p)**2
B=(1-p)**2
C=L-A-B
# A/L, B/L, C/L are the normalized squared side lengths.
def test(a,b,c,parity):
    V=3*a-L; W=b-c
    return sum(k*(V**i)*(W**j)*(L**(4-i-j)) for j,row in enumerate(coef)
               if (j%2)==parity for i,k in enumerate(row))
angle=test(A,B,C,1)-test(B,C,A,1)
radial=test(A,B,C,0)-test(B,C,A,0)
cosine=[1,u]
for j in range(2,7): cosine.append(2*u*cosine[-1]-cosine[-2])
trig=sum(k*cosine[j]*(K**r)*(H**(12-r)) for j,r,k in fourier)
def diff(d,lower=9950):
    # d=20*delta. 24000=3*20^3 clears all rank denominators.
    aa=sum(k*(1200*min(d,t)-1200*t+60*t*t-t**3) for t,k in rankdata)
    bb=12677*(1200*d-8000)
    # x=2p/H, 2x-x^2=4p(H-p)/H^2.
    prof=aa*4*p*(H-p)*H**10 + bb*2*p*H**11
    return (24000*angle+1200*d*radial)*H**12 - (
              24000*(lower*H**12+trig)+prof)*L**4
def matrix(poly):
    m=max(i for i,j in poly)
    n=max(j for i,j in poly)
    # Common positive denominator for all Bernstein coefficients.
    def T(m):
        r=lcm(*(comb(m,i) for i in range(m+1)))
        return [[comb(k,i)*(r//comb(m,i)) for i in range(k+1)] for k in range(m+1)]
    U=T(m);V=T(n)
    M=[[sum(f*poly.get((i,j),0) for i,f in enumerate(t)) for j in range(n+1)] for t in U]
    return [[sum(f*rr[j] for j,f in enumerate(t)) for t in V] for rr in M]
def halves(row):
    a=[];b=[];v=row
    while v:
        a.append(v[0]<<(len(v)-1))
        b.append(v[-1]<<(len(v)-1))
        v=[i+j for i,j in zip(v,v[1:])]
    return a,b[::-1]
def certify(poly,cap=30):
    start=matrix(poly);levels=Counter()
    def rec(M,h):
        if all(min(r)>=0 for r in M):
            levels[h]+=1
            return
        if h>=cap or min(M[i][j] for i in (0,-1) for j in (0,-1))<0:
            raise ValueError('no certificate at depth '+str(h))
        # Bisect the second coordinate and transpose. At the next
        # recursion the other variable will be bisected.
        R,S=zip(*(halves(row) for row in M))
        rec(list(zip(*R)),h+1)
        rec(list(zip(*S)),h+1)
    rec(start,0)
    assert sum(Q(a,2**h) for h,a in levels.items())==1
    return len(start)-1,len(start[0])-1,sum(levels.values()),max(levels)
if __name__=='__main__':
    en=energy()
    print('Exact Dirichlet sum',en,'<= 27.4')
    assert 0<en<Q('27.4')
    for d in (0,5,11,20):
        print('20 delta =',d,'  degrees, leaves, depth',certify(diff(d)),flush=True)
    for s in (-1,1):
        print('Upper bound, sign',s,' degrees, leaves, depth',certify(68000*L**4-angle-s*radial))
    print('All certificates passed.')

