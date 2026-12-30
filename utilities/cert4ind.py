#!/usr/bin/env python3
"""Second check of the sphere test, via evaluation and interpolation.
Independent from cert4.py. Uses only exact integer operations and fractions.
Run in ordinary Python 3 (without -O).
"""
from math import comb, factorial
from fractions import Fraction as Fr

def coeffs(d):
    # d! times the inverse evaluation matrix at 0,...,d.
    out = [[0]*(d+1) for _ in range(d+1)]
    for i in range(d+1):
        L = [(-1)**(d-i)*comb(d,i)]
        for j in range(d+1):
            if i != j:
                L = [a-j*b for a,b in zip([0]+L,L+[0])]
        for t,k in enumerate(L):
            out[t][i] = k
    assert all(sum(out[i][j]*j**p for j in range(d+1)) == int(p==i)*factorial(d)
               for p in range(d+1) for i in range(d+1))
    return out

def test_odd(X,Z,S):
    return Z*(-6136*S**3+56533*X*S*S+13558*X*X*S-41527*X**3
              +40675*Z*Z*S-33149*X*Z*Z)
def test_even(X,Z,S):
    return (47640*X*S**3-4970*X**2*S**2-2018*X**3*S+1719*X**4
           +14908*Z**2*S**2-6055*X*Z**2*S-25210*X**2*Z**2+9741*Z**4)

def inequalities(P,Q,Y,T):
    # p=P/Q, y=Y/T, u=U/T.
    U = 2*Y-T
    den = Q**2+P**2
    xn = 2*P*Q
    hn = Q**2-P**2
    a = (den+xn)*T
    b = (den-xn)*T
    c = 2*(den*T-hn*U)
    S = a+b+c
    # The second comparison point is the reciprocal, interchanging a,b.
    F = test_odd(3*a-S,b-c,S)+test_odd(3*b-S,a-c,S)
    R = test_even(3*a-S,b-c,S)-test_even(3*b-S,a-c,S)
    # Explicit multiple-angle polynomials. Clear T^6.
    c2,c3 = 2*U*U-T*T,4*U**3-3*U*T*T
    c4 = 2*c2**2-T**4
    c5 = 16*U**5-20*T**2*U**3+5*T**4*U
    c6 = 2*c3**2-T**6
    ang = ((1791*hn**2*den**10+4928*hn**12)*c3*T**3+
           hn**8*den**4*(5113*c2*T**4+3172*c4*T**2+1135*c5*T+215*c6))
    def compute(k):
        g = sum(w*(1200*min(k,t)+(20-t)**3-8000)
                for t,w in ((5,5350),(11,22739),(20,34752)))
        comp = g*xn*(2*den-xn)*den**10+12677*(1200*k-8000)*xn*den**11
        return ((24000*(F-9950*S**4)+1200*k*R)*den**12*T**6
                -(24000*ang+comp*T**6)*S**4)
    return [compute(k) for k in (0,5,11,20)]+[
            ((68000*S**4-F)+sign*R)*den**12*T**6 for sign in (-1,1)]

def energy_from_laplacian():
    # For spherical linear coordinates X and Z, use
    # Lap(X^a Z^b) = a(a-1)X^(a-2)Z^b + b(b-1)/3 X^a Z^(b-2)
    #                - (a+b)(a+b+1)X^a Z^b.
    def integral(a,b):
        if a%2 or b%2:return 0
        m,n = a//2,b//2
        # uniform surface average times 4 
        return Fr(4*factorial(2*m)*factorial(2*n)*factorial(m+n),
                  3**n*factorial(m)*factorial(n)*factorial(2*m+2*n+1))
    # Obtain polynomial coefficients by univariate interpolation twice.
    Z = coeffs(4)
    total = 0
    for t,w in ((test_odd,1),(test_even,3)):
        mono=[]
        for a,A in enumerate(Z):
            for b,B in enumerate(Z):
                c=Fr(sum(x*y*t(i,j,1) for i,x in enumerate(A) for j,y in enumerate(B)),24**2*10000)
                if c:
                    assert a+b<=4
                    mono.append((a,b,c))
        for a,b,c in mono:
            lap=[(a,b,(a+b)*(a+b+1))]
            if a>1: lap.append((a-2,b,-a*(a-1)))
            if b>1: lap.append((a,b-2,Fr(-b*(b-1),3)))
            total+=sum(c*q*k*integral(i+r,j+s)/w for i,j,k in lap for r,s,q in mono)
    return total

if __name__=='__main__':
    assert __debug__, 'run without -O'
    eq=energy_from_laplacian()
    print('Integral via -phi Lap(phi)',eq,flush=True)
    assert eq==Fr(323051315641,11812500000)
    # On each small square, substitute p=(a+(a+1)t)/(8(1+t))
    # and y=(b+(b+1)s)/(8(1+s)), then interpolate the homogenization.
    # Positive coefficients in t,s certify the entire small square.
    V=coeffs(32)
    W=coeffs(10)
    counts=[0]*6
    for a in range(8):
        for b in range(8):
            table=[[inequalities(a*(1+i)+i,8*(1+i),b*(1+j)+j,8*(1+j))
                     for j in range(11)] for i in range(33)]
            for f in range(6):
                first=[[sum(z*w[f] for z,w in zip(row,R)) for row in W] for R in table]
                for column in zip(*first):
                    for row in V:
                        c=sum(z*w for z,w in zip(row,column))
                        if c<=0: raise ValueError((a,b,f,c))
                        counts[f]+=1
    print('All transformed coefficients strictly positive',counts)
    assert (Fr(995,1000)-Fr(136,10*40000)-Fr(2,10**30))**2>Fr(274,10)*Fr(36,1000)
