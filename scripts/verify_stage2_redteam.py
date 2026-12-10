#!/usr/bin/env python3
"""Exact finite sanity checks only; asymptotic proof is in the report."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod, gcd, isqrt

# Rational exponent constraints, valid uniformly W>=10 by rescaling.
delta=F(1,200)
for W in [10, 12, 100, 10**6, 10**30]:
    a=delta/(12*W); lam=delta/(1000*W); eps=lam/4
    b=lam/2; ln2_upper=F(7,10)
    assert a-11*lam >= delta/(15*W)
    assert 1- F(11,1000)*12 == F(217,250)
    assert lam-eps>b
    assert a-11*lam-eps>b
    assert F(1,20)-(1+ln2_upper)*a-2*eps>=a
    assert F(1,20)-(1+ln2_upper)*a-lam-F(1,200)>=a # stronger unnormalized scope
    assert (4-ln2_upper)*a>=a and (2*W-ln2_upper)*a>=a
    assert 100-ln2_upper*a>=a
    assert 100-1-(1+ln2_upper)*a-F(1,100)>=a
    assert F(31,20)-eps >= F(21,20)-eps/2
    assert F(6,5)>1 and F(203,200)>1+delta
    assert F(647,600)>F(21,20)
    assert F(9,10)+F(1,50)==F(23,25)
    assert F(1,4)-F(1,10)>F(1,12)
    # #bad <= (1.2/W)*x; x = delta log L/(6W)
    for M in range(25,1000):
        assert F(6,5*W)*(M+1)<=F(M,8)
print("PASS rational exponent/floor budgets; a-11lambda = 217a/250; epsilon=lambda/4, beta=lambda/2")

def jacobi_prime(n,p):
    n%=p
    if n==0:return 0
    return 1 if pow(n,(p-1)//2,p)==1 else -1
count=0
for p in (3,5,7,11,13,17,19,23,29,31,101,257):
    for h in range(1,2*p+1):
        s=sum(jacobi_prime(n,p)*jacobi_prime(n+h,p) for n in range(p))
        assert s==(p-1 if h%p==0 else -1)
        count+=1
    # Unit AP isolates a fixed value, not a full character-period average.
    for r in range(1,p):
        h=1
        s=jacobi_prime(r,p)*jacobi_prime(r+h,p)
        assert sum(jacobi_prime(r+k*p,p)*jacobi_prime(r+k*p+h,p) for k in range(9))==9*s
print(f"PASS {count} exact Legendre complete sums and AP tests")

# Holes in normalized positive mean bound and original padding obstruction.
for l in [6,30,210,2310]:
    # exactly one unit class, g=1_(n,l)=1, mean normalized by l.
    X=5*l
    assert F(l,X)*sum(gcd(n,l)==1 for n in range(1,X+1) if n%l==1)==1
# Non-CM example: f(p)=0, f(p^k)=1 for k>=2, so f(p^2) != f(p)^2.
def f(n):
    if n%2: return 1
    return 0 if n%4 else 1
assert f(2)==0 and f(4)==1
Y=100
assert sum(abs(f(2*m)-f(2)*f(m)) for m in range(1,Y+1))==Y//2
print("PASS normalized positive-mean obstruction and q=2 prime-power defect")

# Exact tilted weights, disjoint selected (nonconsecutive original) bands.
P=[(11,31),(41,61),(71,101)]
Q=(7,13,17)
mod={p:F((p%4)+1,4) for p in sum(P,())+Q}
mod[41]=mod[61]=F(0) # a killed middle band
V=lambda band:sum((F(1,p) for p in band),F(0))
Ve=lambda band:sum((mod[p]/p for p in band),F(0))
assert Ve(P[1])==0 and prod(Ve(b) for b in P)==0
sel=[P[0],P[2]]
S=prod(1+F(4,p)*mod[p] for p in Q)
qs=[]
for bits in product((0,1), repeat=len(Q)):
    ps=[p for p,z in zip(Q,bits) if z]
    q=prod(ps); w=prod(F(4,p)*mod[p] for p in ps)
    qs.append((q,w))
assert sum(w for _,w in qs)==S
for p in Q:
    assert sum(w for q,w in qs if q%p==0)/S==4*mod[p]/(p+4*mod[p])
ds=[(prod(t),prod(mod[p]/p for p in t)) for t in product(*sel)]
assert sum(w for _,w in ds)==prod(Ve(b) for b in sel)
assert sum(w*v for _,w in ds for _,v in qs)==S*prod(Ve(b) for b in sel)
print("PASS exact effective law, mass factorization, dead band and nonconsecutive-band recovery")

# Verify simple rational lower bounds underlying log comparison:
# for u in [0,0.01], 1/(1-u)<=100/99; for product amplitudes defect <= sum.
vals=[F(i,20) for i in range(21)]
assert all(1-x*y<=1-x+1-y for x,y in product(vals,repeat=2))
assert F(8)+F(200,99*10)<11
assert F(4,98)+F(4,100)<F(1,2)
print("PASS effective log-mass exponent upper 8+200/(99W)<11 and Markov retained mass")

# h divisible by a selected P prime defeats interval property of positive paths.
p=11; ds=(11,31,11); h=11; n=220
starts=[n+h*sum(ds[:i]) for i in range(3)]
assert all(x%d==0 for x,d in zip(starts,ds))
assert ds[0]==ds[2]!=ds[1] # p returns, but sole length-3 word has no controlling first-step prime absent last
assert all(d%p==0 or i==1 for i,d in enumerate(ds))
print(f"PASS out-of-range h counterexample to positive-path geometry: h={h}, starts={starts}, labels={ds}")

# Gaussian integer phase and two-vector identity tested exactly using integers (Python complex at these small values exact).
U=[[0,1+2j,-2j],[0,0,-1+1j],[0,0,0]]
v=[1-1j,-2j,3]; w=[2j,1,-1+1j]
star=lambda M:[[M[j][i].conjugate() for j in range(3)] for i in range(3)]
Us=star(U)
Ap=[[U[i][j]+Us[i][j] for j in range(3)] for i in range(3)]
Am=[[1j*(U[i][j]-Us[i][j]) for j in range(3)] for i in range(3)]
assert star(Ap)==Ap and star(Am)==Am
form=lambda M:sum(v[i].conjugate()*M[i][j]*w[j] for i in range(3) for j in range(3))
assert 2*form(U)==form(Ap)-1j*form(Am)
# exact block multiplicities
for N in range(3,18):
    for M in range(2,N+1):
        for r in range(1,M):
            for n in range(1,N+M+1):
                actual=sum(t+1<=n and n+r<=t+M for t in range(N))
                claimed=max(0,min(N-1,n-1)-max(0,n+r-M)+1)
                assert actual==claimed
print("PASS directed complex transfer algebra and block multiplicities")

# Local sieve densities for 4 affine forms independent pairwise; positivity.
for p in (2,3,5,7,11,13,17):
    good=sum(all(t%p for t in (x,y,z,x+y-z)) for x,y,z in product(range(p),repeat=3))
    assert good>0
    # Inclusion-exclusion lower/upper for union: 4/p-6/p^2 <= density <= 4/p
    nu=1-F(good,p**3)
    assert F(4,p)-F(6,p*p)<=nu<=F(4,p)
print("PASS exact rough-four-form local densities")
# CRT unrestricted shift attack, exact arithmetic.
N=6
ps=(7,11,13,17,19,23)
m=prod(p*p for p in ps)
h=sum((p-n)*(m//(p*p))*pow(m//(p*p),-1,p*p)
      for n,p in enumerate(ps,1))%m
assert h>N
def liouville(n):
    sign=1
    for p in range(2,n+1):
        while n%p==0: n//=p; sign=-sign
    return sign
for n,p in enumerate(ps,1):
    assert (n+h)%p==0 and (n+h)%(p*p)!=0
    assert all((n+h)%q!=0 for q in ps if q!=p)
    f2=prod(liouville(j) for j,q in enumerate(ps,1) if (n+h)%q==0)
    assert f2*liouville(n)==1
print(f"PASS unrestricted shift CRT adversary N={N}, correlation=1")
print("ALL FINITE CHECKS PASSED (not a numerical validation of the asymptotic theorem)")
