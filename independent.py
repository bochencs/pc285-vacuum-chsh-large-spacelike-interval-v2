"""Finite checks of geometry, the modular projection and the rapidity estimate."""
from fractions import Fraction as Q
from itertools import product
from math import comb, pi
import numpy as np
from numpy import linalg as la

# The finite cylinders and the duration root.
n=0
for i,j,k in product(range(1,17),repeat=3):
    T,a,g=Q(i,7),Q(j,j+1),Q(k,13)
    D2=4*T*g+g*g
    assert (2*(T+a)+g-2*a)**2-4*T*T==D2
    assert 2*(2*T)*g+g*g==D2
    assert (T+a+g/2)-(T/2+g/2)==T+a-T/2
    u=(Q(i,j)+1)/2
    assert (u+g)**2-u*u==2*u*g+g*g
    n+=1
print('finite cylinders and duration identity',n,'PASS')

# Hyperbola parametrized rationally, X^2-t^2=R^2 for R=D/2.
def hyper(R,v):
    return R*(v+1/v)/2,R*(v-1/v)/2
n=0
for l in (Q(1,10),Q(2),Q(532,5)):
    params=[Q(i,j) for i in range(1,10) for j in range(1,7)]
    for u,v in product(params,repeat=2):
        x,t=hyper(l,u)
        y,s=hyper(l,v)
        assert (x+y)**2-(t-s)**2==l*l*(u*v+1/(u*v)+2)>=4*l*l
        assert ((x+y)**2-(t-s)**2==4*l*l)==(u*v==1)
        assert (x-y)**2 < (t-s)**2 or u==v
        n+=1
print('accelerated laboratories',n,'PASS')

# The real orthogonal projection, on a pair of modular eigenvalues q and 1/q.
n=0
for i,j in product(range(1,43),repeat=2):
    w=Q(i,j)
    for sign in (1,-1): # real and imaginary blocks
        P=np.array([[1,-sign*w],[-sign*w,w*w]],dtype=object)/(1+w*w)
        assert np.array_equal(P@P,P) and np.array_equal(P,P.T)
        x=np.array([1,sign*w],dtype=object)
        z=np.array([w,sign],dtype=object)
        assert not any(P@z)
        assert list(P@x)==[(1-w*w)/(1+w*w),sign*w*(w*w-1)/(1+w*w)]
        n+=1
print('real modular projection blocks',n,'PASS')

# Direct CHSH sum of squares and mean checks for random normalized pure
# two-qubit states, concentrating some draws close to equality.
rng=np.random.default_rng(240951)
X=np.array([[0,1],[1,0]])
Y=np.array([[0,-1j],[1j,0]])
Z=np.diag([1,-1])
I=np.eye(2)
def spin(d):
    return sum(a*S for a,S in zip(d/la.norm(d),(X,Y,Z)))
def value(A,B,C,D):
    return np.kron(A,C+D)+np.kron(B,C-D)
n=near=0
for i in range(1800):
    eps=10**rng.uniform(-6,1)
    rangle=np.pi/4 + rng.normal()*eps
    v=np.array([np.cos(rangle),0,0,np.sin(rangle)])
    a,b,c,d=[spin(np.array(u)+eps*rng.normal(size=3)) for u in
             ((0,0,1),(1,0,0),(1,0,1),(-1,0,1))]
    if i%3==0:
        a,b,c,d=[p*(1-rng.random()*min(eps,1)) for p in (a,b,c,d)]
    S=np.vdot(v,value(a,b,c,d)@v)
    assert abs(S.imag)<1e-12
    if S.real<0:
        a,b=-a,-b
    r2=4-np.sqrt(2)*abs(S.real)
    A,B,C,D=[np.kron(p,I) for p in (a,b)]+[np.kron(I,p) for p in (c,d)]
    for p,q,s,t in ((A,B,C,D),(C,D,A,B)):
        dev=la.norm((p-(s+t)/np.sqrt(2))@v)**2+la.norm((q-(s-t)/np.sqrt(2))@v)**2
        lhs=dev+sum(1-la.norm(L@v)**2 for L in (p,q,s,t))
        assert abs(lhs-r2)<1e-13
        assert abs(np.vdot(v,p@v))**2 <=(4+2*np.sqrt(2))**2*r2+1e-12
    near+=int(r2<=1/256)
    n+=1
assert near>350
print('CHSH sum of squares',n,'including',near,'near equality PASS')

# Scalar Dirichlet cutoff scaling using a real-space trial vector and FFT.
err=[]
for width in (32,64,128,256,512,1024,2048):
    z=np.arange(-8192,8192)/1024
    u=np.where(abs(z)<=1,np.cos(pi*z/2),0)
    f=np.fft.fft(u)
    k=2*pi*np.fft.fftfreq(len(z),width/1024)
    r=width*la.norm(np.tanh(pi*k)*f)/la.norm(f)
    err.append(abs(r-pi*pi/2))
assert all(a>b for a,b in zip(err,err[1:])) and err[-1]<0.01
print('Dirichlet scalar check',r,'target',pi*pi/2,'PASS')
