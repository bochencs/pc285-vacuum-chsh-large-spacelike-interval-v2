"""Independent Gaussian block formulas and weighted packet integrals."""
from math import pi, sqrt, log, ceil, exp
import sympy as s
import numpy as np
x,v=s.symbols('x v',positive=True); d=1-x
M2=(x-v)/d**2; b=v/d**2; a=(d+v)/d**2
U=4*x*d**2-2*(M2+2*b**2)/a**4
D=4-8*M2/a**4/U
assert s.simplify(D.subs(v,0))==0
assert s.simplify(s.diff(D,v).subs(v,0)-8*(1/x+4/d))==0
print("Gaussian normalized deficit at variance=0 vanishes. Derivative 8*(1/x+4/(1-x)).")
def test(Y,q,n):
    # h-hat is the sum of two shifted cardinal sines, divided by sqrt(2*pi)
    k=np.arange(-8*Y,8*Y+0.1,0.125)
    h=(np.sinc(k/pi+0.5)+np.sinc(k/pi-0.5))/sqrt(2*pi)
    prob=h**2*np.exp(-2*(k/Y)**2)
    prob/=prob.sum()
    R=q*np.exp(-pi*k/Y)
    x=float(np.dot(prob,R*R))
    m=float(np.dot(prob,R))
    v=float(np.dot(prob,(R-m)**2))
    x=m*m+v
    d=1-x
    M2=m*m/d**2
    a=(d+v)/d**2
    b=v/d**2
    P=2*x*d**2
    U=2*P-2*(M2+2*b**2)/a**4
    L=4*float(np.dot(prob,(R-q)**2))/(d*(1-q*q))
    DS0=16*d**2*v*(x*(4*d**3+6*d*d*v+4*d*v*v+v**3)+d**4-v*d*d)/(U*(d+v)**4)
    DS=DS0+(4-DS0)*(1-U)**n
    assert 0<P<=U<=1
    assert 0<DS<=4*(L/U+(1-U)**n)+1e-14
    print("Y=%5d q=%.5f Y*r=%.7f limit=%.7f" %(Y,q,Y*sqrt(DS),sqrt(2)*pi*pi*sqrt((1+3*q*q)/(1-q*q))))
for Y in [250,1000,4000,16000]:
    for q in [0.3,0.6]:
        test(Y,q,Y)
    test(Y,1/sqrt(Y),ceil(4*Y*log(Y)))

