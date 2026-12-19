"""Evaluate the exact rail score. Two independent integral representations."""
from math import pi,sqrt,exp
import numpy as np
from scipy.integrate import quad

def autocorrelation(Y,a):
    def f(t):
        d=t/Y
        R=(1-d/2)*np.cos(pi*d/2)+np.sin(pi*d/2)/pi
        return R*exp((a*a-t*t)/8)*np.cos(a*t/4)
    q,e=quad(f,0,min(40,2*Y),epsabs=3e-12,epsrel=3e-12,limit=270)
    assert e<4e-11
    return q/sqrt(2*pi)

def frequency(Y):
    # Panel width at most pi in v=Y(k-k0). Endpoints avoid the removable poles.
    N=int(np.ceil(9*Y/pi))
    x,w=np.polynomial.legendre.leggauss(24)
    h=9*Y/N
    v=(np.arange(N)[:,None]+(x[None,:]+1)/2)*h
    H=np.sinc(v/pi-.5)+np.sinc(v/pi+.5)
    z=H**2*(h*w[None,:]/(2*pi))*np.exp(-2*(v/Y)**2)
    return np.array([(z*np.cosh(i*pi*v/Y)).sum() for i in range(3)])

def evaluate(x,z,n):
    v=x-z*z
    D=1-z*z
    L=(1-x)**2/D
    a=v/D
    b=z*(1-x)/D
    p=2*x*(1-x)**2
    p2=2*L**2*(2*a*a+b*b)
    f=1-2*p+p2
    assert 0<=p2<=p<1 and 0<=f<1 and v>0
    s=4*sqrt(2)*L**2*b*b
    assert s<2*sqrt(2)*p2
    return s*(1-f**n)/(1-f),f,p,p2

test=0
for q in (.5,.3,.15,.1):
    last=None
    for Y in (10,20,40,80,160,320,640,1280,2560):
        T=frequency(Y)
        W=[autocorrelation(Y,i*pi) for i in range(3)]
        assert np.max(np.abs(T-W))<2e-12
        z=q*T[1]/T[0]
        x=q*q*T[2]/T[0]
        S,f,p,p2=evaluate(x,z,Y)
        J=4*(x-2*q*z+q*q)/((1-x)*(1-q*q))
        assert 4-sqrt(2)*S<=4*(J/(1-f)+f**Y)+1e-13
        ratio=Y**2*(4-sqrt(2)*S)/(2*pi**4*(1+3*q*q)/(1-q*q))
        if Y==2560: assert abs(ratio-1)<.005
        if Y>=320: assert S>2
        if Y>=80 and last is not None: assert S>last
        print('q=%.2f Y=%4d score=%.10f r^2 ratio=%.8f failure=%.4g'%(q,Y,S,ratio,f**Y))
        last=S
        test+=1
print('PASS',test,'examples, exact first-success rule, independent integrals')
