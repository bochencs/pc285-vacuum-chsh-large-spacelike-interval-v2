"""Test the full real covariance contraction and signed CHSH expression."""
from math import sqrt
import numpy as np
from scipy.linalg import eigh

basis=np.eye(4)
e0,e1,a,b=basis
plus,minus=(a+b)/sqrt(2),(a-b)/sqrt(2)
def projector(v):
    return np.outer(v,v.conj())
def product(x,y):
    return projector(np.kron(x,y))
psi=(-3*np.kron(a,a)+np.kron(a,b)+np.kron(b,a)+np.kron(b,b))/sqrt(12)
nu=1/sqrt(2)
A=projector(b)
C=projector(plus)+projector(e1)
fullbasis = [projector(v) for v in (e1,a,b)]
for i in range(4):
    for j in range(i+1,4):
        E=np.outer(basis[i],basis[j])
        fullbasis.extend([E+E.T,1j*(E-E.T)])
# Hermitian space modulo identity is dimension 15.
assert len(fullbasis)==15

def test(s):
    rho=(1-2*nu*s-2*s**2-2*nu*s**3-3*s**4)*product(e0,e0)
    for weight,x,y in [(nu*s,e0,e1),(s*s,e0,a),(nu*s**3,e1,minus)]:
        rho+=weight*(product(x,y)+product(y,x))
    rho+=3*s**4*projector(psi)
    marginal=np.einsum('ijkj->ik',rho.reshape(4,4,4,4))
    assert np.allclose(marginal,np.einsum('ijil->jl',rho.reshape(4,4,4,4)))
    assert np.linalg.eigvalsh(marginal)[0]>0
    rho=(1-s**5)*rho+s**5*np.kron(marginal,marginal)
    def mean(X): return np.trace(X@marginal).real
    def joint(X,Y): return np.trace(np.kron(X,Y)@rho).real
    def cov(X,Y): return joint(X,Y)-mean(X)*mean(Y)
    def gram(X,Y): return mean(X@Y)-mean(X)*mean(Y)
    G,K=(np.array([[f(X,Y) for Y in fullbasis] for X in fullbasis]) for f in (gram,cov))
    assert np.allclose(K,K.T)
    t=max(abs(eigh(K,G,eigvals_only=True)))
    # Difference of two order-s^3 expectations loses precision at s=1e-9.
    # Compute the subtracted event directly using a complementary projection.
    excess=4*(joint(A,A)-2*joint(A,np.eye(4)-C)-joint(C,C))
    assert abs(excess/s**4-1)<=6*s
    assert s*.8<t<2*s
    return t/s,excess/s**4,excess/t**4

for n in range(2,10):
    s=10.**(-n)
    ratio=test(s)
    print("s=%8.1e t/s=%.9f (S-2)/s^4=%.9f (S-2)/t^4=%.9f"%(s,*ratio))
assert max(abs(x-1) for x in ratio)<.001
print("PASS numerical 15-dimensional Hermitian covariance check on 8 scales")
