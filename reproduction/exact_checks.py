"""Exact finite checks for the two proofs. Decimal literals enter as fractions."""
from fractions import Fraction as F
from math import isqrt, factorial
from itertools import product
from p0 import sieve, sharp_checks
from certify import PI,S
def test():
    # First 23 exclusion steps use exact rational endpoints in p0.sieve().
    live=sieve()
    if not (F(5,17)<F(live[1][0])<F(live[1][1])<F(8,27)):
        raise ArithmeticError('exact_checks, reference line 11: verification failed')
    for A,B,p,q,u,v in [(1,-3,2,5,3,8),(5,-5,2,7,3,11),
                          (11,-7,5,12,8,19),(19,-9,5,17,8,27)]:
        H=lambda a,b:A*a*a+B*a*b+b*b
        if not (B**2-4*A==5 and abs(H(p,q))==1):
            raise ArithmeticError('exact_checks, reference line 15: verification failed')
        if not (H(p,q)==-H(u,v)==H(p+u,q+v)):
            raise ArithmeticError('exact_checks, reference line 16: verification failed')
        if not (abs(p*v-q*u)==1 and q>=5):
            raise ArithmeticError('exact_checks, reference line 17: verification failed')
        if not (5*q<=2*(q+v) and 3*(q+v)<=8*q):
            raise ArithmeticError('exact_checks, reference line 18: verification failed')
        if not (5*v<=2*(q+2*v) and 3*(q+2*v)<=8*v):
            raise ArithmeticError('exact_checks, reference line 19: verification failed')
    R=10**36
    s=isqrt(5*R**2)
    if not (s*s<5*R**2<(s+1)**2):
        raise ArithmeticError('exact_checks, reference line 22: verification failed')
    z,Z=F(s,R),F(s+1,R)
    for k,(a,b) in enumerate([((3-Z)/2,(3-z)/2),((5-Z)/10,(5-z)/10),
                                ((7+z)/22,(7+Z)/22),((9+z)/38,(9+Z)/38)]):
        for q in range(1,8):
            m=int(q*a)
            d=min(q*a-m,m+1-q*b)
            if not (0<d<=F(1,2)):
                raise ArithmeticError('exact_checks, reference line 29: verification failed')
            if (k,q)!=(3,3):
                # Monotonicity of sine allows evaluation at a convenient lower bound.
                y=min(d,F(1,3))
                if not ((q+1)*(y-2*y**3)*z>1):
                    raise ArithmeticError('exact_checks, reference line 33: verification failed')
    d,D0=1-3*(9+Z)/38,1-3*(9+z)/38
    if not (4*d*z>1):
        raise ArithmeticError('exact_checks, reference line 35: verification failed')
    # sin(w)/w is decreasing. Alternating Taylor bounds on [0,1].
    def sinc(w,n):
        if not (0<w<1):
            raise ArithmeticError('exact_checks, reference line 38: verification failed')
        return sum((-1)**j*w**(2*j)/factorial(2*j+1) for j in range(n+1))
    lo,hi=F("0.69420454955"),F("0.69420454956")
    if not (4*d*z*sinc(F(PI.h,S)*lo*D0,9)>1):
        raise ArithmeticError('exact_checks, reference line 41: verification failed')
    if not (4*D0*Z*sinc(F(PI.l,S)*hi*d,8)<1):
        raise ArithmeticError('exact_checks, reference line 42: verification failed')
    print("arc cases, chord transition and sieve OK",float(lo),float(hi))
    print(sharp_checks())
    l,h=F("0.754877666"),F("0.754877667")
    dl,dh=2*l+l**4,2*h+h**4
    kl,kh=3+l-h*h,3+h-l*l
    if not (F(1, dl*kl)<F('.172') and dh+(1+h*h)*F(".415")/1000<F("1.836")):
        raise ArithmeticError('exact_checks, reference line 48: verification failed')
    if not (5*F(".415")/(dl*F(".42")*1000)<F(".003")):
        raise ArithmeticError('exact_checks, reference line 49: verification failed')
    if not (5*F(".172")/(dl*F("2.417"))<F(".195")):
        raise ArithmeticError('exact_checks, reference line 50: verification failed')
    if not (F('1.836')**2*F('.195')<F('.68')):
        raise ArithmeticError('exact_checks, reference line 51: verification failed')
    if not (F('.195')*kh*F('.172')/10**6 < F('0.00000011')):
        raise ArithmeticError('exact_checks, reference line 52: verification failed')
    if not (kh/dl<F("1.31765457")**2):
        raise ArithmeticError('exact_checks, reference line 53: verification failed')
    if not ((F("1.31765457")+F("0.00000011"))**2<1+l):
        raise ArithmeticError('exact_checks, reference line 54: verification failed')
    # An exact 27-case check using a slightly relaxed complex cap.
    survivors=[]
    for a,b,c in product((-1,0,1),repeat=3):
        def low(cc):
            return sum(min(x*l**j,x*h**j) for j,x in enumerate(cc))
        R0=low([a,b,c]);R1=-low([-a,-b,-c])
        q=low([a*a+c*c-a*b+a*c-b*c,b*b+c*c-a*b-b*c,b*b-a*c-b*c])
        if R0<=F('.68') and R1>=F('-.68') and q<=F('1.3177')**2:
            survivors.append((a,b,c))
    if not (survivors==[(0,0,0)]):
        raise ArithmeticError('exact_checks, reference line 64: verification failed')
    print("Hibiki box, nonzero survivors: 0")
if __name__=="__main__": test()
