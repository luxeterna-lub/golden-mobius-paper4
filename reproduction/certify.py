"""Self-contained verification of small balls for the exact terminal potential.
All interval endpoints are integers in units 1/S. Python 3.10+, no packages.
Input centers are finite decimals taken as exact candidates, not as exact roots.
"""
from math import factorial
from pathlib import Path
from decimal import Decimal
import json
ROOT=Path(__file__).resolve().parent
S=10**42
def up(a,b): return -((-a)//b)
class I:
    def __init__(self,l,h=None):
        self.l=l; self.h=l if h is None else h
        if not (self.l<=self.h):
            raise ArithmeticError('certify, reference line 15: verification failed')
    def __add__(self,b):
        b=as_iv(b);return I(self.l+b.l,self.h+b.h)
    __radd__=__add__
    def __neg__(self): return I(-self.h,-self.l)
    def __sub__(self,b): return self+(-as_iv(b))
    def __rsub__(self,b): return as_iv(b)+(-self)
    def __mul__(self,b):
        b=as_iv(b); x=(self.l*b.l,self.l*b.h,self.h*b.l,self.h*b.h)
        return I(min(x)//S,up(max(x),S))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=as_iv(b)
        if not (b.l>0):
            raise ArithmeticError('certify, reference line 28: verification failed')
        return self*I((S*S)//b.h,up(S*S,b.l))
    def mag(self): return max(abs(self.l),abs(self.h))
    def grow(self,r): return I(self.l-r,self.h+r)
def as_iv(x):
    if isinstance(x,I): return x
    if not (isinstance(x,int)):
        raise ArithmeticError('certify, reference line 34: verification failed')
    return I(x*S)
def R(n,d): return I((n*S)//d,up(n*S,d))
def decimal(x):
    a,b=Decimal(str(x)).as_integer_ratio()
    return R(a,b)
def atan_inv(n):
    # alternating series, 34 terms and next term error
    return sum((R((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(34)),I(0)).grow(up(S,69*n**69))
PI=16*atan_inv(5)-4*atan_inv(239)
if not (PI.h-PI.l < 10**6):
    raise ArithmeticError('certify, reference line 44: verification failed')
def taylor(x,lo,step):
    # sin through degree 51, cos or exp through degree 52.
    # Lagrange remainder uses |derivative|<=1 (exp input <=0).
    if not (x.mag()<=2*S and (step==2 or x.h<=0)):
        raise ArithmeticError('certify, reference line 48: verification failed')
    deg=51 if lo else 52
    v=R(1,factorial(deg))
    y=x if step==1 else (-x*x)
    for j in range(deg-step,lo-1,-step):
        v=R(1,factorial(j))+v*y
    if lo: v=v*x
    return v.grow(up(S*2**(deg+1),factorial(deg+1)))
def sincos(u):
    # angle is 2*pi*u. Range reduce with an exact quarter turn.
    k=(2*(u.l+u.h)+S//2)//S
    x=2*PI*(u-R(k,4))
    s,c=taylor(x,1,2),taylor(x,0,2)
    return ((s,c),(c,-s),(-s,-c),(-c,s))[k%4]
DECAY=[taylor(R(-j,220),0,1) for j in range(1,257)]
def derivatives(center,n,radius,hes):
    w=[as_iv(1)] if n==233 else [as_iv(1),R(81,319)]
    pts=[(decimal(u)/360).grow(radius) for u in center[:len(w)]]
    G=[I(0) for _ in w]
    H=[[I(0) for _ in w] for _ in w]
    for j in range(1,n+1):
        c=DECAY[j-1];r=j*PI
        pairs=[sincos(j*u) for u in pts]
        den=R(1,62500)+sum((b*(1-cos)/2 for b,(_,cos) in zip(w,pairs)),I(0))
        v=[b*r*sin for b,(sin,_) in zip(w,pairs)]
        base=c/(den*den)
        for i in range(len(w)):
            G[i]=G[i]-base*v[i]
            if hes:
                for k in range(len(w)):
                    y=2*base*v[i]*v[k]/den
                    if i==k:y=y-2*base*r*r*w[i]*pairs[i][1]
                    H[i][k]=H[i][k]+y
    return G,H
def main():
    radius=S//10**10
    boxes=[]
    d=json.loads((ROOT/'fixed.json').read_text('utf8'),parse_float=Decimal)
    for row in d['rows']:
        label=row['label']; n=row['N']
        end=row['checkpoints'][str(d['frozen_steps'])]['degrees']
        center=[str(round(a,11)) for a in end]
        G,_=derivatives(center,n,0,False)
        _,H=derivatives(center,n,radius,True)
        kappa=10**14 if n==233 else 4*10**8
        A=H[0][0]-kappa
        if not (A.l>0):
            raise ArithmeticError('certify, reference line 94: verification failed')
        if n!=233:
            if not ((A*(H[1][1]-kappa)-H[0][1]*H[0][1]).l>0):
                raise ArithmeticError('certify, reference line 96: verification failed')
        g2=sum(x.mag()**2 for x in G)
        if not (g2 < (kappa*radius)**2):
            raise ArithmeticError('certify, reference line 98: verification failed')
        if not (all((decimal(a)-decimal(b)).mag() < 36*radius for a,b in zip(end,center))):
            raise ArithmeticError('certify, reference line 99: verification failed')
        # Overlapping A boxes must use identical centers. All others are disjoint.
        for prev in boxes:
            if prev['N']==n and prev['degrees']!=center:
                if not (any((decimal(a)-decimal(b)).l>720*radius or
                           (decimal(b)-decimal(a)).l>720*radius for a,b in zip(center,prev['degrees']))):
                    raise ArithmeticError('certify, reference line 103: verification failed')
        boxes.append(dict(label=label,N=n,degrees=center,lower_curvature=kappa,
                          grad_component_bounds_scaled=[g.mag() for g in G]))
    count=len({(r['N'],tuple(r['degrees'])) for r in boxes})
    print('verified distinct balls',count)
    if not (len(boxes)==15 and count==12):
        raise ArithmeticError('certify, reference line 109: verification failed')
    if not (len({tuple(r['degrees']) for r in boxes if r['N']==233})==1):
        raise ArithmeticError('certify, reference line 110: verification failed')
    # The algebraic targets lie inside these rational turn boxes by sign change.
    def holds(x,fun):
        a,b=decimal(x).l-10**(42-16),decimal(x).h+10**(42-16)
        return (fun(I(a)).h<0<fun(I(b)).l) or (fun(I(b)).h<0<fun(I(a)).l)
    if not (holds("0.38196601125010515",lambda x:x*x-3*x+1)):
        raise ArithmeticError('certify, reference line 115: verification failed')
    if not (holds("0.75487766624669276",lambda x:x*x*x+x*x-1)):
        raise ArithmeticError('certify, reference line 116: verification failed')
    # t width above gives <2e-16 error in t^2. Use exact decimal arithmetic.
    from decimal import localcontext
    with localcontext() as ctx:
        ctx.prec=65
        t=Decimal("0.75487766624669276")
        target=[[Decimal("0.38196601125010515")*360],[(1-t)*360,(1-t*t)*360]]
    targets=[]
    for n,xy in zip((233,256),target):
        G,_=derivatives(xy,n,S//10**15,False)
        if not (any(g.h<0 or g.l>0 for g in G)):
            raise ArithmeticError('certify, reference line 126: verification failed')
        targets.append(dict(N=n,gradient_intervals_scaled=[[g.l,g.h] for g in G]))
    print("nonstationary targets", [[(a/S,b/S) for a,b in f['gradient_intervals_scaled']] for f in targets])
    obj=dict(targets=targets,scale=S,radius_turns='1e-10',balls=boxes,distinct=count)
    (ROOT/'balls.json').write_text(json.dumps(obj,indent=2)+'\n','utf8',newline='\n')
if __name__=='__main__':
    main()
