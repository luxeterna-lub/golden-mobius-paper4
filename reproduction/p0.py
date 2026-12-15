"""Paper IV / Golden Mobius 001, stdlib only, Python >= 3.10.
Checks remain active under -O. No network. Optional argument: original report JSON.
The finite certificates below use fractions. Section and relaxation replay use float.
"""
import math as M
from fractions import Fraction as F
from itertools import product
from collections import Counter
import json, sys
from pathlib import Path
SHA="7a49d548f60b920b21e835d8576eb423e94945a11c6f5b3dc0b847a18af7c12c"

def sieve():
    active=[(F(0),F(1,2))]
    for q in range(1,24):
        h=F(4,9*q*(q+1))
        for p in range(q//2+1):
            x=F(p,q)
            active=[(a,b) for l,r in active for a,b in
                    [(l,min(r,x-h)),(max(l,x+h),r)] if a<=b]
    if not (active==[(F(82,297),F(851,3078)), (F(407,1377),F(293,990)),
                    (F(794,2079),F(313,819)),(F(589,1404),F(359,855))]):
        raise ArithmeticError('p0, reference line 23: verification failed')
    # sin(pi d)/pi <= d - 9d^3/7 for 0<=d<=0.1135
    d=F(227,2000)
    if not (1-3*active[1][0]<d and 5*(4*(d-9*d**3/7))**2<1):
        raise ArithmeticError('p0, reference line 27: verification failed')
    # Adjacent pairs, their mediant sequence, and the norm-unit invariant
    for (a,b,c),(p,q),(u,v),(l,r) in [
        ((5,-5,1),(3,11),(2,7),active[0]), ((1,-3,1),(3,8),(2,5),active[2]),
        ((11,-7,1),(5,12),(8,19),active[3])]:
        H=lambda p,q:a*p*p+b*p*q+c*q*q
        if not (F(p,q)<l<r<F(u,v) and u*q-v*p==1):
            raise ArithmeticError('p0, reference line 33: verification failed')
        if not (H(p,q)==-H(u,v) and abs(H(p,q))==abs(H(p+u,q+v))==1):
            raise ArithmeticError('p0, reference line 34: verification failed')
        if not (b*b-4*a*c==5):
            raise ArithmeticError('p0, reference line 35: verification failed')
        # Decide which endpoint is retained: the larger denominator is newer.
        if q>v: p,q,u,v=u,v,p,q
        if not (5*q<=2*(q+v) and 3*(q+v)<=8*q and q>=5):
            raise ArithmeticError('p0, reference line 38: verification failed')
        if not (5*v<=2*(q+2*v) and 3*(q+2*v)<=8*v):
            raise ArithmeticError('p0, reference line 39: verification failed')
        for _ in range(80):
            if not (abs(H(p,q))==1 and abs(p*v-q*u)==1):
                raise ArithmeticError('p0, reference line 41: verification failed')
            p,q,u,v=u,v,p+u,q+v
    return [[str(a),str(b)] for a,b in active]

def mul(a,b):
    # arithmetic in Z[t] with t^3=1-t^2
    x,y,z=a; i,j,k=b
    return x*i+y*k+z*j-z*k, x*j+y*i+z*k, x*k+y*j+z*i-y*k-z*j+z*k

def sharp_checks():
    l,h=F(754877666,10**9),F(754877667,10**9)
    if not (l**3+l**2<1<h**3+h**2):
        raise ArithmeticError('p0, reference line 52: verification failed')
    def low(a,b):
        # min distance to an integer over [a,b]
        return max(F(0),min(a-M.floor(a),M.ceil(a)-b))
    for m in range(1,100):
        d=max(low(m*l,m*h),low(m*l*l,m*h*h))
        if not (m*d*d*(8*l*l+7*l-4)>1):
            raise ArithmeticError('p0, reference line 58: verification failed')
    # Enclose each integer polynomial at the real root by termwise monotonicity.
    def interval(coeff):
        pairs=[sorted((c*l**i,c*h**i)) for i,c in enumerate(coeff)]
        return sum(a for a,b in pairs),sum(b for a,b in pairs)
    # |a+b*z+c*z^2|^2, z a complex root. 1/t=t+t^2, 1/t^2=1+t.
    cand=[]
    for a,b,c in product(range(-1,2),repeat=3):
        lo,hi=interval((a,b,c))
        # z + zbar = -1-t, z^2 + zbar^2 = 1-t^2,
        # (z+zbar)|z|^2 = -(1+t+t^2).
        g=interval((a*a+c*c-a*b+a*c-b*c,b*b+c*c-a*b-b*c,b*b-a*c-b*c))[0]
        if lo<=F(68,100) and hi>=-F(68,100) and g<=F(134,100)**2:
            cand.append((a,b,c))
    if not (set(cand)=={(0,0,k) for k in [-1,0,1]}):
        raise ArithmeticError('p0, reference line 72: verification failed')
    for m,p,q in product(range(3),repeat=3):
        L=(p,m,q)
        y=mul(mul(L,L),(p-q,-m,m))
        if not (tuple(k%3 for k in y) not in {(0,0,1),(0,0,2)}):
            raise ArithmeticError('p0, reference line 76: verification failed')
    return dict(small_denominators=99,box_survivors=cand,mod3_rows=27)

def spectrum(a,b,n,mu,chi=45):
    R=M.sqrt(1-mu*mu)
    rows=[]
    for j in range(1,n):
        u,v=(M.sin(M.pi*(j*a%1)),M.sin(M.pi*(j*b%1)))
        w=u*u+(mu/R*v)**2
        rows.append((2*R*M.sqrt(w), 2*M.hypot(R*M.sin(M.radians(chi))*u,mu*v),j,w))
    dm,_,k,_=min(rows)
    _,ds,ks,_=min(rows,key=lambda x:x[1])
    bins=Counter((int((j*a%1)*16),int((j*b%1)*16)) if mu else int((j*a%1)*64)
                 for j in range(n))
    H=-M.fsum(c/n*M.log(c/n) for c in bins.values())/M.log(min(n,256 if mu else 64))
    en=M.fsum((1-j/n)/(w+.012**2) for _,_,j,w in rows)/(n-1)
    crowd=M.fsum((1-j/n)*M.exp(-w/.0009) for _,_,j,w in rows)
    return dict(dMinSec=dm,mMin=k,clearance=dm*(n**.5 if mu else n),eRep=en,
                hCov=H,occupied=len(bins),setharesRoughness=-M.expm1(-crowd/M.sqrt(n)),
                dS5=ds,mS5=ks,cell_multiplicities=dict(Counter(bins.values())))

def relax(X,Y,mu,N):
    # Independent scalar replay. Last gradient is the pre-update value.
    x,y=X/360,Y/360
    w=mu*mu/(1-mu*mu)
    for i in range(1080):
        z=min(i/912,1)
        L=1.35*(220/1.35)**z
        eps=.2*.02**z
        k=min(260,N,max(1,int(L*(.875+3.75*max(z-.9,0) if mu else 2.125))))
        gx=gy=norm=0.
        for j in range(1,k+1):
            r=M.pi*j
            d=eps**2+M.sin(r*x)**2+w*M.sin(r*y)**2
            f=r*M.exp(-j/L)/(d*d)
            gx+=f*M.sin(2*r*x)
            gy+=f*w*M.sin(2*r*y)
            norm+=r*f
        hy=gy*(1+19*M.exp(-10*z))
        speed=min(1,.005*M.exp(4*z)) if mu else 1
        size=min(speed/(4*norm),.018*(1-.88*z)/M.hypot(gx,hy))
        x,y=(x+size*gx)%1,(y+size*hy)%1
    return dict(seed=[X,Y],theta1Deg=360*x,theta2Deg=360*y,metric=spectrum(x,y,N,mu))

def main():
    t=.7548776662466927
    a=(3-M.sqrt(5))/2
    D=2*t+t**4; K=3+t-t*t
    vals={"golden":spectrum(a,0,233,0),"regular":spectrum(89/233,0,233,0),
          "naive":spectrum(a,1-a,256,.45),"plastic":spectrum(1-t,1-t*t,256,.45)}
    if not (spectrum(89/233,0,234,0)["dMinSec"]<1e-12):
        raise ArithmeticError('p0, reference line 126: verification failed')
    if not (vals["naive"]["occupied"]==17 and vals["plastic"]["occupied"]==219):
        raise ArithmeticError('p0, reference line 127: verification failed')
    scale={key:vals["plastic"][key]/vals["naive"][key] for key in ["dMinSec","dS5"]}
    times=[[k for k in range(233) if int((k*a%1)*12)==j] for j in range(12)]
    gaps=[[v-u for u,v in zip(ts,ts[1:])] for ts in times]
    if not (all(set(row)=={8,13,21} for row in gaps)):
        raise ArithmeticError('p0, reference line 131: verification failed')
    # Exact rational rotation. Integers avoid ties in the floor operation.
    rational=[12*(2*k%5)//5 for k in range(5)]
    seeds=[(68,131),(67,131),(69,131),(68,130),(68,132)]
    endpoints=[relax(108,0,0,233)]+[relax(x,y,.45,256) for x,y in seeds]
    out=dict(rational_exclusions=sieve(),cubic_checks=sharp_checks(),
             safe_c=(K*(D+(1+t*t)/2))**-.5,sharp_c=(D*K)**-.5,
             sections=vals,gains=scale,return_histogram=dict(Counter(sum(gaps,[]))),
             rational_bins=rational,relax=endpoints)
    if len(sys.argv)>1:
        src=json.loads(Path(sys.argv[1]).read_text(encoding="utf-8-sig"))
        if not (src["sha256"]==SHA):
            raise ArithmeticError('p0, reference line 142: verification failed')
        v=src["gates"]; cmp=v["V3"]["counterexample"]
        rows=[cmp["current"],cmp["regular"],v["V4"]["naive"],v["V4"]["plastic"]]
        for actual,ref in zip(vals.values(),rows):
            for key in ["dMinSec","eRep","occupied","hCov","clearance","mMin","setharesRoughness"]:
                if key in ref:
                    if not (abs(actual[key]-ref[key])<1e-8):
                        raise ArithmeticError((key,actual[key],ref[key]))
        if not (v["V9"]["modes"]["gaps"]==gaps):
            raise ArithmeticError('p0, reference line 148: verification failed')
        refs=[v["V6"]["results"][0]["position"]]+[e["final"] for e in src["preflight"]["basins"]]
        if not (len(refs)==len(endpoints)):
            raise ArithmeticError('p0, reference line 150: verification failed')
        diffs=[abs(U[k]-V[k]) for U,V in zip(endpoints,refs)
               for k in (["theta1Deg","theta2Deg"] if U["seed"][1] else ["theta1Deg"])]
        out["max_endpoint_delta_degrees"]=max(diffs)
        if not (max(diffs)<1e-6):
            raise ArithmeticError(diffs)
        out["report_comparison"]="PASS"
    print(json.dumps(out,indent=2,allow_nan=False))

if __name__=="__main__": main()
