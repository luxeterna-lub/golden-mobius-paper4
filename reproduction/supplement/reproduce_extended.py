"""Fixed terminal potential in turns. Read the archived p0.json. Supports python -O."""
import json, math, sys, hashlib
from pathlib import Path
import numpy as np
import mpmath as mp
mp.mp.dps=50
def check(ok, msg):
    if not ok: raise ArithmeticError(msg)

def jet(x, n, high=False):
    if high:
        w=[mp.mpf(1)] if len(x)==1 else [mp.mpf(1),mp.mpf(81)/319]
        v=mp.mpf(0)
        g=mp.matrix(len(x),1)
        H=mp.matrix(len(x))
        for j in range(1,n+1):
            r=mp.pi*j
            c=mp.exp(-mp.mpf(j)/220)
            s=[mp.sin(r*t) for t in x]
            u=[mp.cos(r*t) for t in x]
            d=mp.mpf('0.004')**2+sum(a*b*b for a,b in zip(w,s))
            b=[2*r*a*t*z for a,t,z in zip(w,s,u)]
            v+=c/d
            for i in range(len(x)):
                g[i]-=c*b[i]/d**2
                H[i,i]-=2*c*r*r*w[i]*(1-2*s[i]**2)/d**2
                for k in range(len(x)): H[i,k]+=2*c*b[i]*b[k]/d**3
        return v,g,H
    w=np.array([1.,81/319][:len(x)])
    r=np.arange(1,n+1)[:,None]*np.pi
    c=np.exp(-np.arange(1,n+1)/220)
    s=np.sin(r*x)**2
    d=.004**2+s@w
    b=r*w*np.sin(2*r*x)
    H=b.T@((2*c/d**3)[:,None]*b)-np.diag((c/d**2)@(2*r*r*w*(1-2*s)))
    return sum(c/d),-(c/d**2)@b,H

def extend(seed,x,kind):
    n=233 if len(x)==1 else 256
    x=np.asarray(x,float)
    v0,g0,_=jet(x,n)
    for it in range(20000):
        v,g,H=jet(x,n)
        check(np.isfinite(v) and np.isfinite(H).all(),'nonfinite')
        scale=max(1.,np.linalg.norm(H,2))
        if np.linalg.norm(g)/scale<2e-12 and np.linalg.eigvalsh(H)[0]>0: break
        step=min(1/scale,.0001/max(np.linalg.norm(g),1e-30))
        for j in range(45):
            y=(x-step*g)%1
            if jet(y,n)[0]<=v-step*.0001*(g@g)+1e-12*v: break
            step*=.5
        else: raise ArithmeticError(('line search',seed))
        x=y
    else: raise ArithmeticError(('iteration limit',seed))
    start=x.copy()
    X=mp.matrix(list(x))
    for polish in range(8):
        V,G,A=jet(X,n,True)
        if mp.norm(G)<mp.mpf('1e-30'): break
        X-=mp.lu_solve(A,G)
    ev=list(mp.eigsy(A,eigvals_only=True))
    drift=max(abs(float(u)-a) for u,a in zip(X,start))
    check(mp.norm(G)<mp.mpf('1e-30') and min(ev)>0 and drift<1e-7 and V<=v0+1e-8,('polish',seed))
    return dict(kind=kind,seed_deg=seed,N=n,initial_V=v0,initial_grad=float(np.linalg.norm(g0)),
                descent_steps=it,newton_steps=polish,polish_shift_turns=drift,
                final_deg=[mp.nstr(u*360,36) for u in X],V=mp.nstr(V,30),
                grad_norm=mp.nstr(mp.norm(G),9),hessian_eigenvalues=[mp.nstr(u,20) for u in ev])

def main():
    raw=(Path(__file__).resolve().parents[1] / "p0.json").read_bytes()
    rows=[]
    for r in json.loads(raw)['relax']:
        x=[r['theta1Deg']/360]
        if r['seed'][1]: x.append(r['theta2Deg']/360)
        rows.append(extend(r['seed'],x,'replay'))
    check(len(rows)==6,'replays')
    # Fresh starts directly on the frozen objective, grid of cell centres.
    for i in range(6):
        for j in range(6):
            seed=[15+30*i,15+30*j]
            check(seed not in [r['seed_deg'] for r in rows],'duplicate seed')
            rows.append(extend(seed,[t/360 for t in seed],'grid'))
    def key(r): return tuple(round(float(u),8) for u in r['final_deg'])
    original=set(map(key,rows[1:6]))
    grid=list(map(key,rows[6:]))
    out=dict(replay_sha256=hashlib.sha256(raw).hexdigest(),L=220,epsilon=.004,K='N',
             mp_dps=mp.mp.dps,numpy=np.__version__,mpmath=mp.__version__,
             distinct_replay_2d=len(original),distinct_grid=len(set(grid)),
             grid_replay_matches=sum(u in original for u in grid),rows=rows)
    print(json.dumps(out,allow_nan=False,indent=2))
if __name__=='__main__': main()