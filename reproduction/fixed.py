"""Paper IV, E2 extension. Python 3.10+ and NumPy. No original machine logs required.
The continuation is an experiment on the frozen update, not an application run.
"""
import json, math, platform
from pathlib import Path
import numpy as np
from p0 import relax, spectrum
ROOT=Path(__file__).resolve().parent
G=(3-math.sqrt(5))/2
T=.7548776662466927
P=(360*(1-T),360*(1-T*T))
STEPS=32768
REF=json.loads((ROOT/'p0.json').read_text(encoding='utf8'))['relax']
def prep():
    for row in REF:
        x,y=row['seed']
        r=relax(x,y,.45 if y else 0,256 if y else 233)
        if not (max(abs(r[k]-row[k]) for k in ['theta1Deg','theta2Deg'])<1e-6):
            raise ArithmeticError('fixed, reference line 18: verification failed')
        yield ('A' if y==0 else 'B'+str(1+[(68,131),(67,131),(69,131),(68,130),(68,132)].index((x,y))),x,y,r,'scheduled')
    for i,x in enumerate((107,109),1): yield 'A'+str(i),x,0,relax(x,0,0,233),'scheduled'
    for i,(u,v) in enumerate(((0,0),(-1,0),(1,0),(0,-1),(0,1)),1):
        x,y=P[0]+u,P[1]+v
        yield 'C'+str(i),x,y,relax(x,y,.45,256),'scheduled'
    for label,x,y in [('D1',360*G,0),('D2',*P)]:
        yield label,x,y,dict(theta1Deg=x,theta2Deg=y),'fixed only'

def fixed_params(n):
    mu=.45 if n==256 else 0.
    k=np.arange(1,n+1,dtype=np.float64)
    # span * 220 exceeds the respective cap for both modes
    return mu, np.array([1.,mu**2/(1-mu**2)]),k*np.pi,np.exp(-k/220)
def values(u,n):
    mu,w,r,c=fixed_params(n)
    a=r[:,None]*u
    d=.004**2+(np.sin(a)**2*w).sum(axis=1)
    v=w*r[:,None]*np.sin(2*a)
    g=-(v*(c/d**2)[:,None]).sum(axis=0)
    H=2*v.T@((c/d**3)[:,None]*v)
    H-=np.diag((2*(c*r*r/d**2)[:,None]*w*np.cos(2*a)).sum(axis=0))
    H=H[:1,:1] if n==233 else H
    return dict(degrees=(360*u).tolist(),U=float(np.sum(c/d)),gradient=g.tolist(),
                eigenvalues=np.linalg.eigvalsh(H).tolist(),step_scale=float(np.sum(c*r*r/d**2)),
                dmin=spectrum(*u,n,mu)['dMinSec'])
def follow(name,x,y,row,mode):
    n=233 if not y else 256
    mu,w,r,c=fixed_params(n)
    u=np.array([row['theta1Deg'],row['theta2Deg']])/360
    start=u.copy()
    rate=.005*math.exp(4) if mu else 1.
    mob=1+19*math.exp(-10)
    checkpoints={0:values(u,n)}
    skipped=None
    for i in range(1,STEPS+1):
        a,b=r*u[0],r*u[1]
        d=np.sin(a)**2+w[1]*np.sin(b)**2+.004**2
        l=c*r/d**2
        f=np.array([l@np.sin(2*a),mob*w[1]*(l@np.sin(2*b))])
        ns=math.hypot(*f)
        k=rate/(4*(l@r))
        if ns: k=min(k,.00216/ns)
        new=(u+k*f)%1.
        if np.array_equal(u,new):
            skipped=i
            break
        u=new
        if i in [1,16,128,1024,8192,STEPS]: checkpoints[i]=values(u,n)
    checkpoints[STEPS]=values(u,n)
    for i in [1,16,128,1024,8192]:
        if skipped and skipped<=i: checkpoints[i]=checkpoints[STEPS]
    info=dict(label=name,start_degrees=[x,y],mode=mode,N=n,first_bitwise_stop=skipped,
              max_shift_deg=float(360*np.max(abs(u-start))), checkpoints=checkpoints)
    before,after=checkpoints[0],checkpoints[STEPS]
    print(name,*(f'{z:.11f}' for z in after['degrees']), 'shift %.4g'%info['max_shift_deg'],
         'grad %.3g -> %.3g'%(math.hypot(*before['gradient']),math.hypot(*after['gradient'])),
          'Hmin %.3g'%after['eigenvalues'][0], 'dU %.4g'%(after['U']-before['U']), 'stop',skipped)
    return info
if __name__=='__main__':
    data=[follow(*v) for v in prep()]
    obj=dict(python=platform.python_version(),numpy=np.__version__,frozen_steps=STEPS,rows=data)
    (ROOT/'fixed.json').write_text(json.dumps(obj,allow_nan=False,indent=2)+'\n',encoding='utf8',newline='\n')
