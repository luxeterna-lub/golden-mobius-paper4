"""Rebuild the user library and check every named public theorem and lemma."""
from pathlib import Path
import re,subprocess as sp,json,hashlib
def require(cond,msg):
    if not cond: raise RuntimeError(msg)
def run(*args):
    p=sp.run(args,stdout=sp.PIPE,stderr=sp.STDOUT,encoding="utf-8",errors="replace")
    if p.returncode:
        print(p.stdout)
        raise RuntimeError(args)
    return p.stdout
def enumerate_theorems():
    names=[]
    for p in sorted([*Path("GoldenMobius").rglob("*.lean"),Path("GoldenMobius.lean"),Path("Bridge.lean")], key=lambda p:tuple(s.lower() for s in p.parts)):
        src=p.read_text(encoding="utf-8")
        require(not re.search(r"\b(sorryAx|sorry|admit|native_decide|ofReduceBool|trustCompiler|axiom|unsafe|implemented_by|extern)\b",src),str(p))
        ns=[]
        for line in src.splitlines():
            if line.startswith("namespace "): ns.append(line.split()[1])
            if line.startswith("end "): require(ns.pop()==line.split()[1],p)
            m=re.match(r"^(?:theorem|lemma)\s+(\S+)",line)
            if m:names.append(".".join([*ns,m.group(1)]))
            elif re.search(r"\b(theorem|lemma)\s+",line) and not line.startswith(("private ","--","/","No ")):
                raise RuntimeError((p,line))
        require(not ns,p)
    require(len(names)==len(set(names))==205,'theorem enumeration')
    return names
def main():
    names=enumerate_theorems()
    src="import GoldenMobius\nimport Bridge\n"+"".join("#print axioms "+x+"\n" for x in names)
    require(Path("Audit.lean").read_bytes()==src.encode("utf8"),"audit declaration list")
    rev="fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
    require(json.loads(Path("lake-manifest.json").read_text())['packages'][0]['rev']==rev,'manifest')
    print('public declarations',len(names),flush=True)
    print(run("lean","--version").strip(),flush=True)
    out=run("lake","build")
    print(out.splitlines()[-1],flush=True)
    require("Build completed successfully" in out and "warning:" not in out.lower(), "build log")
    require('4.36.0' in run('lake','env','lean','--version'),'toolchain')
    require(run("git","-C",".lake/packages/mathlib","rev-parse","HEAD").strip()==rev,'revision')
    a=run("lake","env","lean","Audit.lean")
    rows=a.splitlines()
    require(len(rows)==len(names),('lines',len(rows),len(names),rows[:3]))
    allowed={'propext','Classical.choice','Quot.sound'}
    for name,row in zip(names,rows):
        m=re.fullmatch("'"+re.escape(name)+r"' depends on axioms: \[(.*)\]",row)
        if not m: require(row=="'"+name+"' does not depend on any axioms",row)
        else:require(set(m[1].split(', '))<=allowed,row)
    expected = Path("axioms.log").read_bytes()
    require(hashlib.sha256(expected).hexdigest()=="c0cba6f02ed8e8d0c383ad9012377ef107331ea902b6992e88a28e1aa990d589","baseline")
    require(a.encode("utf8")==expected,"axiom output differs from frozen record")
    print('AXIOMS PASS',len(names),flush=True)
if __name__=='__main__':main()