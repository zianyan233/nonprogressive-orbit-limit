"""Replay both independent finite checkers and their optimization fail-closed guards."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise SystemExit("Optimized Python is not accepted for the replay driver.")

root=Path(__file__).resolve().parent

def require(ok,reason):
    if not ok:
        raise RuntimeError(reason)

def invoke(script,flags=(),mode=None):
    e=dict(os.environ)
    e.pop('PYTHONOPTIMIZE',None)
    if mode is not None:
        e['PYTHONOPTIMIZE']=mode
    return subprocess.run([sys.executable,'-B',*flags,str(root/script)],env=e,cwd=root,
                          capture_output=True,timeout=45,check=False)

def replay():
    receipts={}
    comparison=[]
    for script,output in [('checks.py','results.json'),('witness.py','witness.json')]:
        normal=invoke(script)
        require(normal.returncode==0 and not normal.stderr,script+' failed or emitted a warning')
        require(normal.stdout==(root/output).read_bytes(),script+' output changed')
        parsed=json.loads(normal.stdout)
        gates={k:{f:v[f] for f in ('B','preimage_C','intersection')}
               for k,v in parsed['returns'].items()}
        require(set(gates)=={'original','pairwise_disjoint'},'wrong gate list')
        require(all(v=={'B':'1/2','preimage_C':'0','intersection':'0'}
                    for v in gates.values()),'gate identity mismatch')
        comparison.append(gates)
        rejected={}
        for name,flags,mode in [('-O',('-O',),None),('-OO',('-OO',),None),
                                ('PYTHONOPTIMIZE=1',(),'1')]:
            p=invoke(script,flags,mode)
            require(p.returncode==1 and not p.stdout and
                    b'Optimized Python is not accepted' in p.stderr,
                    script+' did not fail closed under '+name)
            rejected[name]={'exit':p.returncode,'stdout_bytes':len(p.stdout)}
        receipts[script]={'regular_exit':normal.returncode,
                          'stdout_sha256':hashlib.sha256(normal.stdout).hexdigest(),
                          'optimization_rejected':rejected}
    require(comparison[0]==comparison[1],'independent checkers disagree')
    return {'gate_laws':comparison[0],'receipts':receipts,'status':'PASS'}

if __name__=='__main__':
    print(json.dumps(replay(),sort_keys=True,indent=2))
