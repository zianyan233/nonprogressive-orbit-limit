"""Exact finite sanity checks; the convergence and all-time claims are proved in the paper.
Python 3.10+ standard library only. No external files, network, or randomness.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json

if not __debug__:
    raise SystemExit("Optimized Python is not accepted for the KMRR checks.")

def require(condition, what):
    if not condition:
        raise ValueError(what)

def words(n):
    return map(''.join, product('01', repeat=n))

def W(m):
    return ''.join(words(m))

def blocks(H, m, k):
    return [(j*H - m, j*H + (j+1)*m) for j in range(1,k+1)]

def geometry():
    simple=0
    for i in range(1,401):
        h=10**i
        b=blocks(h,i,3)
        require(b[0][0]>0 and [r-l for l,r in b]==[3*i,4*i,5*i], "failed: b[0][0]>0 and [r-l for l,r in b]==[3*i,4*i,5*i]")
        require(all(b[j][1]<b[j+1][0] for j in range(2)), "failed: all(b[j][1]<b[j+1][0] for j in range(2))")
        require(b[-1][1]<10*h-(i+1), "failed: b[-1][1]<10*h-(i+1)")
        for j,(l,r) in enumerate(b,1):
            require(l==j*h-i and j*(h+i-1)+i<r, "failed: l==j*h-i and j*(h+i-1)+i<r")
        simple+=1
    return dict(simple_stages=simple)

def normal_and_blocks():
    # For complete W_m, all interior offsets; arbitrary exterior bits can affect only bad offsets.
    cert=offsets=0
    for m in range(1,11):
        all_words=list(words(m))
        for d in range((m-1)//2+1):
            width=2*d+1
            for i in range(d,m-d):
                c=Counter(w[i-d:i+d+1] for w in all_words)
                require(len(c)==2**width and set(c.values())=={2**(m-width)}, "failed: len(c)==2**width and set(c.values())=={2**(m-width)}")
                cert+=len(c); offsets+=1
    # Exact symbolic joint-cylinder equality including coordinate zero; only edited sites stored.
    b=''.join(W(m)*m for m in range(1,11))
    def base(t):
        if t < 0: return '0'
        # No sampled unedited b(t) is outside our computed prefix.
        require(t<len(b), "failed: t<len(b)")
        return b[t]
    edits={}
    last=72
    for m in range(1,last+1):
        h=10**m
        for j,(l,r) in enumerate(blocks(h,m,3),1):
            for t in range(l,r):
                require(t not in edits, "failed: t not in edits")
                edits[t]=base(t-h) if j==1 else str(j-2)
    def bit(t):
        return edits[t] if t in edits else base(t)
    centers=positions=0
    for m in range(1,last+1):
        h=10**m
        for i in range(m):
            n=h+i
            for s in range(-m,m+1):
                got=tuple(bit(j*n+s) for j in range(4))
                # zeroth coordinate is the final point, including edits from other stages.
                require(got==(bit(s),base(i+s),'0','1'), "failed: got==(bit(s),base(i+s),'0','1')")
                positions+=1
            centers+=1
    require(len(edits)==6*last*(last+1), "failed: len(edits)==6*last*(last+1)")
    return dict(complete_word_cylinder_counts=cert, interior_offsets=offsets,
                edited_sites_reserved=len(edits), staged_joint_centers=centers,
                four_coordinate_offset_comparisons=positions)

def gate_masses():
    """Integrate on exactly the inspected fair-bit sites of x1.
    x2 and x3 are fixed. Test every possible value of the a-window at r.
    For two-bit windows the patterns of overlap are r=0, 1, and >=2.
    Additional larger displacements exercise the sparse-coordinate code.
    """
    gates={
        'original': (('0',), ('0',), ('1',)),
        'pairwise_disjoint': (('01','10'), ('00',), ('11',))
    }
    def test(read,offset,patterns):
        return any(all(read(offset+j)==v for j,v in enumerate(pattern))
                   for pattern in patterns)
    result={}
    for name,(U,V,Wset) in gates.items():
        width=lambda A:max(map(len,A))
        if name=='pairwise_disjoint':
            require(all(sum(test(w.__getitem__,0,A) for A in (U,V,Wset))==1
                        for w in words(2)),'the two-bit gates must partition the alphabet')
        masses=set()
        trials=0
        atoms=0
        for r in (0,1,2,3,7,29,997):
            observed=sorted(set(range(width(U)))|set(range(r,r+width(V))))
            for a_window in words(width(U)):
                counts=[0,0,0]
                total=0
                for fair_bits in words(len(observed)):
                    x1=dict(zip(observed,fair_bits)).__getitem__
                    x2=lambda s:'0'
                    x3=lambda s:'1'
                    B=test(x1,0,U) and test(x2,0,V) and test(x3,0,Wset)
                    pre_C=(test(a_window.__getitem__,0,U) and test(x1,r,V)
                           and test(x2,r,Wset))
                    counts[0]+=int(B)
                    counts[1]+=int(pre_C)
                    counts[2]+=int(B and pre_C)
                    total+=1
                require(total==2**len(observed),'missing assignment')
                masses.add(tuple(F(k,total) for k in counts))
                trials+=1
                atoms+=total
        require(len(masses)==1,'unexpected shift or zeroth-coordinate dependence')
        measured=masses.pop()
        require(measured==(F(1,2),F(0),F(0)),'wrong gate law')
        # Report what was counted, not the expected constants.
        result[name]=dict(zip(('B','preimage_C','intersection'),map(str,measured)))
        result[name].update(shift_window_trials=trials,fair_bit_assignments=atoms)
    return result

if __name__=='__main__':
    print(json.dumps(dict(geometry=geometry(),joint=normal_and_blocks(),
                          returns=gate_masses(),status='PASS'),sort_keys=True,indent=2))
