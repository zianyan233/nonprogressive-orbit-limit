"""Independent finite KMRR (4.1) witness audit. Python 3 standard library.

No imports from the candidate. Finite tests, not proofs of any limiting claim.
"""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
import sys

if not __debug__:
    raise SystemExit("Optimized Python is not accepted for this witness audit.")


def check(condition, why):
    if not condition:
        raise ValueError(why)


@lru_cache(maxsize=500000)
def bit(t):
    """Random access to b at t, with no explicit concatenation."""
    if t < 0:
        return 0
    q = 1
    while t >= q*q*(1 << q):
        t -= q*q*(1 << q)
        q += 1
    rank, offset = divmod(t, q)
    return (rank >> (q - 1 - offset)) & 1


def check_source():
    # q-bit integer extraction vs lexicographic tuples, including repetition seams.
    start = 0
    whole = exact = 0
    for q in range(1, 10):
        for rep in range(q):
            pos = start + rep*q*2**q
            for word in product((0, 1), repeat=q):
                check(tuple(bit(pos+j) for j in range(q)) == word, "b rank or repetition error")
                pos += q
                whole += 1
        # All prescribed subsets, not just contiguous blocks, in one copy of W_q.
        for mask in range(1 << q):
            offs = [j for j in range(q) if mask & 1 << j]
            counts = Counter(tuple(bit(start+q*rank+j) for j in offs) for rank in range(1 << q))
            check(len(counts) == 2**len(offs), "missing pattern")
            check(set(counts.values()) == {2**(q-len(offs))}, "nonuniform atoms")
            exact += len(counts)
        start += q*q*2**q
    return {"whole_q_words": whole, "subset_atoms": exact}


def windows(N=86):
    # Locate each edited site by predecessor search in the ordered interval starts.
    # No bitmap, no candidate helpers. For all queried sites no future stage can matter.
    pads = [(j*10**m - m, j*(10**m+m)+m, j, 10**m) for m in range(1, N+1) for j in (1, 2, 3)]
    starts = [p[0] for p in pads]
    check(starts[0] > 0, "nonpositive edit")
    check(all(p[1] < q[0] for p, q in zip(pads, pads[1:])), "overlap")
    check(pads[-1][1] < 10**(N+1)-N-1, "future contamination")
    check(sum(b-a for a,b,j,h in pads) == 6*N*(N+1), "reserved length")

    def painted(t):
        check(t < 10**(N+1)-N-1, "future stage needed")
        idx = bisect_right(starts,t) - 1
        if idx < 0 or t >= pads[idx][1]:
            return bit(t)
        _, _, j, H = pads[idx]
        return bit(t-H) if j == 1 else j-2

    # Exercise zeroth coordinate with actual edits, not just a prefix identical to b.
    check(any(painted(s) != bit(s) for s in range(N+1)), "zeroth-coordinate test is vacuous")
    points = offsets = 0
    for m in range(1, N+1):
        h = 10**m
        times = set(range(h,h+m))
        check(len(times & {n+1 for n in times}) == m-1, "overlap count")
        Z = tuple(range(-m,m+1))
        first = bytes(painted(s) for s in Z)
        sample = Counter()
        model = Counter()
        for n in sorted(times):
            four = tuple(bytes(painted(j*n+s) for s in Z) for j in range(4))
            spec = (first,bytes(bit(n-h+s) for s in Z),bytes(len(Z)),b"\1"*len(Z))
            check(four == spec, "center-wise disagreement")
            sample[four] += 1
            model[spec] += 1
            points += 1
            offsets += len(Z)
        check(sample == model, "joint atom masses")
    return {"stages": N, "centers": points, "full_four_word_offsets": offsets}


def returns():
    # Represent every r>=0 by r=0,1,2. The two queried two-bit windows
    # coincide, overlap once, or are disjoint, respectively. The fixed
    # a-window at r is arbitrary; enumerate every two-bit value for it.
    words = tuple(product((0,1), repeat=2))
    zz,oo = (0,0), (1,1)
    gates = {
      "original": ({w for w in words if not w[0]}, {w for w in words if not w[0]}, {w for w in words if w[0]}),
      "pairwise_disjoint": ({w for w in words if w[0] != w[1]}, {zz}, {oo}),
    }
    result = {}
    for name, (u,v,w) in gates.items():
        if name == "pairwise_disjoint":
            check(not (u & v or u & w or v & w) and u|v|w == set(words), "partition")
        masses = set()
        for r in (0,1,2):
            for ar in words:
                total = hit = back = intersect = 0
                for bits in product((0,1), repeat=r+2):
                    original = bits[:2] in u and zz in v and oo in w
                    shifted = ar in u and bits[r:r+2] in v and zz in w
                    hit += original
                    back += shifted
                    intersect += original and shifted
                    total += 1
                masses.add((Fraction(hit,total), Fraction(back,total), Fraction(intersect,total)))
        check(masses == {(Fraction(1,2), Fraction(0), Fraction(0))}, "definition 3.1 gate masses")
        result[name] = dict(zip(["B","preimage_C","intersection"], map(str,next(iter(masses)))))
    return result


if __name__ == "__main__":
    check(len(sys.argv) == 1, "usage: witness.py")
    receipt = {"source":check_source(),"geometry":windows(),"returns":returns()}
    print(json.dumps(receipt,sort_keys=True,indent=2))
