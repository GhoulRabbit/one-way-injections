"""Finite checks for One-way injections on Cantor space and the degrees of random reals.
Only the Python standard library is used. All probability comparisons are exact.
These checks do not establish statements about arbitrary oracles or random reals.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations
from math import prod

def flag_row(a, release):
    # Input is finite. For release None, implicit infinite zeros follow.
    bits=[v==0 for v in a]
    labels=[v for v in a if v]
    d0=bits.pop(0)
    if release is not None:
        bits.insert(release,d0)
    else:
        assert not d0 and labels.pop()==1
    stream=iter(labels)
    answer=tuple(0 if b else next(stream) for b in bits)
    assert next(stream,None) is None
    return answer

def back(y,t):
    # Invert by the coordinate inequalities of the paper, with a last
    # nonzero symbol of 1 in the missing-release case.
    L=len(y)+(t is None)
    ans=[]
    stream=iter([x for x in y if x]+([1] if t is None else []))
    for j in range(L):
        if j==0:
            z=t is not None and y[t]==0
        elif t is None or j<=t:
            z=y[j-1]==0
        else:
            z=y[j]==0
        ans.append(0 if z else next(stream))
    assert next(stream,None) is None
    return tuple(ans)

def rows():
    nfinite=nend=nwait=0
    for q,L in ((4,6),(8,4),(16,3)):
        alphabet=range(q)
        images=[set() for _ in range(L)]
        ends=set()
        prob=Counter()
        for a in product(alphabet,repeat=L):
            for t in range(L):
                y=flag_row(a,t)
                assert back(y,t)==a
                images[t].add(y)
                nfinite+=1
                if a[0]:
                    # Before release t, output depends on the indicator
                    # shift through position t, with labels never permuted.
                    labels=iter(v for v in a if v)
                    assert y[:t]==tuple(next(labels) if a[j] else 0 for j in range(1,t+1))
                    nwait+=1
            if a[0]:
                labels=iter(v for v in a if v)
                y=tuple(next(labels) if v else 0 for v in a[1:])
                prob[y]+=1
                if next(v for v in reversed(a) if v)==1:
                    w=flag_row(a,None)
                    assert back(w,None)==a
                    ends.add(w)
                    nend+=1
        assert all(len(c)==q**L for c in images)
        assert len(ends)==q**(L-1)
        assert len(prob)==q**(L-1) and set(prob.values())=={q-1}
    print("Released row inputs including release position:",nfinite)
    print("Unreleased finite-list inversions with sentinel:",nend)
    print("Prefix comparisons before release:",nwait)
    print("Conditional fair prefix law: exact counts on lengths 5, 3 and 2.")

def prediction():
    # A decision tree of depth 3. At every node choose abstain or predict
    # nonzero/zero using the earlier outcomes. Failure sets are disjoint.
    p=[F(1,4),F(1,8),F(1,4)]
    outcomes=list(product(range(2),repeat=3))
    mass={h:prod(p[j] if x else 1-p[j] for j,x in enumerate(h)) for h in outcomes}
    count=0
    for policy in product((-1,0,1),repeat=7):
        ok=F(0)
        hit=[F(0)]*3
        first=[F(0)]*3
        for h in outcomes:
            node=0
            tested=[]
            for j,v in enumerate(h):
                guess=policy[node]
                node=2*node+1+v
                if guess!=-1:
                    tested.append(j)
                    if guess!=v:
                        first[j]+=mass[h]
                        break
            else:
                ok+=mass[h]
                for j in tested:
                    hit[j]+=mass[h]
        assert ok+sum(first)==1
        assert all(first[j]>=p[j]*hit[j] for j in range(3))
        count+=1
    print("Adaptive three-test policies including abstention:",count)

def transcripts():
    # A finite family of universal-machine analogues. A program is a leaf
    # in one of two prefix-free domains, selected by oracle bit 0. It asks
    # another question depending on its own last bit.
    pcodes=['0','10','110','111']
    qcodes=['00','01','10','11']
    def simulate(bits,p):
        if p not in (qcodes if bits[0] else pcodes):
            return None
        k=1+int(p[-1])
        return (bits[0],k,bits[k])
    allcodes=sorted(set(pcodes+qcodes))
    n=0
    for times in product(range(6),repeat=3):
        def oracle(s):
            return tuple(int(t<5 and t<=s) for t in times)
        waits={}
        seen=set()
        for s in range(8):
            a=oracle(s)
            for row in list(waits):
                p,u=row
                if simulate(a,p)!=waits[row]:
                    del waits[row]
            for p in allcodes:
                if len(p)>s:
                    continue
                transcript=simulate(a,p)
                if transcript is None or (p,transcript) in seen:
                    continue
                waits[p,s]=transcript
                seen.add((p,transcript))
            programs=[p for p,s0 in waits]
            assert len(set(programs))==len(programs)
            assert sum(F(1,2**(2+len(p))) for p in programs)<=F(1,4)
            n+=1
        assert sorted(programs)==sorted(qcodes if oracle(8)[0] else pcodes)
    print("Prefix-free pending sets under increasing oracle approximations:",n)

def description_check():
    # Request for a single program that depends on a varying subset of
    # pending indicators. A new request follows each invalidation, if
    # necessary. We track the expected weight of all and surviving requests.
    probs=[F(1,8),F(1,16),F(1,32),F(1,32)]
    histories=list(product((0,1),repeat=4))
    mass={h:prod(p if bit else (1-p) for p,bit in zip(probs,h)) for h in histories}
    assert sum(mass.values())==1
    n=0
    for order in permutations(range(4)):
        for allowed in product((False,True),repeat=4):
            total=F(0)
            survivors=F(0)
            for h in histories:
                issued=0
                current=None
                for j in range(5):
                    approx=tuple(h[i] if i in order[:j] else 0 for i in range(4) if allowed[i])
                    if approx!=current:
                        issued+=1
                        current=approx
                total+=mass[h]*issued
                survivors+=mass[h]
            assert (1-sum(probs))*total<=survivors
            n+=1
    print("Repeated description checks (release order and query set):",n)

def joins():
    # Finite join-closed subfamilies of the Boolean algebra on three atoms.
    # Each is embedded by testing failure of inclusion in principal ideals.
    families=pairs=0
    for mask in range(1,256):
        L=[i for i in range(8) if mask>>i&1]
        if any(x|y not in L for x in L for y in L):
            continue
        P={x:{u for u in L if x&u!=x} for x in L}
        families+=1
        for x,y in product(L,repeat=2):
            assert (P[x]<=P[y])==(x&y==x)
            assert P[x|y]==P[x]|P[y]
            pairs+=1
    print("Finite join-semilattices:",families,"ordered pairs:",pairs)

if __name__=='__main__':
    rows()
    prediction()
    transcripts()
    description_check()
    joins()
    print("All finite checks passed. The infinite arguments are in the manuscript.")
