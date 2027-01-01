"""Independent check using fractions. No external dependencies."""
from fractions import Fraction as Q
from itertools import combinations
import sys

def pieces(speeds,n):
    # Closed intervals. Retain isolated points.
    intervals = [(Q(0),Q(1))]
    for w in speeds:
        nxt=[]
        for a,b in intervals:
            for k in range(int(w*a),int(w*b)+1):
                l=max(a,Q(n*k+1,n*w))
                r=min(b,Q(n*k+n-1,n*w))
                if l<=r:
                    nxt.append((l,r))
        intervals=nxt
    return intervals

def restored(V,x):
    W=[v for v in V if v!=x]
    n=len(V)+1
    strong=pieces(W,n-1)
    weak=pieces(W,n)
    full=pieces(V,n)
    for a,b in weak:
        if any(a<=s<=b for s,_ in strong) and any(a<=t<=b for t,_ in full):
            return True
    return False

if __name__=='__main__':
    if sys.argv[1]=='verify':
        depth=int(sys.argv[2])
        for line in sys.stdin:
            tag,*vs=line.strip().split()
            V=list(map(int,vs))
            assert all(not restored(V,x) for x in V[-depth:]),V
            assert bool(pieces(V,len(V)+1)) == (tag=='obstruction')
            print(tag,*V)
    else:
        h=int(sys.argv[1])
        depth=int(sys.argv[2])
        for m in range(2,h+1):
            for V in combinations(range(1,h+1),m):
                if not any(restored(V,x) for x in V[-depth:]):
                    print('obstruction' if pieces(V,len(V)+1) else 'LRC-FAIL',*V)
