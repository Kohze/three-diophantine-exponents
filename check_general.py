"""Exact rational tests of the witnesses in Section 3, using only Python."""
from bisect import bisect_right
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O so that the checks are enabled.")

def construct(k,m,s,G):
    G=Q(G)
    r=k-2
    A=sum(G**j for j in range(r))+(G-2)*G**r
    L=G**s
    x=[L**(-j) for j in reversed(range(m))]
    bottom=[[v/sum(x) for v in x]]
    P=sum(bottom[0][:-1])
    for i in range(s):
        y=bottom[-1][:]
        y.pop(0 if i==0 else -1)
        bottom.append(y+[G**(i+1)-sum(y)])
    assert bottom[-1]==[L*v for v in bottom[0]]
    def D(i):
        j,h=divmod(i,s)
        return L**j*bottom[h][-1]
    def row(i):
        first=[D(i+j) for j in range(k-1)]
        last=A*G**i-sum(first)
        assert first[-1]<=last<=D(i+k-1)
        return bottom[i]+first+[last]
    X=row(0)
    legs=[]
    def up(j,end):
        while X[j]<end:
            j=bisect_right(X,X[j])-1
            X[j]=min(end,X[j+1]) if j+1<len(X) else end
            legs.append((j,X[j]))
    for i in range(s):
        target=row(i+1)
        up(m,target[-1])
        up(m+k-2,target[-2])
        up(0 if i==0 else m-1,target[m-1])
        assert X==target
    return row(0),legs,L,(A,A*G,(1+A*G)/P)

def measure(m,row,legs,L):
    X=row[:]
    assert min(X)>0 and X==sorted(X)
    ratios=[]
    adjacent=[]
    prev=legs[-1][0]
    for j,end in legs:
        if j>prev:
            assert X[prev]==X[j], "upward motion without a tie"
        assert end>X[j]
        X[j]=end
        assert X==sorted(X), "unordered row"
        ratios.append(sum(X[m:])/sum(X[:m]))
        adjacent.append(sum(X)/sum(X[:m-1]))
        prev=j
    assert X==[v*L for v in row], "wrong period scaling"
    return min(ratios),max(ratios),max(adjacent)

if __name__=="__main__":
    count=steps=0
    for k,m,s,G in product(range(2,9),range(2,8),(1,2,3,7),(Q(64),Q(129,2),Q(10007))):
        x,legs,L,target=construct(k,m,s,G)
        actual=measure(m,x,legs,L)
        assert actual==target
        A,b,W=actual
        assert b/64*(G-8)**s <= W <= 64*b*(G+8)**s
        count+=1
        steps+=len(legs)
    print("All",count,"periods passed at k = 2..8 and m = 2..7.")
    print("Spacings 1, 2, 3, 7. G = 64, 129/2, 10007.")
    print("Checked",steps,"individual legs, scaling, and all three extrema.")
    for cut in (0,-1):
        try:
            measure(m,x,legs[1:] if cut==0 else legs[:-1],L)
        except AssertionError:
            continue
        raise AssertionError("deletion escaped detection")
    print("Both deletion controls rejected.")
