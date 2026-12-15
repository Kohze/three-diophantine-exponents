"""Exact endpoint tests including the cap K and the short alternating steps."""
from fractions import Fraction as Q

def test(g):
    g=Q(g)
    K=2/(2-g) if g<2 else None
    t0=K if K else g*g+1
    x=[Q(1),t0-1,t0-1,(g-1)*t0+1]
    initial=x[:]
    ranks=[]
    ratios=[]
    peaks=[]
    def up(j,end):
        if end==x[j]:
            return
        assert end>x[j]
        if ranks and ranks[-1]<j:
            assert x[ranks[-1]]==x[j]
        x[j]=end
        assert x==sorted(x)
        ranks.append(j)
        ratios.append(sum(x[2:])/sum(x[:2]))
        peaks.append(sum(x)/x[0])
    def top(goal):
        up(2,x[3])
        up(3,goal)
    p,d,_,z=x
    assert z>=d
    top((g-1)*g*t0+d)
    up(0,d)
    up(1,z)
    blocks=1
    sub=0
    assert sum(x[:2])/x[0]==g*t0/(t0-1)
    while sum(x[:2])/x[0] != t0:
        p,d,_,z=x
        t=(p+d)/p
        assert t>=2 and x[2]==d and d<z
        L=(g-1)*t+2
        H=g*t+(t-2)/(g-1)
        v=min(t0,H)
        assert L<=v<=H and v>t
        goal=p*(v-1)
        top((g-1)*p*v+p)
        up(1,z)
        if goal>z:
            slack=g*g*(p+z)-sum(x[2:])
            assert slack>0
            n=1+int((goal-z)//slack)
            for i in range(1,n+1):
                y=z+(goal-z)*i/n
                up(2,y)
                up(1,y)
            sub=max(sub,n)
        blocks+=1
        assert blocks<1000
    assert ranks[-1]<ranks[0] and x[ranks[-1]]==x[ranks[0]]
    assert x==[x[0]*y for y in initial] and x[0]>1
    assert (min(ratios),max(ratios))==(g,g*g)
    assert max(peaks)==(1+g*g)*t0
    print(f"g={g}, t={t0}, {blocks} blocks, {len(ranks)} legs, longest subdivision {sub}")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for g in (Q(101,100),Q(6,5),Q(4,3),Q(3,2),Q(7,4),Q(19,10),Q(199,100),2,Q(9,4),3):
        test(g)
    print("All small-quotient cycles passed.")
