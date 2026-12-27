"""Independent arithmetic and slot checks. Python >=3.9, standard library only.
Run without -O. Finite checks complement the two Lean proofs, never replace them.
"""
from fractions import Fraction as Q
from math import ceil, factorial, lcm
if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")

def compose(a,b):
    return tuple(a[i] for i in b)

def power(a,k):
    u = tuple(range(len(a)))
    while k:
        if k & 1:
            u = compose(u,a)
        a,k = compose(a,a), k//2
    return u

def charts(s):
    g = (0,s,s-2,s-1,2,1,*range(3,s-2))
    h = (0,1,s,*range(2,s))
    # Independent forward coordinates in ReturnMaps.lean
    G = (0,5,4,*range(6,s+1),2,3,1)
    H = (0,1,*range(3,s+1),2)
    assert compose(g,G)==compose(h,H)==tuple(range(s+1))
    return g,h,G,H

def cycles(u):
    todo, result = set(range(len(u))), []
    while todo:
        i = j = min(todo)
        k = 0
        while j in todo:
            todo.remove(j)
            j = u[j]
            k += 1
        assert j == i
        result.append(k)
    return sorted(result)

def evaluate(n):
    assert n%3 == 0 and n>=15
    m,s = n//3-1,n-1
    v = 2*m*(m+1)
    b,T = v+m,2*v+m-3
    g,h,G,H = charts(s)
    u = compose(compose(power(g,b-1),h),compose(power(g,v-2),h))
    forward = compose(compose(H,power(G,v-2)),compose(H,power(G,b-1)))
    assert compose(forward,u)==tuple(range(n)) and u[0]==0
    lengths = cycles(u)
    R = lcm(*lengths)
    assert R <= Q(3,2)**s
    F,d = factorial(s),s*(s-2)-2
    base = n+(n+1)*F-3
    def raw(p,t):
        p,t = Q(p),Q(t)
        assert 0 <= p <= t and 4*p+6 <= (s-4)*t and d*t>2*s
        z = (t*((s-2)*F-2*(s-1))-2*F-4*p)/(d*t-2*s)
        # Check by removing the integer (s-1)! as in Almanac bound 34.
        assert z == factorial(s-1)+(2*factorial(s-1)-2*(s-1)-4*p/t)/(d-2*s/t)
        return z
    def step(p,t,r):
        p,t = Q(p),Q(t)
        M,Y = F-s*(s-1)-p*d, d*t-2*s
        delta = Q(1,r)
        gain = raw(p+Q(1,2),t-delta)-raw(p,t)
        assert gain == (4*delta*M-2*Y)/(Y*(Y-d*delta))
        assert 4*M > 2*F > r*Y*(Y+2) and gain > 1
    step(b+1,T+Q(1,2),2)
    step(b+Q(3,2),T,R)
    old = base + ceil(raw(b+1,T+Q(1,2)))
    prior = base + ceil(raw(b+Q(3,2),T))
    new = base + ceil(raw(b+2,T-Q(1,R)))
    assert old < prior < new
    if n==15:
        assert lengths == [1,4,10]
        z = raw(46,Q(3151,39))
        assert z == Q(1644792820025849,260987)
        fixed = base + ceil(z)
        assert fixed==1401154861315 and fixed-prior==399 and fixed-new==302
    return R,old,prior,new,new-prior

def collision_checks():
    g,h,_,_ = charts(14)
    Y = (*range(3,15),2,1,0)
    U = (1,*range(3,14),2,14,0)
    def chain(x):
        return "F"*(x-1)+"J"
    def effect(w):
        u = tuple(range(15))
        for c in w:
            u = compose(u,g)
            if c == 'J':
                u = compose(u,h)
        return u
    def rot(w,k,i):
        return w[i:k]+w[:i]+w[k:]
    def row(off,slot):
        assert 1<=off<=11 and 0<=slot<14
        return rot(rot(U,13,off-1),14,slot)
    A = chain(43)+chain(38)
    w = chain(32)+chain(38)+A*4+"F"*31
    assert len(w)==425 and compose(effect(w),Y)==rot(Y,14,4)
    K = chain(43)+chain(37)+A*4
    w = K*8
    assert len(K)==404 and w[181]==w[2991]=="F"
    V = effect(w[181:2991])
    assert V == (0,1,2,3,4,14,5,7,8,9,10,11,12,13,6)
    assert compose(V,row(6,0))==row(4,2)
    top = "F"*5+"J"+chain(44)+"F"*5
    assert compose(effect(top[:-1]),row(1,12))==row(11,0)
    print("S15 short, full and top collision identities verified on all 15 coordinates")

def ledger_checks():
    def D(z):
        return 78*sum(z)-3151*len(z)
    assert D([31])==-733 and D([45])==359
    assert D([44])==281 and D([44,39])==172
    A = (43,38)
    assert D(A)==16
    tiles = [(x,) for x in range(32,41)]
    tiles += [(x,y) for x in range(41,45) for y in range(32,40)
              if x==41 or y<=38]
    caps = {}
    for z in tiles:
        if z==A:
            continue
        k = 0 if z in [(40,),(41,39)] else 3 if len(z)==2 and z[1]==38 else 4
        for j in range(k+1):
            group = D(z+A*j)
            if z[0]==44:
                case = 'initial'
            elif z==(43,37) and j==4:
                case = 'K'
            else:
                case = 'other'
            caps[case] = max(caps.get(case,-10000),group)
    assert caps=={'initial':142,'K':2,'other':-14}
    assert 142+2*7+281==437
    print("S15 group maxima",caps)

if __name__=="__main__":
    assert 8*factorial(14)*2**14 > 3**14*14**8 and Q(3,2)*Q(15,14)**8<15
    collision_checks()
    ledger_checks()
    print("n R bound34=55 bound65 uniform gain_vs_65")
    for n in range(15,64,3):
        print(n,*evaluate(n))
    R,_,_,new,_ = evaluate(900)
    assert R == 1777350 and len(str(new))==2270
    print("n=900 order",R,"digits",len(str(new)))
