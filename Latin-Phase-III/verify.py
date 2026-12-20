"""Finite parts of the Latin critical set construction. Python 3.10+, stdlib."""
from itertools import product, combinations
from collections import defaultdict

axes = range(3)
bits = range(2)
even = [x for x in product(bits, repeat=3) if sum(x)%2 == 0]
odd = [x for x in product(bits, repeat=3) if sum(x)%2 == 1]

def edges(t):
    return frozenset((i,t[i],j,t[j]) for i,j in combinations(axes,2))

def shadow(ts):
    return frozenset().union(*(edges(t) for t in ts))

def triangles(E):
    ns = defaultdict(set)
    for i,x,j,y in E:
        if j == 2:
            ns[i,x].add(y)
    return {(x,y,z) for i,x,j,y in E if j==1 for z in ns[0,x]&ns[1,y]}

def solutions(E):
    idx = {e:[] for e in E}
    for t in triangles(E):
        f = edges(t)
        for e in f:
            idx[e].append((t,f))
    def go(S):
        if not S:
            yield frozenset()
            return
        best = None
        for e in S:
            opts = [u for u in idx[e] if u[1]<=S]
            if not opts:
                return
            if best is None or len(opts)<len(best):
                best = opts
                if len(opts)==1:
                    break
        for t,f in best:
            for l in go(S-f):
                yield l|{t}
    return go(E)

def port(a,v):
    t = [0]*3
    t[a] = v
    return edges(t)-edges((0,0,0))

def rotate(t,a):
    return t[-a:]+t[:-a]

def root(x):
    return [tuple(0 if i==a else x for i in axes) for a in axes]

def merge(u,s,t,b,c):
    p,q = b
    v,w = c
    return [(u,0,v),(u,p,0),(t,p,v),(u,q,w),(s,q,v),(s,p,w)]

def split(u,l,b,c):
    return [t for i in bits for t in [(l[i],0,c[i]),(l[i],b[i],0),(u,b[i],c[i])]]

def leaf(d,i):
    return 7+2*d+i

def core():
    K = []
    for x in range(1,5):
        K += root(x)
    for a,d in product(axes,bits):
        s,t = [i+1 for i,e in enumerate(even) if e[a]==d]
        u = 5+d
        b,c = [11+4*d+i for i in range(4)], [19+4*d+i for i in range(4)]
        L = merge(u,s,t,b[:2],c[:2])+split(u,[leaf(d,i) for i in bits],b[2:],c[2:])
        K += [rotate(t,a) for t in L]
    assert len(K)==84 and len(shadow(K))==252
    return K

def block(d,r):
    A,B,C = [[leaf(x,i) for i in bits] for x in d]
    return [t for i,j in product(bits,repeat=2) for t in
            [(A[i] if i==j else 0,r+i,r+j),
             (r+j,B[i] if i!=j else 0,r+i),
             (r+i,r+j,C[i] if i!=j else 0)]]

def test_local():
    for orig,In,Out in [(merge(3,1,2,[1,2],[1,2]),[1,2],[3]),
                        (split(3,[1,2],[1,2],[1,2]),[3],[1,2])]:
        E = shadow(orig)
        for state in product(bits,repeat=3):
            F = set(E)
            for v,b in zip(In,state):
                if b: F |= port(0,v)
            for v,b in zip(Out,state[len(In):]):
                if b: F -= port(0,v)
            sols = list(solutions(F))
            assert bool(sols)==(sum(state[:len(In)])==sum(state[len(In):]))
            if not any(state): assert sols==[frozenset(orig)]
    for d in odd:
        G = block(d,27)
        E = shadow(G)
        assert len(E)==36 and list(solutions(E))==[frozenset(G)]
        for labels in product(bits,repeat=3):
            ring = frozenset().union(*(port(a,leaf(d[a],labels[a])) for a in axes))
            for f in combinations(ring,3):
                assert next(solutions(E|set(f)),None) is None
        for a,i in product(axes,bits):
            used = [t for t in G if t[a]==27+i and 0 in t]
            assert len(used)==2
            lost = port(a,27+i)
            label = leaf(d[a],i^(a==1))
            assert next(solutions((E-lost)|port(a,label)),None)
    print('Local checks passed')

def global_test():
    K = core()
    E = shadow(K)
    leafedges = frozenset().union(*(port(a,v) for a in axes for v in range(7,11)))
    valid = set()
    # Enumerate every core decomposition allowing any subset of the 24 terminal edges unused.
    def go(S):
        if S<=leafedges:
            yield S
            return
        best = None
        for e in S-leafedges:
            opts = [f for f in idx[e] if f<=S]
            if not opts: return
            if best is None or len(opts)<len(best):
                best = opts
                if len(best)==1: break
        for f in best:
            yield from go(S-f)
    idx = defaultdict(list)
    for t in triangles(E):
        for e in edges(t): idx[e].append(edges(t))
    patterns = list(go(E))
    for e,v in product(even,product(bits,repeat=3)):
        valid.add(frozenset().union(*(port(a,leaf(e[a],v[a])) for a in axes)))
    assert set(patterns)==valid|{frozenset()} and patterns.count(frozenset())==1
    print('Core decompositions:',len(patterns),'terminal patterns:',len(set(patterns)))
    for copies in [1,2]:
        T = K+[t for i,d in enumerate(odd*copies) for t in block(d,27+2*i)]
        S = shadow(T)
        assert len(S)==3*len(T)
        assert list(solutions(S))==[frozenset(T)]
        print('Unique for',4*copies,'blocks with core')
    for e in even:
        D = [next(d for d in odd if d[a]==e[a]) for a in axes]
        T = K+[t for i,d in enumerate(D) for t in block(d,27+2*i)]
        for I in product(bits,repeat=3):
            h = tuple(27+2*a+I[a] for a in axes)
            S = shadow(T+[h])
            assert len(S)==3*(len(T)+1)
            outer = [tuple(h[j] if j!=a else 0 for j in axes) for a in axes]
            assert shadow(outer)<=S
            assert next(solutions(S-shadow(outer)),None) is not None
    print('All 32 external switch tests passed')

if __name__ == '__main__':
    assert __debug__
    test_local()
    global_test()
