"""Independent finite certificate checks. No imports from the construction.
Encode each pair as a position of a 3x64x64 bit array. Each local component
may take ANY available central pairs. Collapse those possibilities into
rows of an exact cover problem, with unlimited copies of each type allowed.
"""
from itertools import product
from pathlib import Path
from collections import Counter
from math import isqrt
from json import loads

base = Path(__file__).parent
even = [(0,0,0),(0,1,1),(1,0,1),(1,1,0)]
odd = [(0,0,1),(0,1,0),(1,0,0),(1,1,1)]

def local(d,j):
    a,b,c = [7+2*k for k in d]
    x,y=j,j+1
    return [(a,x,x),(a+1,y,y),(0,x,y),(0,y,x),
            (x,0,x),(y,0,y),(y,b,x),(x,b+1,y),
            (x,x,0),(y,y,0),(x,y,c),(y,x,c+1)]

def central(active=None,choice=None):
    T = []
    for k,e in enumerate(even,1):
        T.extend([(k,k,k)] if active==e else [(0,k,k),(k,0,k),(k,k,0)])
    for a in range(3):
        for d in range(2):
            s,t=[j for j,e in enumerate(even,1) if e[a]==d]
            p,q,b,h = range(11+4*d,15+4*d)
            v,w,c,g = range(19+4*d,23+4*d)
            u = 5+d
            switched = active is not None and active[a]==d
            if not switched:
                U=[(u,0,v),(u,p,0),(t,p,v),(u,q,w),(s,q,v),(s,p,w)]
            elif active==even[t-1]:
                U=[(t,0,v),(t,p,0),(u,p,v),(u,q,w),(s,q,v),(s,p,w)]
            else:
                U=[(s,0,v),(s,p,0),(t,p,v),(s,q,w),(u,p,w),(u,q,v)]
            for i,(B,C) in enumerate([(b,c),(h,g)]):
                X,Y=7+2*d+i,u
                if switched and choice[a]==i: X,Y=Y,X
                U.extend([(X,0,C),(X,B,0),(Y,B,C)])
            T.extend(x[-a:]+x[:-a] for x in U)
    return T

def triple(x,y,z):
    return (1<<(64*x+y)) | (1<<(4096+64*y+z)) | (1<<(8192+64*z+x))

def mask(T):
    v=0
    for t in T:
        v |= triple(*t)
    assert v.bit_count()==3*len(T)
    return v

def entries(v):
    while v:
        x=v & -v
        yield x
        v-=x

def candidates(v):
    # Join the three binary projections directly.
    for bit in entries(v & ((1<<4096)-1)):
        x,y=divmod(bit.bit_length()-1,64)
        for b in entries((v>>(4096+64*y))&((1<<64)-1)):
            z=b.bit_length()-1
            f=triple(x,y,z)
            if f&v==f: yield f

def search(primary,all_bits,rows):
    idx={bit:[] for bit in entries(primary)}
    for row in rows:
        for b in entries(row&primary):
            idx[b].append(row)
    def rec(rem):
        need=primary&rem
        if not need:
            yield rem
            return
        best=None
        for b in entries(need):
            options=[r for r in idx[b] if r&rem==r]
            if not options:return
            if best is None or len(options)<len(best):
                best=options
                if len(best)==1:break
        for r in best:
            yield from rec(rem^r)
    return rec(all_bits)

def unlimited():
    K=mask(central())
    assert K.bit_count()==252
    rows=list(candidates(K))
    print('Central candidate triangles',len(rows))
    for d in odd:
        G=mask(local(d,32))
        assert not G&K
        # The only triangles not touching an outside vertex belong to K.
        choices=[x for x in candidates(K|G) if x&G]
        costs=Counter(K^s for s in search(G,G|K,choices))
        assert costs[0]==1
        print(d,'possible nonempty central edge sets',len(costs)-1)
        rows.extend(x for x in costs if x)
    assert list(search(K,K,rows))==[0]
    print('Unique even allowing unboundedly many groups of each type')

def witness(types,bits,starts=(32,34,36)):
    e=tuple(d[i] for i,d in enumerate(types))
    selected=(bits[0],1-bits[1],bits[2])
    old=central()
    new=central(e,selected)
    h=tuple(j+b for j,b in zip(starts,bits))
    old.append(h)
    for j,d in enumerate(types):
        u=starts[j]
        G=local(d,u)
        old.extend(G)
        a=h[j]
        p=7+2*e[j]+selected[j]
        if j==0:
            move=[(a,a,0),(a,0,a),(p,a,a)]
            put=[(a,a,a),(p,0,a),(p,a,0)]
        elif j==1:
            b=u+1-bits[j]
            move=[(a,a,0),(0,a,b),(a,p,b)]
            put=[(a,a,b),(0,p,b),(a,p,0)]
        else:
            b=u+1-bits[j]
            move=[(a,0,a),(0,b,a),(a,b,p)]
            put=[(a,b,a),(a,0,p),(0,b,p)]
        for t in move:G.remove(t)
        new+=G+put
    x,y,z=h
    new.extend([(0,y,z),(x,0,z),(x,y,0)])
    assert h not in new
    if starts==(32,34,36):
        assert mask(old)==mask(new)
    return old,new

def tables():
    M=[[int(x,27) for x in line] for line in (base/'CORE27.txt').read_text().splitlines()]
    assert len(M)==27 and all(sorted(line)==list(range(27)) for line in [*M,*zip(*M)])
    assert all(M[x][y]==z for x,y,z in central())
    raw=(base/'CORE32.txt').read_text().splitlines()
    K=[[int(x,32) for x in line] for line in raw]
    Q=loads((base/'templates.json').read_text())
    assert Q[0]==K and len(Q)==4
    for M in Q:
        assert len(M)==32
        for line in [*M,*zip(*M)]:assert sorted(line)==list(range(32))
    for x,y,z in central():assert K[x][y]==z
    for i,d in enumerate(odd*4):
        for x,y,z in local(d,32+2*i):
            if x<32:assert Q[1][y-32][z-32]==x
            if y<32:assert Q[2][z-32][x-32]==y
            if z<32:assert Q[3][x-32][y-32]==z
    print('Both central squares and three batch templates match the specified triples')

def all_orders():
    def F(x):
        a,b,c,d,e=x
        return b,a^b,d,e,c^d
    X=list(product([0,1],repeat=5))
    assert len(set(map(F,X)))==32
    assert len({tuple(i^j for i,j in zip(x,F(x))) for x in X})==32
    for n in range(2901,2965):
        q=54+(n-32-54)%64
        m=(n-q)//32
        assert 54<=q<=117 and m%2 and m>=87 and q-32<m
        assert m*(m-1)*1024-32*m*(q-32)==(n-q)*(n-2*q)
    print('64 residue classes and two binary linear permutations checked')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions are required')
    tables()
    unlimited()
    count=0
    for types in product(odd,repeat=3):
        if tuple(d[i] for i,d in enumerate(types)) in even:
            for bits in product([0,1],repeat=3):
                witness(types,bits)
                count+=1
    print(count,'distinct local deletion cases: all pair sets identical before and after')
    all_orders()
    n=9216
    assert (n-32)*(n-64) > n*n-isqrt(n**3)
    print('OK')
