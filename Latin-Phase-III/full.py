"""Explicit Latin square and verification of every entry, using NumPy."""
import json
from pathlib import Path
from math import isqrt
import numpy as np
from templates import H,check,spokes
from verify import core,axes,odd,block

def load():
    T=json.loads(Path(__file__).with_name('templates.json').read_text())
    assert len(T)==4
    for a,p in zip(T,[core()]+[spokes(k) for k in axes]):
        check(a,p)
    return np.array(T,dtype=np.int32)

def build(m=287):
    assert m>0 and m%2==1
    N=H*(1+m)
    L=np.full((N,N),-1,dtype=np.int32)
    K,A,B,C=load()
    L[:H,:H]=K
    # local vertex i=2*(4*t+d)+b, d indexes the four odd bit triples
    ids=np.arange(H)
    ranks=[]
    for a in axes:
        order=sorted(range(H),key=lambda i:odd[(i//2)%4][a])
        ranks.append(np.argsort(order))
    x,y=ranks[0][:,None],ranks[1][None,:]
    half=H//2
    sym=np.argsort(ranks[2])[((x//half)^(y//half))*half+(x+y)%half]
    inv2=(m+1)//2
    for g in range(m):
        offset=H*(g+1)
        s=slice(offset,offset+H)
        L[s,s]=C
        L[A,offset+ids[:,None]]=offset+ids[None,:]
        L[offset+ids[None,:],B]=offset+ids[:,None]
        for j in range(m):
            if j!=g:
                h=(g+j)*inv2%m
                assert h!=g and h!=j
                L[s,H*(j+1):H*(j+2)]=H*(h+1)+sym
    return L

def check_all(m=287):
    L=build(m)
    n=len(L)
    target=np.arange(n)
    for M in [L,L.T]:
        for i in range(0,n,64):
            assert np.all(np.sort(M[i:i+64],axis=1)==target)
    print('Verified all rows and columns of order',n)
    assert all(L[x,y]==z for x,y,z in core())
    for g in range(m):
        for k,d in enumerate(odd*4):
            assert all(L[x,y]==z for x,y,z in block(d,H*(g+1)+2*k))
    print('Verified',84+12*16*m,'blank entries')
    labels=np.array(odd)[(np.arange(n)%H//2)%4]
    count=0
    for g in range(1,m+1):
        I=slice(g*H,(g+1)*H)
        J=np.flatnonzero((target>=H)&(target//H!=g))
        z=L[I][:,J]
        assert np.all((z>=H)&(z//H!=g)&(z//H!=J//H))
        assert np.all((labels[I,0,None]^labels[J,1]^labels[z,2])==0)
        count+=z.size
    assert count==(n-H)*(n-2*H)
    print('Essential clues',count,'of',n*n,'deficit <=',n*n-count)
    print('Conjecture 1 integer bound',n*n-isqrt(n**3-1)-1)
    if m>=287:
        assert (n*n-count)**2<n**3

if __name__=='__main__':
    assert __debug__
    check_all()
