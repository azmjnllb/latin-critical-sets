"""A smaller example using a 27-vertex center and batches of 16."""
from audit import base,central,local,odd
from math import isqrt

def make(n=6539):
    import numpy as np
    q,h=27,16
    m,rem=divmod(n-q,h)
    assert rem==0 and m%2==1 and m>q-h
    K=[[int(x,27) for x in line] for line in (base/'CORE27.txt').read_text().splitlines()]
    assert all(K[x][y]==z for x,y,z in central())
    L=np.full((n,n),-1,dtype=np.int32)
    L[:q,:q]=K
    # Color the same-batch pairs. For each prescribed nonzero matching,
    # assign the other three terminal colors by cyclic shifts.
    G=[t for i,d in enumerate(odd*2) for t in local(d,32+2*i)]
    T=[]
    for a in range(3):
        edges=[t[a:]+t[:a] for t in G if t[a]<32]
        M=np.full((h,h),-1,dtype=int)
        for k,x,y in edges:
            if not k: M[x-32,y-32]=0
        for k in range(7,11):
            pairs=[(x-32,y-32) for t,x,y in edges if t==k]
            for i,(x,y) in enumerate(pairs):
                for shift in range(4):
                    j=pairs[(i+shift)%4][1]
                    assert M[x,j]==-1
                    M[x,j]=7+(k-7+shift)%4
        for k in [1,2,3,4,5,6,11,12,13,14,15]:
            match={}
            def aug(x,seen):
                for y in range(h):
                    if M[x,y]<0 and y not in seen:
                        seen.add(y)
                        if y not in match or aug(match[y],seen):
                            match[y]=x
                            return True
                return False
            assert all(aug(x,set()) for x in range(h))
            for y,x in match.items():M[x,y]=k
        T.append(M)
    A,B,C=T
    ids=np.arange(h)
    order=np.array([sorted(range(h),key=lambda i:odd[(i//2)%4][a]) for a in range(3)])
    inv=np.argsort(order)
    table=order[2,inv[0,:,None]^inv[1,None,:]]
    # Act on each two-bit digit independently by (a,b) -> (b,a xor b).
    F=lambda x: (0,3,1,2)[x]
    fx=np.array([4*F(x//4)+F(x%4) for x in ids])
    assert len(set(fx))==len(set(fx^ids))==16
    for g in range(m):
        r=q+h*g
        L[r:r+h,r:r+h]=C
        L[A,r+ids[:,None]]=r+ids
        L[r+ids,B]=r+ids[:,None]
        for j in range(m):
            if j==g: continue
            c=q+h*j
            s=q+h*((g+j)*((m+1)//2)%m)
            L[r:r+h,c:c+h]=s+table
            delta=(j-g)%m
            if delta<=q-h:
                a=h+delta-1
                x,y,z=r+order[0],c+order[1,fx],s+order[2,fx^ids]
                assert np.all(L[x,y]==z)
                L[x,y],L[x,a],L[a,y]=a,z,z
    return L

if __name__=='__main__':
    import numpy as np
    if not __debug__:raise RuntimeError('assertions required')
    L=make()
    n=len(L)
    for M in (L,L.T):
        for i in range(0,n,64):
            assert np.all(np.sort(M[i:i+64],axis=1)==np.arange(n))
    assert all(L[x,y]==z for x,y,z in central())
    for i in range((n-27)//2):
        assert all(L[x][y]==z for x,y,z in local(odd[i%4],27+2*i))
    d=np.array(odd)
    count=0
    for r in range(27,n):
        c=np.flatnonzero(L[r,27:]>=27)+27
        z=L[r,c]
        a,b,e=(r-27)//16,(c-27)//16,(z-27)//16
        assert np.all((a!=b)&(a!=e)&(b!=e))
        bit=lambda x,j:d[((x-27)//2)%4,j]
        assert np.all(bit(r,0)^bit(c,1)^bit(z,2)==0)
        count+=len(c)
    assert count==(n-27)*(n-54) and (n*n-count)**2<n**3
    print(n,'Latin verified, essential lower bound',count,'integer conjecture bound',n*n-isqrt(n**3-1)-1)
