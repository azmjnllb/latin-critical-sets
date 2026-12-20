"""Random access to both completions. Coordinates and symbols are zero based."""
import argparse
from audit import base,loads,odd,witness,central,local

H=32
M=287
N=(M+1)*H
K,A,B,C=loads((base/'templates.json').read_text())
order=[sorted(range(H),key=lambda i:odd[(i//2)%4][a]) for a in range(3)]

def value(r,c):
    if not (0<=r<N and 0<=c<N):
        raise ValueError('coordinates must be in 0..9215')
    g,x=divmod(r,H)
    j,y=divmod(c,H)
    if g==j:
        return (K if g==0 else C)[x][y]
    if not g:
        return j*H+A[y].index(x)
    if not j:
        return g*H+next(i for i in range(H) if B[i][x]==y)
    k=1+(g+j-2)*((M+1)//2)%M
    u,v=order[0].index(x),order[1].index(y)
    return k*H+order[2][((u^v)&16)+(u+v)%16]

def holes():
    yield from central()
    for j in range(H,N,2):
        yield from local(odd[(j//2)%4],j)

def delta(r,c):
    h=(r,c,value(r,c))
    if min(r,c)<H or r//H==c//H:
        raise ValueError('choose a cell with row and column >=32 in different batches')
    types=tuple(odd[(x//2)%4] for x in h)
    old,new=witness(types,tuple(x%2 for x in h),tuple(x-x%2 for x in h))
    assert h in old and h not in new
    assert all(value(i,j)==k for i,j,k in old)
    for a,b in [(0,1),(1,2),(2,0)]:
        before={(x[a],x[b]) for x in old}
        after={(x[a],x[b]) for x in new}
        assert before==after and len(before)==len(old)==len(new)
    alt={(i,j):k for i,j,k in new}
    return sorted((i,j,k,alt[i,j]) for i,j,k in old if alt[i,j]!=k)

def test():
    T=set(holes())
    assert len(T)==55188 and all(value(i,j)==k for i,j,k in T)
    sizes=set()
    for x in range(32,64):
        for y in range(64,96):
            change=delta(x,y)
            assert [(i,j) for i,j,k,l in change if (i,j,k) not in T]==[(x,y)]
            sizes.add(len(change))
    print('All 1024 local coordinate pairs passed. Changed cell counts:',sorted(sizes))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('row',type=int,nargs='?',default=32)
    parser.add_argument('col',type=int,nargs='?',default=64)
    parser.add_argument('--test',action='store_true')
    args=parser.parse_args()
    if args.test:
        test()
    else:
        try:
            changes=delta(args.row,args.col)
        except ValueError as ex:
            parser.error(str(ex))
        print('row,column,old,new')
        for row in changes:
            print(*row,sep=',')
