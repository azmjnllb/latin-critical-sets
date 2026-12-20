from pathlib import Path
import sys, json
root=Path(__file__).resolve().parent
src=root.parent/'Latin-Phase-III'
sys.path.insert(0,str(src))
from verify import odd,core,block
import templates

def save(path,rows):
    (root/path).write_text('\n'.join(' '.join(map(str,r)) for r in rows),encoding='ascii')

def tiles(h):
    out=[]
    def emit(v,ts):
        out.append([x*4096+y*64+z for x,y,z in ts])
    rng=range(h)
    order=[sorted(rng,key=lambda i:odd[(i//2)%4][a]) for a in range(3)]
    def F(i):
        bits=[i>>j&1 for j in reversed(range(4 if h==16 else 5))]
        a,b,c,d,*e=bits
        seq=[b,a^b,d,e[0],c^d] if e else [b,a^b,d,c^d]
        return int(''.join(map(str,seq)),2)
    bulk=[(order[0][x],order[1][y],order[2][x^y]) for x in rng for y in rng]
    trans=[(order[0][x],order[1][F(x)],order[2][x^F(x)]) for x in rng]
    emit(0,bulk)
    emit(1,[t for t in bulk if t not in trans]+[v for x,y,z in trans for v in [(h,y,z),(x,h,z),(x,y,h)]])
    if h==32:
        tables=json.loads((src/'templates.json').read_text())[1:]
    else:
        templates.H=h
        tables=[]
        for a in range(3):
            entries=[(t[(a+1)%3]-32,t[(a+2)%3]-32,t[a]) for i,d in enumerate(odd*2)
             for t in block(d,32+2*i) if t[a]<32]
            tables.append(templates.complete(entries))
    A,B,C=tables
    emit(h, [v for x in rng for y in rng for v in [(h+A[x][y],x,y),(y,h+B[x][y],x),(x,y,h+C[x][y])]])
    return out

save('tiles.txt',tiles(32)+tiles(16))
def centers():
    for n in [32,27]+list(range(54,118)):
        templates.H=n
        if n in [27,32]:
            t=[[int(x,n) for x in r] for r in (src/f'CORE{n}.txt').read_text().splitlines()]
        else:t=templates.complete(core())
        templates.check(t,core())
        yield [v for r in t for v in r]
save('centers.txt',centers())
