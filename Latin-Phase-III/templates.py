"""Complete the two finite 32 by 32 templates by repeated matching."""
from random import Random
from verify import core,block,odd,axes
H = 32

def complete(partial):
    for trial in range(1000):
        rng = Random(trial)
        a = [[-1]*H for _ in range(H)]
        for i,j,k in partial:
            assert a[i][j]==-1
            a[i][j]=k
        ok=True
        for k in sorted(range(H),key=lambda k:-sum(k in row for row in a)):
            rows = [i for i in range(H) if k not in a[i]]
            cols = {j for j in range(H) if all(row[j]!=k for row in a)}
            assert len(rows)==len(cols)
            choices = {i:[j for j in sorted(cols) if a[i][j]==-1] for i in rows}
            for l in choices.values(): rng.shuffle(l)
            match = {}
            def aug(i,seen):
                for j in choices[i]:
                    if j not in seen:
                        seen.add(j)
                        if j not in match or aug(match[j],seen):
                            match[j]=i
                            return True
                return False
            if not all(aug(i,set()) for i in rows):
                ok=False
                break
            for j,i in match.items(): a[i][j]=k
        if ok:
            print('Successful seed',trial)
            return a
    raise RuntimeError('no matching')

def spokes(k):
    entries=[]
    for i,d in enumerate(odd*4):
        for t in block(d,32+2*i):
            if t[k]<32:
                entries.append((t[(k+1)%3]-32,t[(k+2)%3]-32,t[k]))
    return entries

def check(a,T):
    assert len(a)==H and all(sorted(r)==list(range(H)) for r in [*a,*zip(*a)])
    assert all(a[i][j]==k for i,j,k in T)

if __name__=='__main__':
    import json
    templates=[]
    for T in [core()]+[spokes(k) for k in axes]:
        a=complete(T)
        check(a,T)
        templates.append(a)
    with open('templates.json','w') as f:
        json.dump(templates,f)
