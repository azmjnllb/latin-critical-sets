"""Rebuild from source alone, without pre-existing .olean files or mathlib."""
import os, re, shutil, subprocess, tempfile, time
from pathlib import Path

src = Path(__file__).resolve().parent
order = 'Cover Parts Unique Lift Global Product BaseGrid Inside Critical Sparse Moves Change Result Standard Main'.split()
inputs = [name+'.lean' for name in order] + ['lean-toolchain'] + [f'table{i}.txt' for i in range(4)]
def run():
    log = []
    def record(s):
        print(s,flush=True)
        log.append(s)
    with tempfile.TemporaryDirectory(prefix='fresh-',dir=src) as temp:
        wd = Path(temp)
        for f in inputs:
            shutil.copyfile(src/f,wd/f)
        env = dict(os.environ,LEAN_PATH=str(wd))
        def lean(*args):
            p=subprocess.run(['lean',*args],cwd=wd,env=env,stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT,encoding='utf-8')
            if p.returncode:
                record(p.stdout)
                raise RuntimeError(args)
            return p.stdout
        record(lean('--version').strip())
        for name in order:
            code=(wd/(name+'.lean')).read_text(encoding='utf-8')
            if re.search(r'\b(sorry|admit|unsafe|implemented_by|extern|axiom)\b',code):
                raise ValueError('inspect source: '+name)
            started=time.monotonic()
            out=lean('-o',name+'.olean','./'+name+'.lean')
            record(f'{name} OK ({time.monotonic()-started:.2f}s)')
            if out.strip():
                record(out.strip())
            if 'sorryAx' in out or 'warning:' in out:
                raise ValueError(name)
        match=re.search(r"'Third.beanMahmoodian' depends on axioms: \[(.*?)\]",out,re.S)
        if not match:
            raise ValueError('missing dependency report')
        deps=[a.strip() for a in match.group(1).split(',')]
        native=[a for a in deps if '._native.native_decide.ax_' in a]
        if set(deps)-set(native)!={'propext','Classical.choice','Quot.sound'}:
            raise ValueError(deps)
        record(f'PASS. Third.beanMahmoodian, {len(native)} native_decide dependencies.')
    (src/'recheck.log').write_text('\n'.join(log)+'\n',encoding='utf-8')
if __name__=='__main__':
    run()
