"""Rebuild from source alone, without pre-existing .olean files or mathlib."""
import os, re, shutil, subprocess, tempfile, time
from pathlib import Path

src = Path(__file__).resolve().parent
order = 'Cover Parts Unique Lift Global Product BaseGrid Inside Critical Sparse Moves Change Result Standard Main'.split()
base = src.parent/'Latin-Phase-III'/'Formal'
order += 'ConjectureTwo Mass Axes Heavy Concentrate Residual Select Escape Intersect Upper Offsets Panels Assembly Tiles Centers Layout Transport Placement MoveMany Protect Family Orders Maximum'.split()
inputs = ['tiles.txt','centers.txt'] + [name+'.lean' for name in order] + ['lean-toolchain'] + [f'table{i}.txt' for i in range(4)]
def run():
    log = []
    def record(s):
        print(s,flush=True)
        log.append(s)
    with tempfile.TemporaryDirectory(prefix='fresh-',dir=src) as temp:
        wd = Path(temp)
        for f in inputs:
            shutil.copyfile((src/f if (src/f).exists() else base/f),wd/f)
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
        reports=dict(re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",'\n'.join(log),re.S))
        for name in 'Third.beanMahmoodian Third.conjectureTwoFalse Count.upper Series.infiniteSeries Series.powerTwo Series.large Series.small Series.combined Series.gap9216 Series.allOrders Series.family Series.linear'.split():
            deps={a.strip() for a in reports[name].split(',')}
            native={a for a in deps if '._native.native_decide.ax_' in a}
            if 'choice' in deps:
                deps.remove('choice')
                deps.add('Classical.choice')
            if deps-native!={'propext','Classical.choice','Quot.sound'} or (name in ('Count.upper','Series.gap9216') and native):
                raise ValueError(deps)
            record(f'PASS. {name}, {len(native)} native_decide dependencies.')
    (src/'recheck.log').write_text('\n'.join(log)+'\n',encoding='utf-8')
if __name__=='__main__':
    run()
