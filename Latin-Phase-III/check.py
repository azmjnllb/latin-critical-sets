"""Run all checks in separate processes, stopping on any error."""
from pathlib import Path
import subprocess
import sys

def run():
    root=Path(__file__).resolve().parent
    checks=[['audit.py'],['verify.py'],['example.py','--test'],['smaller.py'],['full.py']]
    for test in checks:
        print('Running',' '.join(test),flush=True)
        subprocess.run([sys.executable,*test],cwd=root,check=True)
    result=subprocess.check_output([sys.executable,'example.py','32','64'],cwd=root,text=True)
    if result!=(root/'example.csv').read_text():
        raise ValueError('example.csv mismatch')
    print('All checks passed')

if __name__=='__main__':
    run()
