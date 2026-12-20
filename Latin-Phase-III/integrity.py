"""Check the distributed bytes, including identical Lean and Python input tables."""
import hashlib, json
from pathlib import Path
base = Path(__file__).resolve().parent
lines = (base/'SHA256SUMS').read_text(encoding='utf8').splitlines()
for line in lines:
    expected, name = line.split('  ',1)
    if hashlib.sha256((base/name).read_bytes()).hexdigest()!=expected:
        raise ValueError(name)
tables = json.loads((base/'templates.json').read_text())
for i,m in enumerate(tables):
    if list(map(int,(base/'Formal'/f'table{i}.txt').read_text().split())) != sum(m,[]):
        raise ValueError(i)
print('Integrity OK:',len(lines),'files')
