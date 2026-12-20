from pathlib import Path
import hashlib
root=Path(__file__).resolve().parent
rows=(root/'SHA256SUMS').read_text(encoding='utf8').splitlines()
for row in rows:
 h,name=row.split('  ',1)
 if hashlib.sha256((root/name).read_bytes()).hexdigest()!=h:raise SystemExit('Mismatch: '+name)
print('PASS SHA-256',len(rows),'files')
