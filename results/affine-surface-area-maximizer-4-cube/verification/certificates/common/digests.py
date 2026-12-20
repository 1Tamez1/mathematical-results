# Compare files with a list of SHA-256 digests. Files not present are skipped only with --present.
import hashlib,sys
from pathlib import Path
present="--present" in sys.argv[2:]
bad=n=0
for row in Path(sys.argv[1]).read_text().splitlines():
    digest,name=row.split()
    p=Path(name)
    if not p.exists() and present: continue
    ok=p.exists() and hashlib.sha256(p.read_bytes()).hexdigest()==digest
    n+=1;bad+=not ok
    print(name,"OK" if ok else "DIFFERENT")
assert n and not bad
