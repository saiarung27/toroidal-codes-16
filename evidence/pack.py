from pathlib import Path
import sys
for f in sys.argv[1:]:
 p=Path(f)
 a,n=Path(f+'.out').read_text().split()
 assert a=='NO'
 with open(f+'.proof','wb') as out:
  for j in range(int(n)):out.write((p/str(j)).read_bytes())
