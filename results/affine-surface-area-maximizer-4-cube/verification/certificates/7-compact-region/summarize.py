# Collect the block logs. Without argument all 54 blocks must be present with state 1.
# With any argument, report the blocks that are present.
from pathlib import Path
import re,sys
folder=Path('blocks')
line=re.compile(r'panel (\d+) state (-?\d+) refs (\d+) out (\d+) count (\d+) tests (\d+) passed (\d+) maxList (\d+) max depths (\d+),(\d+) time ([\d.]+)\Z')
def display(provisional=False):
    totals=[]
    for panel in range(7,16):
        blocks=16 if 9<=panel<=11 else 1
        data=[]
        waiting=[]
        for block in range(blocks):
            path=folder/('p%02d_%02d.log'%(panel,block))
            rows=path.read_text().splitlines() if path.exists() else []
            if not rows or rows[-1].startswith('progress '):
                waiting.append(block); continue
            assert rows[0]=='block %d %d'%(panel,block)
            match=line.fullmatch(rows[-3])
            assert match and len(rows)>=4, (path,rows[-3:])
            raw=list(map(int,match.groups()[:-1]))
            assert raw[:2]==[panel,1],(path,rows[-3:])
            assert rows[-2].startswith('causes ')
            assert all(x.startswith("progress ") for x in rows[1:-3])
            data.append(raw[2:]+[float(match[11])])
        if not provisional:assert not waiting,(panel,waiting)
        if data:
            acc=[max(r) if i in (5,6,7) else sum(r) for i,r in enumerate(zip(*data))]
            print(panel,len(data),*acc[:-1],round(acc[-1],1),('open '+','.join(map(str,waiting))) if waiting else '')
            totals.append(acc)
        else:print(panel,0)
    print("totals",*[max(r) if i in (5,6,7) else round(sum(r),2) for i,r in enumerate(zip(*totals))])
if __name__=="__main__":display(len(sys.argv)>1)
