# Run the verification on whole panels or on selected blocks.
# Examples: run_blocks.py 15          (panel 15)
#           run_blocks.py 9:0,5 12    (blocks 0 and 5 of panel 9, and panel 12)
# Each block writes blocks/pPP_BB.log. JOBS sets the number of parallel processes.
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os,subprocess,sys
def task(z):
    p,k=z
    path=Path("blocks")/("p%02d_%02d.log"%(p,k))
    with path.open('wb') as f:
        out=subprocess.run(["./region",str(p),str(k),"200000000","1","2"],stdout=f,stderr=subprocess.STDOUT)
    end=path.read_text().splitlines()[-3:]
    print(p,k,out.returncode,*end[:1],flush=True)
    return out.returncode==0 and len(end)==3 and end[0].startswith(f"panel {p} state 1 ")
if __name__=="__main__":
    Path("blocks").mkdir(exist_ok=True)
    work=[]
    for z in sys.argv[1:]:
        p,_,a=z.partition(':')
        for k in (list(map(int,a.split(','))) if a else range(16 if 9<=int(p)<=11 else 1)):
            assert 7<=int(p)<=15 and 0<=k<(16 if 9<=int(p)<=11 else 1)
            work.append((int(p),k))
    assert work and len(work)==len(set(work))
    with ThreadPoolExecutor(max_workers=int(os.environ.get("JOBS","2"))) as pool:
        ok=list(pool.map(task,work))
    assert all(ok)

