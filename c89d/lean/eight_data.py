"""Serialize the supplied order-eight data for Eight89.lean.
All arrays are candidates, with no soundness assumptions on the decoder."""
import sys
from pathlib import Path
from collections import defaultdict
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import inputs

def export(cache):
    source=inputs.pinho(cache/'pinho.xz')
    assert next(source)==b"8 340 0"
    blocks=defaultdict(list)
    twin=defaultdict(list)
    for line in source:
        t,c,root,d,h,count,*index=map(int,line.split())
        cols=list(zip(*(list(map(int,next(source).split())) for _ in range(h)),strict=True))
        assert len(cols)==d and c in (0,1)
        (blocks if c==0 else twin)[t].append((cols,dict(zip(index[::2],index[1::2]))))
    assert blocks==twin
    with Path(__file__).with_name('eight.txt').open('w') as f:
        for t,group in sorted(blocks.items()):
            d=len(group[0][0])
            h=max(len(col) for cols,_ in group for col in cols)
            k=(8+t)//2
            flags=[0]*(1<<(k*(k-1)//2))
            data=[0]*(d*h)
            for b,(cols,idx) in enumerate(group,1):
                assert len(cols)==d
                for col in cols:
                    data.extend(col)
                    data.extend([0]*(h-len(col)))
                for raw,v in idx.items():
                    assert not flags[raw]
                    flags[raw]=b*d+v
            print(len(group),d-1,h,file=f)
            print(*flags,file=f)
            print(*data,file=f)

if __name__=='__main__':
    cache=Path(sys.argv[1])
    inputs.fetch(cache)
    export(cache)
