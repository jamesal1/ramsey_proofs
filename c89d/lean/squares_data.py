"""Pack the joint certificate's integer factors for the Lean checker."""
import sys
from pathlib import Path
from collections import defaultdict
from itertools import combinations

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import algebra as t

def export(f):
    c = t.cert
    def matrix(groups, d):
        h = max(map(len,groups))
        print(len(groups),d,h,file=f)
        for group in groups:
            for j in range(d):
                for row in group:
                    v = row[j] * 10**12
                    assert v == int(v)
                    print(int(v),end=" ",file=f)
                print("0 "*(h-len(group)),end="",file=f)
        print(file=f)

    s = c["squares"]
    matrix([s["scalar"], s["centred"]],8)
    matrix([s.get(f"pivot{j}",[]) for j in range(8)],16)
    for key,n,d in [("two",128,24),("fine",6,40),("joint",20,124),("split",1,140)]:
        groups = [[] for _ in range(n)]
        for k,row in c[key]:
            i = k*10**12
            assert int(i)==i and len(row)==d
            groups[int(i)].append(row)
        matrix(groups,d)

if __name__ == "__main__":
    with Path(__file__).with_name("squares11.txt").open("w") as f:
        export(f)
