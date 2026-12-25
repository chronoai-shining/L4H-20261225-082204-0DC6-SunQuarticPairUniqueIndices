from collections import Counter
from math import isqrt
from pathlib import Path

path = Path(__file__).with_name("A349942-bfile.txt")
expected = [tuple(map(int, line.split())) for line in path.read_text().splitlines()
            if line and not line.startswith("#")]
end = expected[-1][0]
assert [n for n,_ in expected] == list(range(end+1))

left = Counter(a**4+b*b for a in range(isqrt(isqrt(end))+1)
               for b in range(isqrt(end-a**4)+1))
right = Counter((c**4+d*d)//25 for c in range(isqrt(isqrt(25*end))+1)
                for d in range(isqrt(25*end-c**4)+1) if (c**4+d*d)%25 == 0)
counts = [0] * (end+1)
for u, a in left.items():
    for v, b in right.items():
        if u + v <= end:
            counts[u+v] += a*b
assert counts == [x for _,x in expected]
print(f"Matched all {len(counts):,} exact counts in the published b-file.")
