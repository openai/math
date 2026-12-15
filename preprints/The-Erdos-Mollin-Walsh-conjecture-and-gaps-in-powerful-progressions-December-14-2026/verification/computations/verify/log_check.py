"""Check that the unmodified GCC and Clang runs have complete, identical logs."""
from pathlib import Path
from hashlib import sha256
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions required")
source=Path("check.cpp").read_bytes()
digest=sha256(source).hexdigest()
assert digest == "7f24de33a7cf012dcf6102b7abb4f8d8c294f7b43b37acfdb84cc502c0fb454e"
assert source.count(b"++count_hit;") == 1
recording = source.replace(b"++count_hit;", b'++count_hit; printf("hit %lld %lld%018lld\\n",b,(long long)(n/1000000000000000000LL),(long long)(n%1000000000000000000LL));')
assert Path("record.cpp").read_bytes() == recording
def read(name):
    rows = Path(name).read_text().splitlines()
    assert rows[0] == digest and rows[-1] == "total 137"
    start = 1
    counts = Counter()
    for row in rows[2:-1]:
        a,b,word,n = row.split()
        a,b,n = int(a),int(b),int(n)
        assert word == "passed" and start == a <= b and n>=0
        counts[a,b] = n
        start = b+1
    assert start == 1001 and sum(counts.values())==137
    return counts
gcc,clang = read("gcc.log"),read("clang.log")
assert list(gcc.items()) == list(clang.items())
assert list(gcc) == [(a,a) for a in range(1,11)] + [(a,a+9) for a in range(11,1001,10)]
assert {k:v for k,v in gcc.items() if v} == {(1,1):116,(2,2):16,(3,3):2,(5,5):2,(21,30):1}
print("Both unmodified full runs cover 1 through 1000 and agree on all",len(gcc),"blocks.")
