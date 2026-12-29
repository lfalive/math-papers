"""Optional generator for the sliding prime-pair witnesses."""
from pathlib import Path
from Greedy import generate

ROOT = Path(__file__).resolve().parent
LO = 32768
HI = 262144
SIZE = 1024
PER = 8
BLOCKS = (HI-LO)//SIZE
PARTS = BLOCKS//PER


def paste(keys):
    if len(keys)==1:return keys[0]
    half=len(keys)//2
    return f"(piece_append {paste(keys[:half])} {paste(keys[half:])})"


def module(source):
    return source.strip()+"\n"


def save(where,s):
    if where.exists():
        if where.read_text(encoding="utf8")!=s:
            raise RuntimeError(f"different witness at {where}")
        return
    with where.open('x',encoding='utf8',newline='\n') as f:f.write(s)


def main():
    assert BLOCKS*SIZE+LO==HI and PARTS*PER==BLOCKS
    (ROOT/'Cells').mkdir(exist_ok=True)
    ps=list(generate(2*LO,2*HI+48,1,25))
    assert len(ps)==HI-LO+24
    def pack(i,n):
        return sum((p+((2*(i+j)-p)<<22))<<(44*j)
                   for j,p in enumerate(ps[i-LO:i-LO+n]))
    def boundary(i):return hex(pack(i,24))
    def statement(i,n):
        return f"piece {i} {n} {boundary(i)} {boundary(i+n)}"
    imports=[]
    parts=[]
    for idx in range(PARTS):
        start=LO+idx*PER*SIZE
        key=f"Sliding{idx:02}"
        imports.append(f"import Cells.{key}")
        rows=["import SlidingGlue","","namespace PrimePairSieve.Sparse.Sliding",
              "set_option maxHeartbeats 0","set_option maxRecDepth 100000",
              "set_option exponentiation.threshold 10000000",""]
        keys=[]
        for k in range(PER):
            name=f"cell{idx*PER+k:03}"
            keys.append(name)
            i=start+k*SIZE
            z=hex(pack(i,SIZE+24))
            rows.extend([f"private def {name}Data : ℕ := {z}",
                         f"theorem {name} : {statement(i,SIZE)} := by",
                         f"  apply piece_check (z := {name}Data)",
                         "  · decide +kernel","  · decide +kernel",
                         "  · decide +kernel","  · decide +kernel",""])
        part=f"strip{idx:02}"
        parts.append(part)
        rows.extend([f"theorem {part} : {statement(start,PER*SIZE)} :=",
                     f"  {paste(keys)}","", "end PrimePairSieve.Sparse.Sliding"])
        save(ROOT/'Cells'/f"{key}.lean",module("\n".join(rows)))
    final=imports+["","namespace PrimePairSieve.Sparse.Sliding","","/-- The endpoint at index 2*t is the smaller prime for the target 2*t. -/",
        f"theorem all24 : ∃ f, Uniform {LO} {HI} f :=",
        f"  piece_uniform {paste(parts)}","",
        "#print axioms all24","","end PrimePairSieve.Sparse.Sliding"]
    save(ROOT/'SlidingAll.lean',module("\n".join(final)))


if __name__=="__main__":
    if not __debug__:raise RuntimeError("assertions required")
    main()
