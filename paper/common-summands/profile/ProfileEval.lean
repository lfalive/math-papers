set_option maxHeartbeats 0
set_option maxRecDepth 60000

namespace BuchstabGrid
def scale : Nat := 1000000000000000
def width : Nat := 10000

structure Bound where
  lo : Nat
  hi : Nat
deriving DecidableEq
def unit : Bound := ⟨scale,scale⟩

/-- Use the left endpoint for the numerator and the right one for the denominator
in the lower sum. Reverse both choices and round upwards for the upper sum. -/
def advance (b x y : Bound) (i : Nat) : Bound :=
  ⟨b.lo + x.lo / (i+1), b.hi + (y.hi+i-1)/i⟩

structure Cell where
  a : Bound
  b : Bound
  c : Bound
  d : Bound
  e : Bound

def start : Cell := ⟨unit,
  ⟨1693122181179975,1693172181189968⟩,
  ⟨2245776529186839,2245889405687423⟩,
  ⟨2807188125635851,2807356563144640⟩,
  ⟨3368645822101011,3368870403941137⟩⟩

def nextCell (i : Nat) (v : Cell) : Cell :=
  let a := advance v.a unit unit (width+i)
  let b := advance v.b v.a a (2*width+i)
  let c := advance v.c v.b b (3*width+i)
  let d := advance v.d v.c c (4*width+i)
  let e := advance v.e v.d d (5*width+i)
  ⟨a,b,c,d,e⟩

def run : Nat → Cell
  | 0 => start
  | i+1 => nextCell i (run i)

theorem value : (run 1800).e = ⟨3469702682589280,3469937371262103⟩ := by decide +kernel
theorem joins : (run width).a = start.b ∧ (run width).b = start.c ∧
    (run width).c = start.d ∧ (run width).d = start.e := by decide +kernel

#print axioms value
#print axioms joins
end BuchstabGrid
