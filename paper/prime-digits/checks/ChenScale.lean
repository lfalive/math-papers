import Mathlib

namespace CentralChen

/-- t = log X / log N, h = log H / log N. The two conditions permit
distinct sieve levels for the two sides, uniform in the placement. -/
theorem windowLevels {t h : ℝ} (ht : t ≤ 1) (hx : h ≤ t)
    (hp : 473/1000 + t/2 ≤ h) (hs : 1/2 + 472/1000*t ≤ h) :
    125/132 ≤ h ∧ 473/1000 ≤ h-t/2 ∧ 472/1000*t ≤ h-1/2 ∧
    1-h < 54/1000 ∧ 54/1000 < 299/2000-(1-h) ∧
    1-299/2000 < h ∧ 1-92/1000 < h ∧
    1 < 5*(472/1000*t) ∧ 5*(472/1000*t) < 3 ∧ 0 < t := by
  constructor
  · linarith
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem moving {t h : ℝ} (ht : t ≤ 1) (hh : 973/1000 ≤ h) :
    473/1000 + t/2 ≤ h ∧ 1/2 + 472/1000*t ≤ h := by
  constructor <;> linarith

theorem anchored (h : ℝ) :
    (473/1000 + h/2 ≤ h ∧ 1/2 + 472/1000*h ≤ h) ↔ 125/132 ≤ h := by
  constructor
  · rintro ⟨_, he⟩
    linarith
  · intro hh
    constructor <;> linarith

theorem hybrid {t p m z w : ℝ} (ht : 0 < t) (h1 : t ≤ 1)
    (hP : 609547682731268/10^14 ≤ t*p)
    (hM : t*m ≤ 432284157019440/10^14)
    (hZ : t*z ≤ 10194150850170/10^14)
    (hW : t*w ≤ 167020561739692/10^14) :
    1/2500 < p-m-z-w := by
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith

end CentralChen
#print axioms CentralChen.windowLevels
#print axioms CentralChen.moving
#print axioms CentralChen.anchored
#print axioms CentralChen.hybrid
