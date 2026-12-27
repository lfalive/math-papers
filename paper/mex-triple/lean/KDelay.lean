import KCount

namespace Kimberling

variable (S : System)

theorem aCount (m : ℕ) :
    count S.b (m/2) ≤ count S.a m ∧ count S.a m ≤ count S.b (m/2) + 1 := by
  constructor
  · rw [count_le (bStrict S)]
    have := firstAfter (aStrict S) m
    have := aBelow S (count S.a m)
    omega
  · rw [count_le (aStrict S)]
    have := firstAfter (bStrict S) (m/2)
    have := aLower S (count S.b (m/2))
    omega

theorem cCount (m : ℕ) :
    count S.b (m/3) ≤ count S.c m ∧ count S.c m ≤ count S.b (m/3) + 1 := by
  constructor
  · rw [count_le (bStrict S)]
    have := firstAfter (cStrict S) m
    have := cUpper S (count S.c m)
    omega
  · rw [count_le (cStrict S)]
    have := firstAfter (bStrict S) (m/3)
    have := cLower S (count S.b (m/3))
    omega

theorem aCollision (m : ℕ) (hm : 1 ≤ m) (e : count S.a m = count S.b (m/2)) :
    ∃ i, m = S.c i := by
  have ha := firstAfter (aStrict S) m
  have h0 : 0 < count S.a m := (lt_count (aStrict S) _ _).2 (S.a0.trans_le hm)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  rw [hj] at ha e
  change m < S.a (j+1) at ha
  have hb := (lt_count (bStrict S) (m/2) j).1 (by omega)
  have := aUpper S j
  have hm' : m = 2 * S.b j := by omega
  have hu : Used S.a S.b S.c j m := by
    by_contra hn
    exact (not_le.mpr ha) ((S.pickA j).2 ⟨by omega,hn⟩)
  obtain ⟨i,hi,h⟩ := hu
  have := (bStrict S).monotone hi
  have := aBelow S i
  exact ⟨i,by omega⟩

theorem partitionRecurrence (m : ℕ) (hm : 1 ≤ m) :
    let total := count S.b m + count S.b (m/2) + count S.b (m/3)
    total + 1 ≤ m ∧ m ≤ total + 2 := by
  have := aCount S m
  have := cCount S m
  have := all_count S m
  by_cases e : count S.a m = count S.b (m/2)
  · obtain ⟨i,hi⟩ := aCollision S m hm e
    have := cUpper S i
    have := (lt_count (cStrict S) m i).2 (by omega)
    have := (count_le (bStrict S) (m/3) i).2 (by omega)
    omega
  · omega

noncomputable def threeF (m : ℕ) : ℤ := 33 * (count S.b m : ℤ) - 18 * m + 13

theorem delayBound (m : ℕ) (hm : 1 ≤ m) :
    -27 ≤ threeF S m + threeF S (m/2) + threeF S (m/3) ∧
    threeF S m + threeF S (m/2) + threeF S (m/3) ≤ 27 := by
  have := partitionRecurrence S m hm
  unfold threeF
  omega

#print axioms Kimberling.aCollision
#print axioms Kimberling.partitionRecurrence
#print axioms Kimberling.delayBound

end Kimberling
