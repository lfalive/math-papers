import NeighborGap
namespace StackWindows
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


variable {K : Finset ℝ} {s d : ℝ}

theorem at_twice (hs : 0 < s) (hmin : ∀ x ∈ K, ∀ y ∈ K, x < y → s ≤ y-x)
    (hd : 0 < d) (h2 : d ≤ 2*s) (hstep : Odd (steps K d).card)
    (hprior : ∀ u, 0 < u → u < d → Even (steps K u).card) : Pulse K d (d/2) := by
  refine ⟨⟨by linarith,by linarith⟩,?_,by rwa [bare_count K hd],?_⟩
  · intro w hw h
    obtain ⟨hsw,hb⟩ := spaced hw hmin
    have ha : w.2 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨h1,h3⟩ := hb u hu
      linarith
    have hp := hs.trans_le hsw
    rw [show w=(w.1,∅) from Prod.ext rfl ha, bare_count _ hp]
    exact hprior _ hp h
  intro w hw hwd hn _
  obtain ⟨u,hu⟩ := hn
  obtain ⟨h1,h3⟩ := (spaced hw hmin).2 u hu
  rwa [show d/2=u by linarith]

def oddSteps (K : Finset ℝ) :=
  (words K).filter fun w => w.2=∅ ∧ Odd (copies K w)

theorem some_pulse (hs : 0 < s) (hmin : ∀ x ∈ K, ∀ y ∈ K, x < y → s ≤ y-x)
    (hd : 0 < d) (h2 : d ≤ 2*s) (hstep : Odd (steps K d).card) :
    ∃ z, Pulse K z (z/2) := by
  have hcop : Odd (copies K (d,∅)) := by rwa [bare_count _ hd]
  have hm : (d,∅) ∈ oddSteps K := mem_filter.mpr ⟨occurs hcop,rfl,hcop⟩
  obtain ⟨w,hw,hlo⟩ := exists_min_image (oddSteps K) Prod.fst ⟨_,hm⟩
  obtain ⟨hw',he,ho⟩ := mem_filter.mp hw
  have hp := hs.trans_le (spaced hw' hmin).1
  have hb : w.1 ≤ d := hlo _ hm
  apply Exists.intro w.1
  apply at_twice hs hmin hp (hb.trans h2)
  · rw [←bare_count K hp,show (w.1,∅)=w from Prod.ext rfl he.symm]
    exact ho
  intro u hu hlt
  rcases Nat.even_or_odd (steps K u).card with h|h
  · exact h
  rw [←bare_count K hu] at h
  exact False.elim (hlt.not_ge (hlo (u,∅) (mem_filter.mpr ⟨occurs h,rfl,h⟩)))

#print axioms at_twice
#print axioms some_pulse
end
end StackWindows
