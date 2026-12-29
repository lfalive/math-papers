import RepairKeys

namespace RecurrentBasis.Repair

open Finset
open scoped Classical

def Locked (D : Set ℕ) (M : ℕ) (q : ℕ → ℕ) (x : ℕ) := x ∈ D ∨ Forced M q x

def Bad (D : Set ℕ) (M : ℕ) (h q : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ y ≥ x, Locked D M q y ∧ Target M h q (x+y) ∧ owner q (x+y) < x

namespace Schedule

variable {A D : Set ℕ} {M n t j p x y : ℕ} {h q : ℕ → ℕ} (hs : Schedule A D M h q)
include hs

lemma scheduled (hj : M+10 ≤ j) (hp : 0 < p) (hp' : p ≤ h j) :
    Target M h q (q j+p) ∧ band (q j+p) = j ∧ owner q (q j+p) = p ∧
      2^j < q j+p ∧ q j+p < 2^(j+1) ∧ p < q j := by
  have hq := hs.key j hj
  have hb := fifth (k := j) (by omega)
  have hc := hs.cap j
  have hc' := hq.hi
  have hl := hq.lo
  have ha : 2^j < q j+p := by omega
  have hz : q j+p < 2^(j+1) := by rw [pow_succ]; omega
  have he := Nat.log_eq_of_pow_le_of_lt_pow ha.le hz
  change band (q j+p) = j at he
  unfold Target owner
  rw [he]
  omega

lemma targetInfo (ht : Target M h q t) :
    0 < owner q t ∧ owner q t ≤ band t ∧ 2*owner q t < t ∧
    q (band t) + owner q t = t ∧ q (band t) ∈ A := by
  obtain ⟨hk,hi,hj⟩ := ht
  have hl := (hs.key _ hk).lo
  have hh := hs.cap (band t)
  have hg := fifth (k := band t) (by omega)
  refine ⟨?_,?_,?_,?_,(hs.key _ hk).mem⟩ <;> unfold owner <;> omega

lemma previous_mem (_ht : Target M h q t) (hf : Locked D M q x)
    (hx : x ≤ t) (hn : x ≠ q (band t)) :
    x ∈ previous D M q (band t) := by
  rcases hf with ha|hb|⟨i,hi,rfl⟩
  · have hu := band_hi t
    rw [pow_succ] at hu
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩))
  · exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_range.mpr (by omega)))))
  have hh := band_mono ((hs.key i hi).lo.trans hx)
  rw [band_pow] at hh
  have hni : i ≠ band t := fun e => hn (congrArg q e)
  exact mem_union.mpr (.inr (mem_union.mpr (.inr
    (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩))))

lemma forcedSize (ht : Target M h q t) (hf : Locked D M q x)
    (hx : x ≤ t) (hn : x ≠ q (band t)) :
    x+radius (band t) < q (band t) := by
  have hb := hs.base
  have hk := ht.1
  have hgap := (hs.key _ hk).gap x (hs.previous_mem ht hf hx hn)
  have hh := hs.cap (band t)
  have hp := ht.2.2
  have hl := radius_large (j := band t) (by omega)
  omega

lemma uniqueForced (ht : Target M h q (x+y)) (hx : Locked D M q x) (hy : Locked D M q y) :
    x = q (band (x+y)) ∨ y = q (band (x+y)) := by
  by_contra! hn
  have hxn := hs.previous_mem ht hx (by omega) hn.1
  have hyn := hs.previous_mem ht hy (by omega) hn.2
  obtain ⟨_,ho,_,he,_⟩ := hs.targetInfo ht
  exact (hs.key _ ht.1).avoid _ hxn _ hyn _ ho he

lemma unblocked (hx : Locked D M q x) : ¬Bad D M h q x := by
  rintro ⟨y,hy,hf,ht,hp⟩
  have he := hs.uniqueForced ht hx hf
  have hh := (hs.targetInfo ht).2.2.2.1
  omega

lemma blockedSize (hy : Locked D M q y) (ht : Target M h q (x+y)) (hp : owner q (x+y) < x)
    (hx : x ≤ n) : x+y ≤ horizon n := by
  have he := (hs.targetInfo ht).2.2.2.1
  have hh := hs.forcedSize ht hy (by omega) (by omega)
  apply (band_hi (x+y)).le.trans
  apply (radius_band _).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

lemma shield (hx : Locked D M q x) (hy : y ≤ x) (ht : Target M h q (x+y))
    (hne : x ≠ q (band (x+y))) : Bad D M h q y := by
  have hb := hs.forcedSize ht hx (by omega) hne
  have he := (hs.targetInfo ht).2.2.2.1
  refine ⟨x,hy,hx,?_,?_⟩ <;> rw [add_comm y x]
  · exact ht
  omega

end Schedule
end RecurrentBasis.Repair
