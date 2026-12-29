import PrivateSchedule

namespace RecurrentBasis

open Finset

def Target (M : ℕ) (h q : ℕ → ℕ) (t : ℕ) : Prop :=
  M+10 ≤ band t ∧ q (band t) < t ∧ t ≤ q (band t) + h (band t)

def owner (q : ℕ → ℕ) (t : ℕ) : ℕ := t - q (band t)

def Forced (M : ℕ) (q : ℕ → ℕ) (x : ℕ) : Prop :=
  x ≤ M ∨ ∃ j ≥ M+10, q j = x

def Blocked (M : ℕ) (h q : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ y ≥ x, Forced M q y ∧ Target M h q (x+y) ∧ owner q (x+y) < x

namespace Schedule

variable {A : Set ℕ} {M t x y j p : ℕ} {h q : ℕ → ℕ} (hs : Schedule A M h q)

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

lemma forcedSize (ht : Target M h q t) (hf : Forced M q x)
    (hx : x ≤ t) (hn : x ≠ q (band t)) :
    4*x ≤ 3*2^band t := by
  rcases hf with hx' | ⟨i,hi,rfl⟩
  · have hk := ht.1
    have hh := fifth (k := band t) (by omega)
    omega
  have hg := hs.key _ hi
  have hi' := band_mono (hg.lo.trans hx)
  rw [band_pow] at hi'
  have hne : i ≠ band t := fun e => hn (congrArg q e)
  have hb := Nat.pow_le_pow_right (n := 2) (i := i+1) (j := band t) (by decide) (by omega)
  rw [pow_succ] at hb
  have hh := hg.hi
  omega

lemma forcedNear (ht : Target M h q t) (hf : Forced M q x)
    (hx : x ≤ t) (hn : x ≠ q (band t)) (hl : 2^band t < 4*x) :
    x ∈ ({q (band t-1),q (band t-2)} : Finset ℕ) := by
  rcases hf with hx' | ⟨i,hi,rfl⟩
  · have hk := ht.1
    have hh := fifth (k := band t) (by omega)
    omega
  have hg := hs.key _ hi
  have hi' := band_mono (hg.lo.trans hx)
  rw [band_pow] at hi'
  have hne : i ≠ band t := fun e => hn (congrArg q e)
  have hd : band t < i+3 := by
    by_contra! h
    have hb := Nat.pow_le_pow_right (n := 2) (by decide) h
    rw [pow_add] at hb
    have hh := hg.hi
    omega
  rcases (show i = band t-1 ∨ i = band t-2 by omega) with e|e
  · rw [e]
    exact mem_insert_self _ _
  rw [e]
  exact mem_insert_of_mem (mem_singleton_self _)

lemma uniqueForced (ht : Target M h q (x+y)) (hx : Forced M q x) (hy : Forced M q y) :
    x = q (band (x+y)) ∨ y = q (band (x+y)) := by
  by_contra! hn
  have hxs := hs.forcedSize ht hx (by omega) hn.1
  have hys := hs.forcedSize ht hy (by omega) hn.2
  have hq := hs.key _ ht.1
  have hl := hq.lo
  have hh := ht.2.1
  have hxn := hs.forcedNear ht hx (by omega) hn.1 (by omega)
  have hyn := hs.forcedNear ht hy (by omega) hn.2 (by omega)
  obtain ⟨_,ho,_,he,_⟩ := hs.targetInfo ht
  exact hq.avoid _ hxn _ hyn _ ho he

lemma unblocked (hx : Forced M q x) : ¬Blocked M h q x := by
  rintro ⟨y,hy,hf,ht,hp⟩
  have he := hs.uniqueForced ht hx hf
  have hh := (hs.targetInfo ht).2.2.2.1
  omega

lemma blockedSize (hy : Forced M q y) (ht : Target M h q (x+y)) (hp : owner q (x+y) < x) :
    x+y ≤ 8*x := by
  have he := (hs.targetInfo ht).2.2.2.1
  have hh := hs.forcedSize ht hy (by omega) (by omega)
  have hl := (hs.key _ ht.1).lo
  have hu := band_hi (x+y)
  rw [pow_succ] at hu
  omega

lemma shield (hx : Forced M q x) (hy : y ≤ x) (ht : Target M h q (x+y))
    (hne : x ≠ q (band (x+y))) : Blocked M h q y := by
  have hb := hs.forcedSize ht hx (by omega) hne
  have hl := (hs.key _ ht.1).lo
  have he := (hs.targetInfo ht).2.2.2.1
  refine ⟨x,hy,hx,?_,?_⟩ <;> rw [add_comm y x]
  · exact ht
  omega

end Schedule

end RecurrentBasis
