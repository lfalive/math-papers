import XorOdd

/-! Two moves suffice exactly for binary Sidon sets. -/
namespace XorOrbit
open Finset
variable {A : Finset ℕ} {b x y z t u v : ℕ}

theorem xor_inj {x y z : ℕ} (he : x ^^^ y = x ^^^ z) : y = z := by
  have h := congrArg (fun d => x ^^^ d) he
  simpa only [start] using h

def Sidon (A : Finset ℕ) :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z → x ^^^ y ^^^ z ∉ A

theorem sidon_two (hb : Fits A b) (hs : Sidon A) :
    PairwiseOn A (Two A b) := by
  intro x hx y hy z hz t ht hxy hzt
  let d := x ^^^ z
  let w := move A d y
  have hw : w ∈ A := stay d hy
  have h₁ : move A d x = z := by simp [XorMoves.f,d,hz]
  have hn : z ≠ w := by
    intro h
    have he := congrArg (move A d) (h₁.trans h)
    exact hxy (by simpa only [w,twice d hx,twice d hy] using he)
  have keep : move A (w ^^^ t) z = z := by
    by_cases he : w = t
    · rw [he,Nat.xor_self]; simp [XorMoves.f,hz]
    have hm := hs z hz w hw t ht hn he hzt
    rw [Nat.xor_assoc] at hm
    simp [XorMoves.f,hm]
  refine ⟨(z,w),⟨d,Nat.xor_lt_two_pow (hb _ hx) (hb _ hz),?_⟩,
    ⟨w ^^^ t,Nat.xor_lt_two_pow (hb _ hw) (hb _ ht),?_⟩⟩
  · exact Prod.ext h₁.symm rfl
  exact Prod.ext keep.symm (by change t = move A (w ^^^ t) w; simp [XorMoves.f,ht])

theorem move_shapes (h : edge A b (x,y) (u,v)) :
    u ^^^ v = x ^^^ y ∨
    (u = x ∧ v ^^^ (x ^^^ y) ∉ A) ∨ (v = y ∧ u ^^^ (x ^^^ y) ∉ A) := by
  obtain ⟨d,_,he⟩ := h
  simp only [Prod.mk.injEq,XorMoves.f] at he
  obtain ⟨rfl,rfl⟩ := he
  by_cases hu : x ^^^ d ∈ A <;> by_cases hv : y ^^^ d ∈ A <;>
    simp only [hu,hv,ite_true,ite_false]
  · left
    rw [show x ^^^ d ^^^ (y ^^^ d) = x ^^^ y ^^^ d ^^^ d by ac_rfl,cancel]
  · right; right
    rw [show x ^^^ d ^^^ (x ^^^ y) = y ^^^ d ^^^ x ^^^ x by ac_rfl,cancel]
    exact ⟨trivial,hv⟩
  · right; left
    rw [show y ^^^ d ^^^ (x ^^^ y) = x ^^^ d ^^^ y ^^^ y by ac_rfl,cancel]
    exact ⟨trivial,hu⟩
  exact Or.inl trivial

theorem square_lower (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (he : x ≠ y) (hf : y ≠ z) (hg : x ≠ z) (hh : x ^^^ y ^^^ z ∈ A) :
    ¬ Two A b (x,y) (y,z) := by
  rintro ⟨⟨u,v⟩,h₁,h₂⟩
  have hb : edge A b (y,z) (u,v) := by
    obtain ⟨d,_,ha⟩ := h₁
    apply back h₂ <;> rw [ha]
    · exact stay d hx
    · exact stay d hy
  have L := move_shapes h₁
  have R := move_shapes hb
  rcases L with hl|⟨hlu,hl⟩|⟨hlv,hl⟩
  · rcases R with hr|⟨hru,hr⟩|⟨hrv,hr⟩
    · rw [Nat.xor_comm x y] at hl
      exact hg (xor_inj (hl.symm.trans hr))
    · subst u
      rw [Nat.xor_comm x y] at hl
      have hv := xor_inj hl
      subst v
      exact hr (by rwa [← Nat.xor_assoc])
    · subst v
      have hu : u = x ^^^ y ^^^ z := by rw [← hl,cancel]
      exact hr (by rw [hu,Nat.xor_assoc x y z,cancel]; exact hx)
  · subst u
    rcases R with hr|⟨hru,hr⟩|⟨hrv,hr⟩
    · have hv : v = x ^^^ y ^^^ z := by rw [Nat.xor_assoc,←hr,start]
      exact hl (by rw [hv,Nat.xor_comm (x ^^^ y) z,cancel];exact hz)
    · exact he hru
    exact hl (by rw [hrv,Nat.xor_comm];exact hh)
  subst v
  rcases R with hr|⟨hru,hr⟩|⟨hrv,hr⟩
  · rw [Nat.xor_comm u y] at hr
    have hu := xor_inj hr
    subst u
    exact hl (by rw [Nat.xor_comm];exact hh)
  · exact hl (by rw [hru,Nat.xor_comm x y,start]; exact hx)
  exact hf hrv

theorem two_iff (hb : Fits A b) : PairwiseOn A (Two A b) ↔ Sidon A := by
  refine ⟨?_,sidon_two hb⟩
  intro h x hx y hy z hz he hf hg hh
  exact square_lower hx hy hz he hf hg hh (h _ hx _ hy _ hy _ hz he hf)

theorem three_reach (h : Three A b (x,y) (z,t)) (hz : z ∈ A) (ht : t ∈ A) :
    Relation.ReflTransGen (edge A b) (x,y) (z,t) := by
  obtain ⟨_,h₁,h₂⟩ := h
  obtain ⟨_,h₃,h₄⟩ := backTwo h₂ hz ht
  exact .tail (.tail (.single h₁) h₃) h₄

#print axioms sidon_two
#print axioms move_shapes
#print axioms square_lower
#print axioms two_iff
#print axioms three_reach

end XorOrbit
