import SlopeRecords
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Upper bounds and equality conditions for the exposed records. -/
namespace FourContact
open Finset
open scoped Classical
noncomputable section

variable {I D : Type}

/-- Data shared by the interior and boundary directions. -/
structure Frame (I D : Type) where
  G : Opposites I
  R : I → I → I → D
  Z : I → D
  E : D → Bit
  ρ : ℝ
  c : ℝ
  root : ρ * ρ = 2
  one : 1 < ρ
  pos : 0 < c
  symm : ∀ i j k, R i j k = R i k j
  unique : ∀ i ∈ G.V, ∀ j ∈ G.V, Z i = Z j → i = j
  even : G.EvenLists R Z E

/-- The height of every extra record comes from one of three layer pairs.
    The inequalities allow suppressed records and coincidences. -/
structure Direction (A : Frame I D) where
  f : I → ℝ
  L : D → ℝ
  first : ∀ v w z, L (A.R v w z) = f w + f z - A.ρ * f v
  second : ∀ v, L (A.Z v) = -A.ρ * f v / A.c
  extra : ∀ d, A.E d ≠ 0 →
     L d = 0 ∨
     (∃ v ∈ A.G.V, L d = A.ρ * f v / (1 + A.ρ)) ∨
     (∃ v ∈ A.G.V, ∃ w ∈ A.G.V, L d = A.ρ * (f w - A.ρ * f v) / (A.ρ + A.c))

namespace Direction
variable {A : Frame I D} {p q t : I} (B : Direction A)

/-- Two distinct leaders, and a possibly shared minimum. -/
structure Peaks (p q t : I) : Prop where
  vp : p ∈ A.G.V
  vq : q ∈ A.G.V
  vt : t ∈ A.G.V
  low : ∀ v ∈ A.G.V, B.f p ≤ B.f v
  below : B.f p < B.f t
  above : B.f t < B.f q
  next : ∀ v ∈ A.G.V, v ≠ q → v ≠ t → B.f v < B.f t

namespace Peaks
variable {B}

lemma other (h : B.Peaks p q t) (v : I) (hv : v ∈ A.G.V) (hn : v ≠ q) :
    B.f v ≤ B.f t ∧ (B.f v = B.f t → v = t) := by
  by_cases hvt : v = t
  · subst v
    exact ⟨le_rfl, fun _ => rfl⟩
  have hs := h.next v hv hn hvt
  exact ⟨hs.le,fun he => (hs.ne he).elim⟩

lemma high (h : B.Peaks p q t) (v : I) (hv : v ∈ A.G.V) : B.f v ≤ B.f q := by
  by_cases hvq : v = q
  · exact le_of_eq (congrArg _ hvq)
  exact (h.other v hv hvq).1.trans h.above.le

lemma pair (h : B.Peaks p q t) {w z : I} (hw : w ∈ A.G.V) (hz : z ∈ A.G.V)
    (hne : w ≠ z) :
    B.f w + B.f z ≤ B.f q + B.f t ∧
    (B.f w + B.f z = B.f q + B.f t → (w = q ∧ z = t) ∨ (w = t ∧ z = q)) := by
  by_cases hwq : w = q
  · subst w
    have ⟨le,eq⟩ := h.other z hz hne.symm
    exact ⟨add_le_add_right le _,fun he => Or.inl ⟨rfl,eq (add_left_cancel he)⟩⟩
  have ⟨le,eq⟩ := h.other w hw hwq
  by_cases hzq : z = q
  · subst z
    rw [add_comm (B.f w)]
    exact ⟨add_le_add_right le _,fun he => Or.inr ⟨eq (add_left_cancel he),rfl⟩⟩
  have hz' := (h.other z hz hzq).1
  constructor
  · linarith [h.above]
  · intro
    exfalso
    linarith [h.above]

lemma activeUpper (h : B.Peaks p q t) {v w z : I} (ha : A.G.Active v w z) :
    B.L (A.R v w z) ≤ B.L (A.R p q t) ∧
    (B.L (A.R v w z) = B.L (A.R p q t) →
      B.f v = B.f p ∧ ((w = q ∧ z = t) ∨ (w = t ∧ z = q))) := by
  have ⟨hz,hz'⟩ := mem_sdiff.mp ha.2.2
  have ⟨le,eq⟩ := h.pair (A.G.inside v ha.2.1) hz (fun he => hz' (he ▸ ha.2.1))
  have hr : 0 < A.ρ := lt_trans zero_lt_one A.one
  have lo := mul_le_mul_of_nonneg_left (h.low v ha.1) hr.le
  rw [B.first,B.first]
  constructor
  · linarith
  intro he
  exact ⟨mul_left_cancel₀ hr.ne' (by linarith),eq (by linarith)⟩

lemma topUpper (h : B.Peaks p q t) {v : I} (hv : v ∈ A.G.V) :
    B.L (A.Z v) ≤ B.L (A.Z p) ∧ (B.L (A.Z v) = B.L (A.Z p) → B.f v = B.f p) := by
  have hr : 0 < A.ρ := lt_trans zero_lt_one A.one
  rw [B.second,B.second]
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left (h.low v hv)
    (neg_nonpos.mpr hr.le)) A.pos.le,
    fun he => mul_left_cancel₀ (neg_ne_zero.mpr hr.ne') ((div_left_inj₀ A.pos.ne').mp he)⟩


/-- The last three rows are all strictly below the higher of the first two. -/
lemma clear (h : B.Peaks p q t) (d : D)
    (hx : B.L (A.R p q t) ≤ B.L d) (hz : B.L (A.Z p) ≤ B.L d) :
    A.E d = 0 := by
  have hr : 0 < A.ρ := lt_trans zero_lt_one A.one
  have hr' : 0 < 1 + A.ρ := add_pos zero_lt_one hr
  rw [B.first] at hx
  rw [B.second, div_le_iff₀ A.pos] at hz
  have hy : A.ρ * B.f q < B.L d * (1 + A.ρ) := by
    have h1 : (2 - A.ρ) * B.f q < B.L d := by
      nlinarith [h.below, mul_pos (sub_pos.mpr A.one)
        (sub_pos.mpr (h.below.trans h.above))]
    have h2 : (2 - A.ρ) * (1 + A.ρ) = A.ρ := by nlinarith [A.root]
    exact lt_of_eq_of_lt (by rw [mul_right_comm, h2]) (mul_lt_mul_of_pos_right h1 hr')
  by_contra he
  rcases B.extra d he with e | ⟨v,hv,e⟩ | ⟨v,hv,w,hw,e⟩
  · rw [e] at hy hz
    linarith [mul_lt_mul_of_pos_left (h.below.trans h.above) hr]
  · have l := mul_le_mul_of_nonneg_left (h.high v hv) hr.le
    exact (div_lt_iff₀ hr').mpr (lt_of_le_of_lt l hy) |>.ne e.symm
  · have aux : B.f w - A.ρ * B.f v + B.f p < B.L d := by
      linarith [h.high w hw,h.below,mul_le_mul_of_nonneg_left (h.low v hv) hr.le]
    have ht := mul_lt_mul_of_pos_left aux hr
    rw [eq_div_iff (add_pos hr A.pos).ne'] at e
    linarith

end Peaks
end Direction
end
end FourContact

#print axioms FourContact.Direction.Peaks.activeUpper
#print axioms FourContact.Direction.Peaks.topUpper
