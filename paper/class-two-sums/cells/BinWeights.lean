import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The finite part of the D5 weights. A digit 2k represents a principal prime
with scaled exponent in (k,k+1]. The digit 2k+1 is nonprincipal. A row is
a multiset of required digits and an integer coefficient in units 1/100000.
-/

namespace OddCells

abbrev Word := List ℕ
abbrev Row := Word × ℤ

def top (a : Word) : ℕ := (a.map fun z => z/2+1).sum

def count (a w : Word) : ℕ :=
  ∏ z ∈ a.toFinset, Nat.choose (w.count z) (a.count z)

/-- Structural support check for either coefficient table. -/
def supports (L : ℕ) (r : Row) : Bool :=
  decide (0 < r.1.length ∧ r.1.length ≤ 4 ∧ r.1.all (4 ≤ ·) ∧
    top r.1 ≤ L ∧ r.2 ≠ 0 ∧ r.2.natAbs ≤ 100000 ∧
    (r.1.length ≠ 1 ∨ r.1.headD 0 % 2 = 0 ∨ r.2 < 0))

def contribution (w : Word) (r : Row) : ℤ :=
  r.2 * (count r.1 w : ℤ)

def raw (rows : List Row) (w : Word) : ℤ :=
  100000 + (rows.map (contribution w)).sum

noncomputable def weight (rows : List Row) (w : Word) : ℝ :=
  (raw rows w : ℝ) / 100000

/-- The annulus only needs a lower bound on the sum of bin upper ends. -/
def Good (w : Word) : Prop :=
  w.length = 1 ∨ (w.length = 2 ∧ ∀ z ∈ w, z%2 = 1)

instance (w : Word) : Decidable (Good w) := by
  unfold Good
  infer_instance

theorem count_pos_iff (a w : Word) : 0 < count a w ↔ a.Subperm w := by
  rw [List.subperm_iff_count]
  constructor
  · intro h z
    by_contra hlt
    have hh := Nat.lt_of_not_ge hlt
    have hz : z ∈ a.toFinset := List.mem_toFinset.mpr
      (List.count_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hh))
    have : count a w = 0 := Finset.prod_eq_zero hz (Nat.choose_eq_zero_of_lt hh)
    omega
  · intro h
    exact Finset.prod_pos fun z _ => Nat.choose_pos (h z)

theorem count_forces_shorter {L : ℕ} {r : Row} {w : Word}
    (hs : supports L r) (hL : L < top w) (hc : 0 < count r.1 w) :
    0 < r.1.length ∧ r.1.length < w.length := by
  have hr := of_decide_eq_true hs
  refine ⟨hr.1, ?_⟩
  by_contra! h
  have he : top r.1 = top w :=
    (((count_pos_iff _ _).mp hc).perm_of_length_le h).map (fun z => z/2+1) |>.sum_eq
  exact (not_le_of_gt hL) (he ▸ hr.2.2.2.1)

theorem good_row_nonpos {L : ℕ} {r : Row} {w : Word}
    (hs : supports L r) (hL : L < top w) (hg : Good w) :
    contribution w r ≤ 0 := by
  by_cases h : count r.1 w = 0
  · simp [contribution,h]
  have hc := Nat.pos_of_ne_zero h
  obtain ⟨h₁,h₂⟩ := count_forces_shorter hs hL hc
  rcases hg with hlen | ⟨hlen, hall⟩
  · omega
  have hone : r.1.length = 1 := by omega
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp hone
  have hz' : z ∈ w := ((count_pos_iff _ _).mp hc).subset (by simp [hz])
  have hh : r.1.headD 0 % 2 = 1 := by simpa [hz] using hall z hz'
  have hsign := (of_decide_eq_true hs).2.2.2.2.2.2
  have hr : r.2 ≤ 0 := by omega
  exact mul_nonpos_of_nonpos_of_nonneg hr (Int.natCast_nonneg _)

theorem raw_good {L : ℕ} {rows : List Row} {w : Word}
    (hs : rows.all (supports L)) (hL : L < top w) (hg : Good w) :
    raw rows w ≤ 100000 := by
  induction rows with
  | nil => simp [raw]
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hs
    specialize ih hs.2
    have hn := good_row_nonpos hs.1 hL hg
    simp only [raw,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem good_weight {L : ℕ} {rows : List Row} {w : Word}
    (hs : rows.all (supports L)) (hL : L < top w) (hg : Good w) :
    weight rows w ≤ 1 := by
  unfold weight
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 100000), one_mul]
  exact_mod_cast raw_good hs hL hg

noncomputable def correction (rows : List Row) (w : Word) : ℝ :=
  if Good w then 0 else max (weight rows w) 0

theorem pointwise {L : ℕ} {rows : List Row} {w : Word}
    (hs : rows.all (supports L)) (hL : L < top w) :
    weight rows w - correction rows w ≤ if Good w then (1:ℝ) else 0 := by
  by_cases h : Good w
  · simpa [correction,h] using good_weight hs hL h
  · simp [correction,h]

theorem count_lower {I : Type*} {L : ℕ} {rows : List Row} (s : Finset I)
    (word : I → Word) (hs : rows.all (supports L))
    (hL : ∀ i ∈ s, L < top (word i)) :
    (∑ i ∈ s, weight rows (word i)) - (∑ i ∈ s, correction rows (word i)) ≤
      (↑(s.filter (fun i => Good (word i))).card : ℝ) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_boole]
  exact Finset.sum_le_sum fun i hi => pointwise hs (hL i hi)

/-- Product class in the ordinary class group of order two. -/
def nonprincipal (w : Word) : ℕ := (w.map (fun z => z % 2)).sum

def Shape (w : Word) : Prop :=
  (∃ x, w = [x] ∧ x % 2 = 0) ∨
    ∃ x y, w = [x,y] ∧ x % 2 = 1 ∧ y % 2 = 1

theorem shape_iff {w : Word} (hp : Even (nonprincipal w)) : Shape w ↔ Good w := by
  constructor
  · rintro (⟨x,rfl,_⟩ | ⟨x,y,rfl,hx,hy⟩)
    · exact .inl rfl
    · exact .inr ⟨rfl,by simp [hx,hy]⟩
  · rintro (h | ⟨h,ha⟩)
    · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h
      obtain ⟨n,hn⟩ := hp
      simp [nonprincipal] at hn
      exact .inl ⟨x,rfl,by omega⟩
    · cases w with
      | nil => simp at h
      | cons x w =>
        obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (by simpa using h : w.length = 1)
        exact .inr ⟨x,y,rfl,ha x (by simp), ha y (by simp)⟩

def bottom (w : Word) : ℕ := (w.map (·/2)).sum

theorem endpoints (w : Word) : top w = bottom w + w.length := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    simp only [top,bottom,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem bottom_rough {w : Word} (h : ∀ z ∈ w, 4 ≤ z) : 2*w.length ≤ bottom w := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons z w ih =>
    have hz := h z (by simp)
    specialize ih (fun u hu => h u (by simp [hu]))
    simp only [bottom,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

/-- Positive-volume bad words have 2 to 15 factors and a strictly interior slice. -/
theorem bad_length {w : Word} (h : ∀ z ∈ w, 4 ≤ z) (hb : bottom w < 32)
    (ht : 32 < top w) (hg : ¬Good w) :
    2 ≤ w.length ∧ w.length ≤ 15 ∧ 1 ≤ 32 - bottom w ∧ 32 - bottom w < w.length := by
  have h1 : w.length ≠ 1 := fun h => hg (.inl h)
  have h2 := endpoints w
  have h3 := bottom_rough h
  omega

theorem row_bounds {L : ℕ} {rows : List Row} (hs : rows.all (supports L))
    {r : Row} (hr : r ∈ rows) :
    1 ≤ r.1.length ∧ r.1.length ≤ 4 ∧ (∀ z ∈ r.1, 4 ≤ z) ∧ top r.1 ≤ L ∧
    r.2 ≠ 0 ∧ r.2.natAbs ≤ 100000 := by
  have hx := of_decide_eq_true (List.all_eq_true.mp hs r hr)
  rcases hx with ⟨h1,h2,h3,h4,h5,h6,_⟩
  exact ⟨h1,h2,fun z hz => of_decide_eq_true (List.all_eq_true.mp h3 z hz),h4,h5,h6⟩

end OddCells
