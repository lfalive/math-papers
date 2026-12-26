import Grid
open Finset

namespace JointGrid
noncomputable section
variable {I : Type*}

def alone (s : Finset I) (c d : I → ℤ) := s.filter fun i => c i ≠ 0 ∧ d i = 0
def shared (s : Finset I) (c d : I → ℤ) := s.filter fun i => c i ≠ 0 ∧ d i ≠ 0

def enough (s : Finset I) (c d : I → ℤ) (a b : ℕ) : Prop :=
  (alone s c d).card < a ∧ (alone s d c).card < b ∧
    (alone s c d).card+(alone s d c).card+(shared s c d).card+3 ≤ a+b

instance (s : Finset I) (c d : I → ℤ) (a b : ℕ) : Decidable (enough s c d a b) := by
  unfold enough
  infer_instance

lemma univariate (s : Finset I) (c d r : I → ℤ) (A : Finset ℕ) :
    ∃ U : Finset ℝ, A.card ≤ U.card+(alone s c d).card ∧
      ∀ x ∈ U, (∃ a ∈ A, (a:ℝ)=x) ∧
        ∀ i ∈ alone s c d, (c i:ℝ)*x ≠ (r i:ℝ) := by
  classical
  let F := (alone s c d).image fun i => (r i:ℝ)/c i
  let V := A.image fun a : ℕ => (a:ℝ)
  have he : V.card=A.card := card_image_of_injective A (Nat.cast_injective (R:=ℝ))
  refine ⟨V \ F,?_,?_⟩
  · have h : V.card ≤ (V \ F).card + F.card := card_le_card_sdiff_add_card
    have hf : F.card ≤ (alone s c d).card := card_image_le
    omega
  intro x hx
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hx
  refine ⟨mem_image.mp hv,?_⟩
  intro i hi eq
  have h0 : (c i:ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mem_filter.mp hi).2.1
  apply hn
  exact mem_image.mpr ⟨i,hi,(div_eq_iff h0).mpr (by linarith)⟩

theorem avoid_affine (s : Finset I) (c d r : I → ℤ) (A B : Finset ℕ)
    (hn : ∀ i ∈ s, c i ≠ 0 ∨ d i ≠ 0)
    (hc : enough s c d A.card B.card) :
    ∃ a ∈ A, ∃ b ∈ B, ∀ i ∈ s, c i*(a:ℤ)+d i*(b:ℤ) ≠ r i := by
  classical
  obtain ⟨U,hU,hx⟩ := univariate s c d r A
  obtain ⟨V,hV,hy⟩ := univariate s d c r B
  obtain ⟨ha,hb,hc⟩ := hc
  let m (i : I) := -(d i:ℝ)/(c i:ℝ)
  let t (i : I) := (r i:ℝ)/(c i:ℝ)
  have hm (i) (hi : i ∈ shared s c d) : m i ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr (mem_filter.mp hi).2.2))
      (Int.cast_ne_zero.mpr (mem_filter.mp hi).2.1)
  obtain ⟨x,hxu,y,hyv,he⟩ := avoid_lines U V _ m t hm (card_pos.mp (by omega))
    (card_pos.mp (by omega)) (by omega)
  obtain ⟨⟨a,ha',rfl⟩,hu⟩ := hx x hxu
  obtain ⟨⟨b,hb',rfl⟩,hv⟩ := hy y hyv
  refine ⟨a,ha',b,hb',?_⟩
  intro i hi heq
  have hf : (c i:ℝ)*a+(d i:ℝ)*b = (r i:ℝ) := by exact_mod_cast heq
  by_cases hc0 : c i = 0
  · exact hv i (mem_filter.mpr ⟨hi,(hn i hi).resolve_left (not_not.mpr hc0),hc0⟩)
      (by simpa [hc0] using hf)
  by_cases hd0 : d i = 0
  · exact hu i (mem_filter.mpr ⟨hi,hc0,hd0⟩) (by simpa [hd0] using hf)
  apply he i (mem_filter.mpr ⟨hi,hc0,hd0⟩)
  have hn0 := Int.cast_ne_zero (α:=ℝ) |>.mpr hc0
  dsimp [m,t]
  field_simp
  linarith

#print axioms avoid_affine
end
end JointGrid
