import SupportTable
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1200000

namespace FourStack
variable (S : Four)


def dips : Prop := ∀ θ, R S 1 θ < R S 0 θ ∧ R S 1 θ < R S 2 θ

theorem interior (h : dips S) (θ : ℝ) (i : ℕ) (hi : i = 0 ∨ i = 2) :
    L S (i+1) θ + R S 1 θ * S.h (i+1) < U S i θ + R S 1 θ * S.h i ∧
    U S i θ + R S 1 θ * S.h i < U S (i+1) θ + R S 1 θ * S.h (i+1) +
      (U S i θ - L S i θ) := by
  have hi' : i < 3 := by omega
  have h0 := sub_pos.mpr (S.inc i hi')
  have h1 := sub_pos.mpr (S.inc 1 (by decide))
  have hl : L S 1 θ ≤ U S 1 θ := (bounds S _ _ _ (upper S 1 θ)).1
  have hu : L S 2 θ ≤ U S 2 θ := (bounds S _ _ _ (lower S 2 θ)).2
  have hn : 0 ≤ R S 1 θ + R S 1 (θ+Real.pi) := by
    rw [Ropp]
    change 0 ≤ (U S 1 θ - L S 2 θ) / (S.h 2 - S.h 1) +
      (U S 2 θ - L S 1 θ) / (S.h 2 - S.h 1)
    rw [←add_div]
    exact div_nonneg (by linarith) h1.le
  have aux (a : ℝ) : R S 1 a < R S i a := by
    rcases hi with rfl|rfl
    · exact (h a).1
    · exact (h a).2
  have hg : R S 1 θ * (S.h (i+1)-S.h i) < U S i θ - L S (i+1) θ :=
    (lt_div_iff₀ h0).mp (aux θ)
  have hb : -R S 1 θ < R S i (θ+Real.pi) := by linarith [aux (θ+Real.pi)]
  rw [Ropp] at hb
  have he := (lt_div_iff₀ h0).mp hb
  constructor <;> linarith only [hg,he]

theorem ends (θ : ℝ) :
    U S 0 θ = f θ S.left ∧ L S 0 θ = f θ S.left ∧
    U S 3 θ = f θ S.right ∧ L S 3 θ = f θ S.right := by
  have a := upper S 0 θ
  have b := lower S 0 θ
  have c := upper S 3 θ
  have d := lower S 3 θ
  simp only [levels, S.first,S.last,image_singleton,mem_singleton] at a b c d
  exact ⟨a,b,c,d⟩

def leftTarget (θ : ℝ) := f θ S.left + R S 1 θ * (S.h 0-S.h 1)
def rightTarget (θ : ℝ) := f θ S.right + R S 1 θ * (S.h 3-S.h 2)

theorem inside (h : dips S) (θ : ℝ) :
    (L S 1 θ < leftTarget S θ ∧ leftTarget S θ < U S 1 θ) ∧
    (L S 2 θ < rightTarget S θ ∧ rightTarget S θ < U S 2 θ) := by
  have h0 := interior S h θ 0 (.inl rfl)
  have h2 := interior S h θ 2 (.inr rfl)
  obtain ⟨a,b,c,d⟩ := ends S θ
  unfold leftTarget rightTarget
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [a,b,c,d,h0.1,h0.2,h2.1,h2.2]

theorem meeting (θ : ℝ) : U S 1 θ + R S 1 θ*S.h 1 = L S 2 θ + R S 1 θ*S.h 2 := by
  have e : R S 1 θ * (S.h 2 - S.h 1) = U S 1 θ - L S 2 θ :=
    (div_mul_cancel₀ _ (sub_pos.mpr (S.inc 1 (by decide))).ne')
  linarith

#print axioms inside
#print axioms meeting
end FourStack
end
end OddProjectionResearch
