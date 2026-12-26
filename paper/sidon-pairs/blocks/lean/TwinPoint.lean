import CleanMove
import ThreeFour
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

def val (r : ι → ℕ) (x : ι → ℝ) (i : ι) (s : Bool) : ℝ := if s then r i - x i else x i
def pt (r f : ι → ℕ) (i : ι) (s : Bool) : ℕ := if s then r i - f i else f i

lemma val_flip (r : ι → ℕ) (x : ι → ℝ) (i : ι) (s : Bool) :
    val r x i (!s) = r i - val r x i s := by cases s <;> simp [val]

lemma pt_sum {r f : ι → ℕ} {i : ι} (h : f i ≤ r i) (s : Bool) :
    pt r f i s + pt r f i (!s) = r i := by cases s <;> simp [pt] <;> omega

lemma val_nat {r f : ι → ℕ} {x : ι → ℝ} {i : ι} (h : f i ≤ r i) (he : x i=f i) (s : Bool) :
    val r x i s = (pt r f i s : ℝ) := by
  cases s <;> simp [val,pt,he,Nat.cast_sub h]

lemma both {s t : Bool} (h : s ≠ t) : t = !s := by cases s <;> cases t <;> simp_all

lemma paired {i j : ι} (h : i ≠ j) (r : ι → ℕ) (b : Bool)
    {a d : ℝ} (ha : a ≠ 0) (c e : ℝ) :
    Pay (once {i,j}) (fun x =>
      a * val r x i false + d * val r x j b ≠ c ∧
      a * val r x j (!b) + d * val r x i true ≠ e) := by
  rw [once,sum_insert (by simpa using h),sum_singleton]
  cases b
  · apply (Pay.pair (b:=d) h ha c (a*r j+d*r i-e)).mono
    rintro x ⟨h1,h2⟩
    simp only [val,Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
    exact ⟨h1,fun t => h2 (by linarith)⟩
  · apply (Pay.pair (b:= -d) h ha (c-d*r j) (e-d*r i)).mono
    rintro x ⟨h1,h2⟩
    simp only [val,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
    exact ⟨fun t => h1 (by linarith),fun t => h2 (by linarith)⟩

lemma orientations (n : Index ι) (P : Bool → (ι → ℝ) → Prop) (d : ℕ)
    (h : ∀ s, Pay (d • n) (P s)) : Pay ((2*d) • n) (fun x => ∀ s, P s x) := by
  have ht := Pay.repeatN (univ : Finset Bool) (A := P) (fun s _ => h s)
  simpa using ht

#print axioms paired
#print axioms orientations
end
end JointGrid.Whole
