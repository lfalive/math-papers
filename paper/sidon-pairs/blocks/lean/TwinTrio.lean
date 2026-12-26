import TwinPoint
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

def sign (s : Bool) : ℝ := if s then -1 else 1
def shift (i : ℕ) (s : Bool) : ℝ := if s then i else 0

lemma aff (r : ι → ℕ) (x : ι → ℝ) (i : ι) (s : Bool) :
    val r x i s = sign s*x i + shift (r i) s := by
  cases s <;> simp [sign,shift,val]; ring

lemma three_pay_aux {i j k : ι} (h : i ≠ j) (g : i ≠ k) (l : j ≠ k) (r : ι → ℕ)
    (s t b : Bool) (a d e : ℝ) :
    Pay (once {i,j,k}) (fun x =>
      val r x i s + a * val r x j t ≠ d * val r x k b + e) := by
  let u := fun m => if m=i then sign s else if m=j then a * sign t else -d * sign b
  have hu : u i ≠ 0 := by cases s <;> norm_num [u,sign]
  have hm := Pay.linear (S := {i,j,k}) (mem_insert_self _ _) hu
    (e - shift (r i) s - a*shift (r j) t + d*shift (r k) b)
  apply hm.mono
  intro x hx he
  apply hx
  simp [u,h,g,l,h.symm,g.symm,l.symm]
  simp only [aff] at he
  linarith

def Trio (V : Finset ℕ) (m : ℕ) (u v w : ℝ) :=
  (∀ a ∈ V, u + v ≠ w + a) ∧ u + v ≠ w+w ∧ u+w ≠ v+(m-w)

def AllSides (V : Finset ℕ) (r : ι → ℕ) (i j k : ι) (x : ι → ℝ) :=
  ∀ s t b, Trio V (r k) (val r x i s) (val r x j t) (val r x k b)

theorem paySides {i j k : ι} (h : i ≠ j) (g : i ≠ k) (l : j ≠ k) (r : ι → ℕ)
    (V : Finset ℕ) :
    Pay ((8*(V.card+2)) • once {i,j,k}) (AllSides V r i j k) := by
  rw [show 8*(V.card+2)=2*(2*(2*(V.card+2))) by omega]
  unfold AllSides
  apply orientations
  intro s
  apply orientations
  intro t
  apply orientations
  intro b
  have e := Pay.all (p := fun _ => once {i,j,k})
    (A := fun (w : ℕ) (x : ι → ℝ) => val r x i s+1*val r x j t ≠ 1*val r x k b+(w:ℝ))
    V (fun w _ => three_pay_aux h g l r s t b 1 1 w)
  rw [sum_const] at e
  have z := (e.and (three_pay_aux h g l r s t b 1 2 0)).and
    (three_pay_aux h g l r s t b (-1) (-2) (r k:ℝ))
  rw [←succ_nsmul,←succ_nsmul] at z
  apply z.mono
  rintro x ⟨⟨h1,h2⟩,h3⟩
  refine ⟨?_,fun he => h2 (by linarith),fun he => h3 (by linarith)⟩
  simpa using h1

theorem swapSides {i j k : ι} {r : ι → ℕ} {V : Finset ℕ} {x : ι → ℝ}
    (h : AllSides V r i j k x) : AllSides V r j i k x := by
  intro s t b
  obtain ⟨ha,hb,_⟩ := h t s b
  have hc := (h t s (!b)).2.2
  rw [val_flip] at hc
  exact ⟨fun a hw he => ha a hw (by linarith),fun he => hb (by linarith),
    fun he => hc (by linarith)⟩

#print axioms paySides
#print axioms swapSides
end
end JointGrid.Whole
