import BWeighted

open MeasureTheory Real Set
noncomputable section
namespace Bank

/-- A compactly supported probability density away from zero. -/
structure Mark (g : ℝ → ℝ) : Prop where
  cont : Continuous g
  nn : ∀ t, 0 ≤ g t
  supp : ∃ z U : ℝ, 0 < z ∧ ∀ t, g t ≠ 0 → z ≤ t ∧ t ≤ U
  one : (∫ t, g t) = 1

def atom (g : ℝ → ℝ) (j : ℕ) (x : Point j) : ℝ := ∏ i, g (x i)
def moment (g : ℝ → ℝ) := ∫ t, t * g t ^ 2
def mean (g : ℝ → ℝ) := ∫ t, t * g t
def normSq (g : ℝ → ℝ) := ∫ t, g t ^ 2
def load (g : ℝ → ℝ) (j : ℕ) := ∫ x, len x * atom g j x ^ 2

variable {g : ℝ → ℝ} {j : ℕ}

lemma Mark.pos (h : Mark g) {t : ℝ} (ht : g t ≠ 0) : 0 < t := by
  obtain ⟨z,U,hz,H⟩ := h.supp
  exact hz.trans_le (H t ht).1

lemma Mark.compact (h : Mark g) : HasCompactSupport g := by
  obtain ⟨z,U,_,H⟩ := h.supp
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=z) (b:=U)) H

lemma Mark.atom_cont (h : Mark g) (j : ℕ) : Continuous (atom g j) := by
  have hc := h.cont
  unfold atom
  fun_prop

lemma atom_ne {x : Point j} (hx : atom g j x ≠ 0) (i : Fin j) : g (x i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i)

lemma Mark.atom_compact (h : Mark g) (j : ℕ) : HasCompactSupport (atom g j) := by
  obtain ⟨z,U,_,H⟩ := h.supp
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi (fun _ : Fin j => isCompact_Icc (a:=z) (b:=U)))
  intro x hx i _
  exact H _ (atom_ne hx i)

lemma Mark.atom_sq (h : Mark g) (j : ℕ) : Integrable (fun x => atom g j x ^ 2) := by
  apply ((h.atom_cont j).pow 2).integrable_of_hasCompactSupport
  simp only [pow_two]
  exact (h.atom_compact j).mul_right

lemma Mark.single (h : Mark g) (i : Fin j) :
    Integrable (fun x => x i * atom g j x ^ 2) := by
  apply ((continuous_apply i).mul ((h.atom_cont j).pow 2)).integrable_of_hasCompactSupport
  simp only [pow_two]
  exact (h.atom_compact j).mul_right.mul_left

lemma Mark.len_int (h : Mark g) (j : ℕ) :
    Integrable (fun x => len x * atom g j x ^ 2) := by
  have hc : Continuous (@len j) := by unfold len; fun_prop
  apply (hc.mul ((h.atom_cont j).pow 2)).integrable_of_hasCompactSupport
  simp only [pow_two]
  exact (h.atom_compact j).mul_right.mul_left

lemma energy_atom (g : ℝ → ℝ) (j : ℕ) :
    energy (atom g j) = normSq g ^ j := by
  unfold energy atom
  simp_rw [← Finset.prod_pow]
  simpa only [Fintype.card_fin] using!
    (integral_fintype_prod_eq_pow (ι:=Fin j) (μ:=volume) (fun t => g t ^ 2))

lemma flat (g : ℝ → ℝ) (t : ℝ) (x : Point j) :
    atom g (j+1) (Fin.cons t x) = g t * atom g j x := by
  simp [atom,Fin.prod_univ_succ]

lemma single_eq (g : ℝ → ℝ) (j : ℕ) (i : Fin (j+1)) :
    (∫ x, x i * atom g (j+1) x ^ 2) = moment g * normSq g ^ j := by
  let f (a : Fin (j+1)) (y : ℝ) := (if i = a then y else 1) * g y ^ 2
  have hf (x : Point (j+1)) :
      (∏ a, f a (x a)) = x i * atom g (j+1) x ^ 2 := by
    unfold f atom
    rw [Finset.prod_mul_distrib,Finset.prod_pow]
    simp
  have hk (a : Fin (j+1)) : (∫ y, f a y) = if i = a then moment g else normSq g := by
    by_cases h : i = a <;> simp [f,h,moment,normSq]
  have hp : (∫ x : Point (j+1), ∏ a, f a (x a)) = ∏ a, ∫ y, f a y :=
    integral_fintype_prod_eq_prod (μ:=fun _ => volume) f
  simp_rw [hf,hk] at hp
  rw [hp,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [ite_eq_left rfl,Finset.prod_congr (s₂:=Finset.univ.erase i) rfl
    (g:=fun _ => normSq g) (fun a ha => ite_eq_right (Ne.symm (Finset.mem_erase.mp ha).1))]
  simp [Finset.card_erase_of_mem]

lemma load_succ (h : Mark g) (j : ℕ) :
    load g (j+1) = (j+1:ℝ) * (moment g * normSq g ^ j) := by
  unfold load len
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => h.single i)]
  simp [single_eq g]

lemma load_zero (g : ℝ → ℝ) : load g 0 = 0 := by simp [load,len]

end Bank
