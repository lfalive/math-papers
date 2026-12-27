import BFibre

open MeasureTheory Set Real
noncomputable section

namespace Bank

abbrev Point (j : ℕ) := Fin j → ℝ

def len {j : ℕ} (x : Point j) : ℝ := ∑ i, x i

structure Profile {j : ℕ} (τ : ℝ) (f : Point j → ℝ) : Prop where
  cont : Continuous f
  compact : HasCompactSupport f
  symm : ∀ (σ : Equiv.Perm (Fin j)) x, f (fun i => x (σ i)) = f x
  supp : ∀ x, f x ≠ 0 → (∀ i, 0 < x i) ∧ len x < τ

def energy {j : ℕ} (f : Point j → ℝ) := ∫ x, f x ^ 2

def T {n : ℕ} (f : Point (n+1) → ℝ) (x : Point n) : ℝ :=
  ∫ t : ℝ, f (Fin.cons t x)

def weight {j : ℕ} (τ : ℝ) (f : Point j → ℝ) (i : Fin j) (x : Point j) :=
  (τ - len x + (j:ℝ) * x i) * f x ^ 2

variable {j n : ℕ} {τ : ℝ}

lemma Profile.square_integrable {f : Point j → ℝ} (hf : Profile τ f) :
    Integrable (fun x => f x ^ 2) := by
  apply (hf.cont.pow 2).integrable_of_hasCompactSupport
  simp only [pow_two]
  exact HasCompactSupport.mul_right hf.compact

lemma Profile.weight {f : Point j → ℝ} (hf : Profile τ f) (i : Fin j) :
    Integrable (Bank.weight τ f i) := by
  have h : Continuous (Bank.weight τ f i) := by
    have hc := hf.cont
    unfold Bank.weight len
    fun_prop
  apply h.integrable_of_hasCompactSupport
  change HasCompactSupport (fun x : Point j => (τ - len x + j * x i) * f x ^ 2)
  simp only [pow_two]
  exact HasCompactSupport.mul_left (HasCompactSupport.mul_right hf.compact)

lemma same_weight {f : Point j → ℝ} (hf : Profile τ f) (i k : Fin j) :
    (∫ x, weight τ f i x) = ∫ x, weight τ f k x := by
  let σ := Equiv.swap k i
  have hy := volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)
  rw [← hy.integral_comp' (weight τ f k)]
  congr 1
  funext x
  change weight τ f i x = weight τ f k (fun a => x (σ a))
  unfold weight len
  rw [hf.symm,Equiv.sum_comp σ x]
  simp [σ]

lemma weight_average {f : Point j → ℝ} (hf : Profile τ f) (i : Fin j) :
    (∫ x, weight τ f i x) = τ * energy f := by
  have hp : (0:ℝ) < j := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  apply mul_left_cancel₀ hp.ne'
  calc
    _ = ∑ k : Fin j, ∫ x, weight τ f k x := by
      simp_rw [fun k => same_weight hf k i]
      simp
    _ = ∫ x, ∑ k : Fin j, weight τ f k x := by
      rw [integral_finsetSum _ (fun k _ => hf.weight k)]
    _ = ∫ x, (j:ℝ) * (τ * f x ^ 2) := by
      congr 1
      funext x
      unfold weight len
      rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
      ring
    _ = _ := by rw [integral_const_mul,integral_const_mul]; rfl

def append (n : ℕ) : ℝ × Point n ≃ᵐ Point (n+1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm

lemma append_apply (t : ℝ) (x : Point n) :
    append n (t,x) = Fin.cons t x := by
  unfold append
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  rfl

lemma append_vol (n : ℕ) : MeasurePreserving (append n) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _

end Bank
