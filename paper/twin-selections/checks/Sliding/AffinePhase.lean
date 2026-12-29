import PowerDigits
namespace Sliding

def Avoid (u v : ℝ) (s t : ℤ) (δ : ℝ) : Prop :=
  t = 0 ∧ s = 0 ∨ ∀ z : ℤ, δ < |u*t + v*s - z|

theorem aggregate (I : Finset ℕ) (e p c w : ℕ → ℤ) (u v δ : ℝ) (M : ℤ)
    (he : ∀ i ∈ I, |e i| ≤ 1) (h : ∀ i ∈ I, |u*p i+v-c i-M*w i| ≤ δ) :
    |u*↑(∑ i ∈ I,e i*p i)+v*↑(∑ i ∈ I,e i)-↑(∑ i ∈ I,e i*c i)-
      (M:ℝ)*↑(∑ i ∈ I,e i*w i)| ≤ I.card*δ := by
  have heq : u*↑(∑ i ∈ I,e i*p i)+v*↑(∑ i ∈ I,e i)-↑(∑ i ∈ I,e i*c i)-
      (M:ℝ)*↑(∑ i ∈ I,e i*w i) =
      ∑ i ∈ I, (e i:ℝ)*(u*p i+v-c i-M*w i) := by
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ I, δ := by
      apply Finset.sum_le_sum
      intro i hi
      have h1 : |(e i:ℝ)| ≤ 1 := by exact_mod_cast he i hi
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (h i hi)
    _ = _ := by simp

theorem incompatible {P S Z M W : ℤ} {u v δ : ℝ}
    (h : |u*P+v*S-Z-M*W| ≤ δ) (sep : ∀ j : ℤ, 1 ≤ |Z-j*M|)
    (hδ : δ < 1) (ha : Avoid u v S P δ) : False := by
  rcases ha with ⟨rfl,rfl⟩ | ha
  · have he : u*↑(0:ℤ)+v*↑(0:ℤ)-Z-M*W = -((Z-(-W)*M:ℤ):ℝ) := by push_cast; ring
    rw [he,abs_neg] at h
    have hs : (1:ℝ) ≤ |((Z-(-W)*M:ℤ):ℝ)| := by exact_mod_cast sep (-W)
    exact hδ.not_ge (hs.trans h)
  have he : u*P+v*S-Z-M*W = u*P+v*S-↑(Z+M*W) := by push_cast; ring
  rw [he] at h
  exact (ha (Z+M*W)).not_ge h

theorem both {P S T Z M W : ℤ} {u v δ : ℝ}
    (h : |u*P+v*S-Z-M*W| ≤ δ) (sep : ∀ j : ℤ, 1 ≤ |Z-j*M|)
    (hδ : δ < 1) (hp : Avoid u v S 0 δ) (hq : Avoid u v S T δ) :
    P ≠ 0 ∧ T-P ≠ 0 := by
  constructor
  · intro he
    subst P
    exact incompatible h sep hδ hp
  intro he
  rw [sub_eq_zero.mp he] at hq
  exact incompatible h sep hδ hq
end Sliding
#print axioms Sliding.aggregate
#print axioms Sliding.incompatible
#print axioms Sliding.both
