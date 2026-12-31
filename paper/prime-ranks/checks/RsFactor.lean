import RsCRT

open Finset
namespace RankSieve

abbrev Bans := ℕ → Finset ℕ

def Legal (P : Finset ℕ) (E : Bans) :=
  ∀ p ∈ P, Nat.Prime p ∧ E p ⊆ range p ∧ 2*(E p).card < p

def odds (E : Bans) (p : ℕ) : ℚ := ((E p).card:ℚ)/(p-(E p).card:ℚ)

def centered (E : Bans) (p x : ℕ) : ℚ := if x∈E p then -1 else odds E p

variable {P : Finset ℕ} {E : Bans} {p : ℕ}

theorem factor_bounds (h : Legal P E) (hp : p∈P) :
    0 ≤ odds E p ∧ odds E p ≤ 1 := by
  have hx : (2:ℚ)*(E p).card < p := by exact_mod_cast (h p hp).2.2
  have hn := Nat.cast_nonneg (α:=ℚ) (E p).card
  have hd : 0 < (p:ℚ)-(E p).card := by linarith
  exact ⟨div_nonneg hn hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩

theorem centered_bound (h : Legal P E) (hp : p∈P) (x : ℕ) :
    |centered E p x| ≤ 1 := by
  unfold centered
  split
  · simp
  obtain ⟨h1,h2⟩ := factor_bounds h hp
  rwa [abs_of_nonneg h1]

theorem centered_zero (h : Legal P E) (hp : p∈P) :
    (∑ x∈range p, centered E p x) = 0 := by
  have h1 : ∀ x, centered E p x =
      odds E p - (1+odds E p) * (if x∈E p then 1 else 0) := by
    intro x
    unfold centered
    split <;> ring
  have he : (range p).filter (fun i => i ∈ E p) = E p := by
    exact Subset.antisymm (fun _ hx => (mem_filter.mp hx).2) (fun _ hx =>
      mem_filter.mpr ⟨(h p hp).2.1 hx,hx⟩)
  simp_rw [h1]
  rw [sum_sub_distrib,←mul_sum,sum_boole,he,sum_const,card_range,nsmul_eq_mul]
  have hn : (E p).card < p := by have := (h p hp).2.2;omega
  have hd : (p:ℚ)-(E p).card ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hn)).ne'
  unfold odds
  field_simp
  ring

theorem centered_square (h : Legal P E) (hp : p∈P) :
    (∑ x∈range p, centered E p x * centered E p x) = p * odds E p := by
  have h1 : ∀ x, centered E p x * centered E p x =
      (odds E p-1)*centered E p x + odds E p := by
    intro x
    unfold centered
    split <;> ring
  simp_rw [h1]
  rw [sum_add_distrib,←mul_sum,centered_zero h hp,mul_zero,zero_add,
    sum_const,card_range,nsmul_eq_mul]

end RankSieve

#print axioms RankSieve.factor_bounds
#print axioms RankSieve.centered_bound
#print axioms RankSieve.centered_zero
#print axioms RankSieve.centered_square
