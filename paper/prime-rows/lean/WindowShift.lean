import WindowSieve
open Finset
namespace PrimeRows.Amplifier
variable {N H Y : ℕ} {T : Finset ℕ}
theorem timeshift {R : Type} [AddCommMonoid R] (ht : T ⊆ Ioc N (N+H))
    (b : ℕ → R) :
    (∑ n ∈ T, b n) = ∑ j ∈ Icc 1 H, if N+j ∈ T then b (N+j) else 0 := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun j _ => N+j) ?_ ?_ ?_ ?_
  · exact fun _ hj => (mem_filter.mp hj).2
  · exact fun _ _ _ _ he => Nat.add_left_cancel he
  · intro n hn
    obtain ⟨ha,hb⟩ := mem_Ioc.mp (ht hn)
    exact ⟨n-N,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by rwa [Nat.add_sub_of_le ha.le]⟩,
      Nat.add_sub_of_le ha.le⟩
  exact fun _ _ => rfl

theorem unit {z : ℂ} (hz : z ∈ grid Y) : ‖z‖ = 1 := by
  obtain ⟨m,hm,hz⟩ := mem_biUnion.mp hz
  have hp : 0 < m := (mem_Icc.mp hm).1
  exact ((mem_primitiveRoots hp).mp hz).norm'_eq_one hp.ne'

theorem shifted (S : Sharp) (hh : 1 ≤ H) (hy : 1 ≤ Y) (hY : Y^2 ≤ H)
    (ht : T ⊆ Ioc N (N+H)) (a : ℕ → ℂ) :
    (∑ z ∈ grid Y, ‖∑ n ∈ T, a n*z^n‖^2) ≤ 2*(H:ℝ)*∑ n ∈ T, ‖a n‖^2 := by
  let b (i : ℕ) := if N+i ∈ T then a (N+i) else 0
  have hr : (∑ n ∈ T, ‖a n‖^2) = ∑ j ∈ Icc 1 H, ‖b j‖^2 := by
    rw [timeshift ht (fun n => ‖a n‖^2)]
    exact sum_congr rfl fun j _ => by by_cases h : N+j ∈ T <;> simp [b,h]
  rw [hr]
  apply le_trans _ (initial S hh hy hY b)
  apply le_of_eq
  apply sum_congr rfl
  intro z hz
  have he : (∑ n ∈ T, a n*z^n) = z^N * ∑ j ∈ Icc 1 H, b j*z^j := by
    rw [timeshift ht (fun n => a n*z^n),mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases h : N+j ∈ T <;> simp [b,h,pow_add]; ring
  rw [he,norm_mul,norm_pow,unit hz,one_pow,one_mul]

#print axioms shifted
end PrimeRows.Amplifier
