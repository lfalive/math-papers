import SkyGuard
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

namespace RecamanSky
open Finset

variable {u : Path} {N K b t : ℕ}

/-- A large drawdown at time t freezes the running maximum for K steps. -/
def deep (u : Path) (K t : ℕ) : Prop := u t + K ≤ (top u t : ℤ)

instance (u : Path) (K t : ℕ) : Decidable (deep u K t) := by
  unfold deep
  infer_instance

def dips (u : Path) (N K : ℕ) : Finset ℕ := (range N).filter (deep u K)

theorem deep_stops (P : Play u N) (h : deep u K t) :
    top u (min N (t+K)) ≤ top u t := by
  unfold deep at h
  refine top_le.mpr fun i hi => ?_
  by_cases ht : i ≤ t
  · exact le_top ht
  · have := P.walk.bound (s := t) (t := i) (by omega) (by omega)
    omega

/-- Sliding K-step windows telescope. A window starting in a deep dip
contributes zero, and every other window contributes at most R(K). -/
theorem sliding (P : Play u N) (K : ℕ) :
    K*top u N + (dips u N K).card*R K ≤ N*R K + K*K := by
  let m := fun i => top u (min N i)
  have hpt : ∀ i ∈ range N, m (K+i) + (if deep u K i then R K else 0) ≤ m i + R K := by
    intro i hi
    rw [mem_range] at hi
    simp only [m, min_eq_right hi.le]
    split
    next h =>
      rw [Nat.add_comm K i]
      exact Nat.add_le_add_right (deep_stops P h) _
    next => exact (Nat.add_zero _).le.trans (P.increment hi.le (by omega) (by omega))
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib,sum_add_distrib, ← sum_filter] at hsum
  simp only [sum_const, card_range] at hsum
  simp at hsum
  have hid : ∑ i ∈ range K, m i + ∑ i ∈ range N, m (K+i) =
      ∑ i ∈ range N, m i + K*top u N := by
    rw [← sum_range_add,Nat.add_comm K N,sum_range_add]
    simp [m]
  have hb : ∑ i ∈ range K, m i ≤ K*K := by
    calc
      _ ≤ ∑ _i ∈ range K, K := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_range] at hi
        exact (P.top_bound (min_le_left N i)).trans (by omega)
      _ = _ := by simp
  change (∑ i ∈ range N, m (K+i)) + (dips u N K).card*R K ≤ (∑ i ∈ range N, m i) + N*R K at hsum
  omega

/-- An integer grid approximation avoids any analytic assumptions about R. -/
theorem best_block (D : ℕ) :
    ∃ K > 0, ∃ A, D*R K ≤ A*K ∧ ∀ N, A*N ≤ D*R N + N := by
  classical
  have he : ∃ A : ℕ, ∃ K > 0, D*R K ≤ A*K := ⟨D*R 1,1,by decide,by simp⟩
  obtain ⟨K,hk,ha⟩ := Nat.find_spec he
  refine ⟨K,hk,Nat.find he,ha,fun n => ?_⟩
  by_contra! hn
  have hp : 0 < Nat.find he := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,zero_mul] at hn
    omega
  have hn' : 0 < n := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hn
    omega
  exact Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega)
    ⟨n,hn',by rw [Nat.sub_mul,one_mul]; omega⟩

def PositiveRate : Prop := ∃ b : ℕ, 0 < b ∧ ∀ n, n ≤ b*R n

theorem sparse_dips (hb : ∀ n, n ≤ b*R n) :
    ∃ K > 0, ∃ C : ℕ, ∀ (u : Path) (N : ℕ), Play u N → R N ≤ (u N).toNat →
      8*b*(dips u N K).card ≤ N+C := by
  let D := 8*b*b
  obtain ⟨K,hk,A,hak,ha⟩ := best_block D
  refine ⟨K,hk,D*K,fun u N P he => ?_⟩
  have hr : R N ≤ top u N := by
    have := le_top (u := u) (le_refl N)
    omega
  let F := (dips u N K).card
  have h₁ : K*(A*N) ≤ K*(D*top u N + N) := Nat.mul_le_mul_left K
    ((ha N).trans (Nat.add_le_add_right (Nat.mul_le_mul_left D hr) _))
  have h₂ : D*(K*top u N+F*R K) ≤ D*(N*R K+K*K) :=
    Nat.mul_le_mul_left D (sliding P K)
  have h₃ := Nat.mul_le_mul_left N hak
  have h₄ : K*(8*b*F) ≤ D*(F*R K) := by
    calc
      _ = 8*b*F*K := by ring
      _ ≤ 8*b*F*(b*R K) := Nat.mul_le_mul_left _ (hb K)
      _ = _ := by unfold D; ring
  apply Nat.le_of_mul_le_mul_left _ hk
  change K*(8*b*F) ≤ K*(N+D*K)
  linarith only [h₁,h₂,h₃,h₄]

#print axioms sliding
#print axioms best_block
#print axioms sparse_dips

end RecamanSky
