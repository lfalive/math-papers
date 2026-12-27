import KExist
import KFinite
import KEventual

namespace Kimberling
open Filter Topology

def Fluctuates (u : ℕ → ℝ) : Prop :=
  ∀ R : ℝ, ∀ N : ℕ, (∃ n ≥ N, R ≤ u n) ∧ (∃ n ≥ N, u n ≤ -R)

theorem large_values (S : System) {s : ℝ} (hs : 0 < s) (h : LongBlocks S s) (R : ℝ) (N : ℕ) :
    (∃ n ≥ N, Above S n R) ∧ (∃ n ≥ N, Below S n R) := by
  obtain ⟨c,hc,hb⟩ := h 10 (by norm_num)
  have ht : Tendsto (fun M : ℝ => c*M^s) atTop atTop :=
    (tendsto_rpow_atTop hs).const_mul_atTop hc
  obtain ⟨M,⟨⟨i,hi,_,h1⟩,⟨j,hj,_,h2⟩⟩,hM,hr⟩ :=
    (hb.and ((eventually_ge_atTop (10*(N : ℝ))).and (ht.eventually (eventually_ge_atTop R)))).exists
  have h3 := h1 0 (Nat.zero_le _)
  have h4 := h2 0 (Nat.zero_le _)
  rw [Nat.add_zero] at h3 h4
  have hi' : N ≤ i := by exact_mod_cast (show (N : ℝ) ≤ i by linarith)
  have hj' : N ≤ j := by exact_mod_cast (show (N : ℝ) ≤ j by linarith)
  exact ⟨⟨i,hi',hr.trans h3.1,hr.trans h3.2.1,hr.trans h3.2.2⟩,
    ⟨j,hj',h4.1.trans (neg_le_neg hr),h4.2.1.trans (neg_le_neg hr),
      h4.2.2.trans (neg_le_neg hr)⟩⟩

theorem fluctuations_of_blocks (S : System) {s : ℝ} (hs : 0 < s) (h : LongBlocks S s) :
    Fluctuates (da S) ∧ Fluctuates (db S) ∧ Fluctuates (dc S) := by
  refine ⟨?_,?_,?_⟩ <;> intro R N <;>
    obtain ⟨⟨i,hi,h1⟩,⟨j,hj,h2⟩⟩ := large_values S hs h R N
  · exact ⟨⟨i,hi,h1.1⟩,⟨j,hj,h2.1⟩⟩
  · exact ⟨⟨i,hi,h1.2.1⟩,⟨j,hj,h2.2.1⟩⟩
  · exact ⟨⟨i,hi,h1.2.2⟩,⟨j,hj,h2.2.2⟩⟩

/-- Analytic and combinatorial implication of the independently checked finite moment. -/
theorem simultaneous {z : ℂ} (hf : FiniteWitness canonical z) (S : System) :
    LongBlocks S z.re ∧ Fluctuates (da S) ∧ Fluctuates (db S) ∧ Fluctuates (dc S) := by
  rw [system_unique S canonical]
  have hn := hf.2.1
  have h := witness_of_finite canonical hf
  have b := long_blocks canonical h (by linarith)
  exact ⟨b,fluctuations_of_blocks canonical h.1 b⟩

theorem greedy_deviations {z : ℂ} (hf : FiniteWitness canonical z)
    (a b c : ℕ → ℕ) (ha : a 0 = 1) (hb : b 0 = 2) (hc : c 0 = 3)
    (h : ∀ n : ℕ,
      let used (x : ℕ) : Prop := ∃ i ≤ n, x = a i ∨ x = b i ∨ x = c i
      IsLeast {k : ℕ | 2 * b n ≤ k ∧ ¬ used k} (a (n + 1)) ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ ¬ used k ∧ k ≠ a (n + 1)} (b (n + 1)) ∧
      c (n + 1) = a (n + 1) + b (n + 1)) :
    Fluctuates (fun n => (a n : ℝ) - 11/3 * n) ∧
    Fluctuates (fun n => (b n : ℝ) - 11/6 * n) ∧
    Fluctuates (fun n => (c n : ℝ) - 11/2 * n) := by
  exact (simultaneous hf ⟨a,b,c,ha,hb,hc,fun n => (h n).1,fun n => (h n).2.1,
    fun n => (h n).2.2⟩).2

#print axioms Kimberling.simultaneous
#print axioms Kimberling.greedy_deviations

end Kimberling
