import Select389

/-! Truncating the product after 60 degree classes. Each class occurs
at most m times and every remaining vertex receives a common floor. -/
open Finset SimpleGraph
namespace WoW389.Grid
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem cap_product (hz : low G = ∅) (hn : Fintype.card V ≤ 60 * mult G)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (f c : ℕ → ℝ)
    (hc : ∀ d ∈ Ico 3 63, 0 ≤ c d ∧ c d ≤ b ∧ c d ≤ f d)
    (ht : ∀ d, 63 ≤ d → b ≤ f d) :
    (∏ d ∈ Ico 3 63, c d) ^ mult G ≤ ∏ v, f (G.degree v) := by
  let J := Ico 3 63
  let F : ℕ → V → ℝ := fun d v => if G.degree v = d then c d / b else 1
  have h1 : ∀ d ∈ J, 0 ≤ c d / b ∧ c d / b ≤ 1 := by
    intro d hd
    obtain ⟨hp,hle,_⟩ := hc d hd
    exact ⟨div_nonneg hp hb.le,(div_le_one hb).mpr hle⟩
  have hnn : ∀ d ∈ J, ∀ v, 0 ≤ F d v := by
    intro d hd v
    unfold F
    split
    · exact (h1 d hd).1
    · exact zero_le_one
  have hlocal : ∀ v : V, b * ∏ d ∈ J, F d v ≤ f (G.degree v) := by
    intro v
    by_cases hv : G.degree v ∈ J
    · have hprod : (∏ d ∈ J, F d v) = c (G.degree v)/b := by
        simp [F,prod_ite_eq,hv]
      rw [hprod,mul_div_cancel₀ _ hb.ne']
      exact (hc _ hv).2.2
    · have hlo := high_only G hz v
      have hhi : 63 ≤ G.degree v := by
        rw [show J = Ico 3 63 from rfl,mem_Ico] at hv
        omega
      have hprod : (∏ d ∈ J, F d v) = 1 := prod_eq_one fun d hd =>
        ite_eq_right (fun e : G.degree v = d => hv (e.symm ▸ hd))
      rw [hprod,mul_one]
      exact ht _ hhi
  have hbound : ∀ d ∈ J, (c d/b) ^ mult G ≤ ∏ v, F d v := by
    intro d hd
    unfold F
    rw [← prod_filter,prod_const]
    exact pow_le_pow_of_le_one (h1 d hd).1 (h1 d hd).2 (freq_le G d)
  have htop : (∏ d ∈ J, c d) = b ^ 60 * ∏ d ∈ J, (c d/b) := by
    have hcard : J.card = 60 := by rw [show J = Ico 3 63 from rfl,Nat.card_Ico]
    rw [prod_div_distrib,prod_const,hcard,mul_div_cancel₀ _ (pow_ne_zero _ hb.ne')]
  change (∏ d ∈ J, c d) ^ mult G ≤ _
  rw [htop,mul_pow,← prod_pow,← pow_mul]
  calc
    _ ≤ b ^ Fintype.card V * ∏ d ∈ J, ∏ v, F d v :=
      mul_le_mul (pow_le_pow_of_le_one hb.le hb' hn)
        (prod_le_prod₀ (fun d hd => pow_nonneg (h1 d hd).1 _) hbound)
        (prod_nonneg fun d hd => pow_nonneg (h1 d hd).1 _) (pow_nonneg hb.le _)
    _ = ∏ v, b * ∏ d ∈ J, F d v := by
      rw [prod_mul_distrib,prod_const,card_univ,prod_comm (s := J)]
    _ ≤ _ := prod_le_prod₀
      (fun _ _ => mul_nonneg hb.le (prod_nonneg fun d hd => hnn d hd _)) (fun _ _ => hlocal _)

structure Price (t : ℕ) (a : ℝ) : Prop where
  pos : 0 < a
  fits : ∃ (L : ℕ → Lens) (b : ℝ) (c : ℕ → ℝ),
    Valid t a L ∧ 0 < b ∧ b ≤ 1 ∧
    (∀ d ∈ Ico 3 63, 0 ≤ c d ∧ c d ≤ b ∧ c d ≤ value t L d) ∧
    (∀ d, 63 ≤ d → b ≤ value t L d) ∧ a ^ 60 ≤ ∏ d ∈ Ico 3 63, c d

theorem Price.applies (hz : low G = ∅) (hn : Fintype.card V ≤ 60 * mult G)
    {t : ℕ} {a : ℝ} (ht : t ∈ Icc 574 630) (h : Price t a) :
    ∃ v, Adequate G t v a := by
  obtain ⟨L,b,c,hv,hb,hb',hc,hg,he⟩ := h.fits
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  apply priced G hz hn hl (by omega) h.pos hv
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg h.pos.le _) he _).trans (cap_product G hz hn hb hb' _ c hc hg)

#print axioms Price.applies
end
end WoW389.Grid
