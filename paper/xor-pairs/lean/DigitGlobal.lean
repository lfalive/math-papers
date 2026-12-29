import DigitHolder
import DigitGain
namespace DigitWindow
open Finset
variable {b R k u P L d : ℕ} {w : List ℕ} {c : ℕ → Bool} {z : Bool}

theorem total_cost (h : Windows (shade c z) w b R k u)
    (hc : RunBound b L c z) (hl : 0 < L) (hd : admissible k u L d) :
    (∏ i, (2:ℝ)^(u+3-marks c z u (w.get i))) ≤ (2^(u+3-d))^w.length := by
  rw [prod_pow_eq_pow_sum,← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  have he := gain h hc hl hd
  have ha : (∑ i, (u+3-marks c z u (w.get i))) + (∑ i, marks c z u (w.get i)) =
      (u+3)*w.length := by
    rw [← sum_add_distrib]
    have h' (i : Fin w.length) : u+3-marks c z u (w.get i) + marks c z u (w.get i) = u+3 :=
      Nat.sub_add_cancel ((marks_le _).trans (by omega))
    simp only [h',sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rw [Nat.mul_comm]
  rw [Nat.sub_mul]
  omega

/-- Discrete global bound. One colour works simultaneously for every width,
every choice of independent injective codes, and every family of factors satisfying
the three-digit loss bound. -/
theorem global_bound (c : ℕ → Bool) (b m k R : ℕ) (hR : 0 < R) (hk : 0 < k)
    (hb : k*(m-1)+(R-1)<b) :
    ∃ z : Bool, ∀ u P L d : ℕ, 0 < u → 2*u ≤ m → P*u ≤ R →
      RunBound b L c z → 0 < L → admissible k u L d →
      ∀ {α : Type} [DecidableEq α] (a : Finset α) (f : α → ℕ → ℝ)
        (bits : ℕ → α → Fin (u+2) → Bool) (r : ℝ),
        0 ≤ r → r ≤ 1 → (1+r)^(u+2) ≤ 2 →
        (∀ x ∈ a, ∀ j ∈ range b, 0 ≤ f x j ∧ f x j ≤ 1) →
        (∀ i, i+u ≤ b → Set.InjOn (bits i) a) →
        (∀ i, i+u ≤ b → ∀ x ∈ a,
          part b u (f x) i ^ P ≤ r ^ (2*hit (picks c z u i) (flips (bits i x)))) →
        ∑ x ∈ a, ∏ j ∈ range b, f x j ≤ (2:ℝ)^(u+3-d) := by
  obtain ⟨z,hz⟩ := all_scales c b m k R hR hk hb
  refine ⟨z,?_⟩
  intro u P L d hu hm hp hc hl hd α _ a f bits r hr hr' ht hf hi hv
  obtain ⟨w,hw⟩ := hz u hu hm
  let F := fun x => ∏ j ∈ range b, f x j
  let G := fun (i : Fin w.length) (x : α) => part b u (f x) (w.get i) ^ P
  let B := fun i : Fin w.length => (2:ℝ)^(u+3-marks c z u (w.get i))
  have ha (x : α) (hx : x ∈ a) : 0 ≤ F x := prod_nonneg fun j hj => (hf x hx j hj).1
  have hg (i : Fin w.length) (_ : i ∈ univ) (x : α) (hx : x ∈ a) : 0 ≤ G i x :=
    pow_nonneg (prod_nonneg fun j hj => pow_nonneg (hf x hx j hj).1 _) _
  have hm' (i : Fin w.length) (_ : i ∈ univ) : (∑ x ∈ a, G i x) ≤ B i := by
    let q := w.get i
    have hq := hw.inside q (List.get_mem ..)
    have hu' : picks c z u q ⊆ range u := filter_subset _ _
    refine le_trans (local_moment a _ hu' (bits q) (hi q hq) (G i) hr hr' (hv q hq)) ?_
    have he : marks c z u q ≤ u+2 := marks_le _
    have hj : (1+r)^(marks c z u q) ≤ 2 :=
      le_trans (pow_le_pow_right₀ (by linarith : 1 ≤ 1+r) he) ht
    change _ ≤ (2:ℝ)^(u+3-marks c z u q)
    rw [show u+3-marks c z u q = u+2-marks c z u q+1 by omega,pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left hj (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)
  have hcard : (univ : Finset (Fin w.length)).card = w.length := by simp
  have hall := finite_holder a univ (hcard.symm ▸ hw.pos) F G B ha hg
    (fun i _ => by unfold B;positivity) hm'
    (fun x hx => by rw [hcard];exact packing hw hp hR _ (hf x hx))
  rw [hcard] at hall
  exact le_of_pow_le_pow_left₀ hw.pos.ne' (by positivity)
    (hall.trans (total_cost hw hc hl hd))

#print axioms global_bound
end DigitWindow
