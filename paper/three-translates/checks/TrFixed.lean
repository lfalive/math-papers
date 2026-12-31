import TrDiagonal

/-! A pool of W shifts. Any admissible integer l can be used, including zero. -/
namespace ThreeWindows
open Finset
noncomputable section

variable {B : Finset ℕ} {N W T l : ℕ} {C E : ℝ}

def capped (B : Finset ℕ) (W : ℕ) (C : ℝ) (x : ℕ) := min (profile B W x) C

theorem fixed_pool (h : ∀ b ∈ B, b < N) (hc : 0 < C) (hb : ∀ x, profile B W x ≤ E)
    (hl : l ≤ T) (hm : 75/4*C*l ≤ mass (N+W) (capped B W C)) :
    ∃ A ⊆ range (W+T), A.card = W ∧
      cost B A + 7/18 * (W*B.card + loss (N+W) (capped B W C) C 0) + C^2*l/2 ≤
        C*(W*B.card) + E*(W*B.card - mass (N+W) (capped B W C)) := by
  let f := profile B W
  let g := capped B W C
  have sf := profile_stop h W
  have sg : Stops (N+W) g := by
    intro x h'
    exact (congrArg (fun z => min z C) (sf x h')).trans (min_eq_left hc.le)
  have bounds (x) : 0 ≤ g x ∧ g x ≤ C ∧ g x ≤ f x ∧ f x ≤ E :=
    ⟨le_min (Nat.cast_nonneg _) hc.le,min_le_right ..,min_le_left ..,hb x⟩
  obtain ⟨t,ht,u,hu,he⟩ := exact_energy sf sg hc bounds hl hm
  have hr : ∀ v ∈ B, ∀ a ∈ range (W+T), v+a < N+W+T := by
    intro v hv a ha
    have hv' := h v hv
    have ha' := mem_range.mp ha
    omega
  obtain ⟨hw,hs,hq⟩ := triple_box (ht.trans hl) hu W
  obtain ⟨A,hA,hk,hcost⟩ := take_set_diagonal hr _ (by norm_num : (0:ℝ)<6) hw hs
  rw [load_triple B W (ht.trans hl) hu] at hcost
  rw [profile_mass h] at he
  refine ⟨A,hA,hk,?_⟩
  unfold g at he
  linarith only [he,hcost,mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) B.card)]

theorem fixed_select (h : ∀ b ∈ B, b < N) (hc : 0 < C) (hb : ∀ x, profile B W x ≤ E)
    (hl : l ≤ T) (hm : 75/4*C*l ≤ mass (N+W) (capped B W C)) :
    ∃ A ⊆ range (W+T), A.card = W ∧
      cost B A + C^2*l/2 ≤ C*(W*B.card) + E*(W*B.card - mass (N+W) (capped B W C)) := by
  obtain ⟨A,hA,hk,hf⟩ := fixed_pool h hc hb hl hm
  have hz := loss_nonneg (N+W) (f := capped B W C) (C := C)
    (fun x => ⟨le_min (Nat.cast_nonneg _) hc.le,min_le_right ..⟩) 0
  refine ⟨A,hA,hk,?_⟩
  linarith only [hf,hz,show 0 ≤ (W:ℝ)*B.card by positivity]

end
end ThreeWindows

#print axioms ThreeWindows.fixed_pool
#print axioms ThreeWindows.fixed_select
