import TrWindows

/-! Fixed-cardinality window selection for any finite input. All sums are ordered. -/
namespace ThreeWindows
open Finset
noncomputable section

def factor (p : ℕ) : ℝ := (2*(p:ℝ)+1)^2

/-- The bound on the overlap of actual distinct shifts. The profile is split
at a main cap C, with a global cap E and total excess at most X. -/
theorem select_shifts {B : Finset ℕ} {N W T : ℕ} {C E X : ℝ}
    (h : ∀ b ∈ B, b < N) (he : 0 ≤ E) (hc : 0 ≤ C)
    (hb : ∀ x, profile B W x ≤ E)
    (hx : mass (N+W) (profile B W) -
      mass (N+W) (fun x => min (profile B W x) C) ≤ X) (p : ℕ) :
    ∃ A ⊆ range (W+T), A.card = W ∧
      ((p:ℝ)+1)*(T+1)*factor p*cost B A ≤
        ((p:ℝ)+1)*(factor p*(T+1) - 4*p*T)*(C*(W*B.card : ℝ)) +
        ((p:ℝ)+1)*(T+1)*factor p*(2*E*X) + 2*p*(W*B.card:ℝ)^2 := by
  let f := profile B W
  let g := fun x => min (f x) C
  have sf := profile_stop h W
  have sg : Stops (N+W) g := by
    intro x h'
    exact (congrArg (fun z => min z C) (sf x h')).trans (min_eq_left hc)
  have bounds (x) : 0 ≤ g x ∧ g x ≤ f x ∧ f x ≤ E :=
    ⟨le_min (Nat.cast_nonneg _) hc,min_le_left ..,hb x⟩
  have clipped (x) : g x ≤ C := min_le_right ..
  obtain ⟨i,hi,ht⟩ := choose_energy sf sg he hc bounds clipped hx p T
  let w := blend (box W) p T i
  have hr : ∀ u ∈ B, ∀ a ∈ range (W+T), u+a < N+W+T := by
    intro u hu a ha
    have hu' := h u hu
    have ha' := mem_range.mp ha
    omega
  obtain ⟨A,hA,hw,hcost⟩ := take_set hr w (by positivity : 0 < 2*(p:ℝ)+1)
    (fun x _ => blend_range W p T i x) (blend_weight hi W p)
  have eq : load B (range (W+T)) w = blend (profile B W) p T i :=
    funext (load_blend B W p hi)
  rw [eq] at hcost
  rw [profile_mass h] at ht
  refine ⟨A,hA,hw,?_⟩
  rw [mul_assoc (((p:ℝ)+1)*(T+1)) (factor p)]
  exact (mul_le_mul_of_nonneg_left hcost (by positivity)).trans ht

def gain (p : ℕ) (η : ℝ) := 4*(p:ℝ)^2 + 1 + 4*p*η

theorem scaled_bound {N W T p : ℕ} {B A : Finset ℕ} {C E X R b Y τ η : ℝ}
    (hC : 0 ≤ C) (hY : 0 ≤ Y) (hη : 0 ≤ η)
    (hn : (N:ℝ) ≤ τ * (T+1)) (ht : 1 ≤ η * (T+1))
    (hm : (B.card:ℝ) ≤ b*Y)
    (hc : ((p:ℝ)+1)*(T+1)*factor p*cost B A ≤
        ((p:ℝ)+1)*(factor p*(T+1) - 4*p*T)*((C*W*Y/N)*(W*B.card : ℝ)) +
        ((p:ℝ)+1)*(T+1)*factor p*(2*(E*W*Y/N)*(X*W*Y)) + 2*p*(W*B.card:ℝ)^2)
    (hp : 0 < N)
    (certificate : ((p:ℝ)+1)*gain p η*C*b + ((p:ℝ)+1)*factor p*(2*E*X) +
        2*p*τ*b^2 ≤ ((p:ℝ)+1)*factor p*R) :
    (N:ℝ)*cost B A ≤ R*(W*Y)^2 := by
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr hp
  have hf : 0 < factor p := by unfold factor; positivity
  have h₁ : factor p*(T+1) - 4*(p:ℝ)*T ≤ gain p η*(T+1) := by
    unfold factor gain
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg p)]
  have h₂ : 0 ≤ gain p η := by unfold gain; positivity
  have hτ : 0 ≤ τ := nonneg_of_mul_nonneg_left (hn'.le.trans hn) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((p:ℝ)+1)*(T+1)*factor p)
  have hu := mul_le_mul_of_nonneg_left hc hn'.le
  rw [show ((p:ℝ)+1)*(T+1)*factor p*(N*cost B A) =
      N * (((p:ℝ)+1)*(T+1)*factor p*cost B A) by ring]
  apply hu.trans
  refine le_trans (b := (((p:ℝ)+1)*gain p η*C*b + ((p:ℝ)+1)*factor p*(2*E*X) +
      2*p*τ*b^2) * ((T+1)*(W*Y)^2)) ?_ ?_
  · have v₁ := mul_le_mul_of_nonneg_right h₁
      (by positivity : 0 ≤ ((p:ℝ)+1)*C*W*Y*(W*B.card))
    have v₂ := mul_le_mul_of_nonneg_right hm
      (by positivity : 0 ≤ ((p:ℝ)+1)*gain p η*(T+1)*C*W*Y*W)
    have v₃ := mul_le_mul_of_nonneg_right hn
      (by positivity : 0 ≤ 2*(p:ℝ)*(W*B.card:ℝ)^2)
    have v₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2)
      (by positivity : 0 ≤ 2*(p:ℝ)*τ*(T+1)*W^2)
    simp only [mul_add (N:ℝ)]
    field_simp
    linarith only [v₁,v₂,v₃,v₄]
  exact (mul_le_mul_of_nonneg_right certificate (by positivity : 0 ≤ ((T:ℝ)+1)*(W*Y)^2)).trans_eq (by ring)

end
end ThreeWindows

#print axioms ThreeWindows.select_shifts
#print axioms ThreeWindows.scaled_bound
