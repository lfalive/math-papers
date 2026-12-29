import DigitBound
namespace DigitWindow

def shade (c : ℕ → Bool) (z : Bool) (i : ℕ) : ℕ := if c i = z then 1 else 0

variable (c : ℕ → Bool) (x : List ℕ) (b m k u : ℕ)

/-- Pick the colour before specifying a scale. -/
theorem choose_side : ∃ z : Bool, x.length ≤ 2 * mass x (shade c z) := by
  have h : (fun i => shade c true i + shade c false i) = fun _ => 1 := by
    ext i
    cases e : c i <;> simp [shade,e]
  have ht := mass_add x (shade c true) (shade c false)
  rw [h,mass_one] at ht
  by_cases hh : x.length ≤ 2 * mass x (shade c true)
  · exact ⟨true,hh⟩
  exact ⟨false,by omega⟩

structure Windows (f : ℕ → ℕ) (w : List ℕ) (b m k u : ℕ) : Prop where
  pos : 0 < w.length
  inside : ∀ i ∈ w, i+u ≤ b
  cap : ∀ j, m * mass w (fun i => if i=j then 1 else 0) ≤ w.length
  density : 2^k * (u*w.length) ≤ 2 * 2^k * mass w (box u f) + 2 * (u*w.length)

theorem scale_error (a d t : ℕ) (ht : 2 ≤ t)
    (h₁ : a ≤ 2*d + m) (h₂ : t*m ≤ a+m) :
    t*a ≤ 2*t*d + 2*a := by
  have hm : m ≤ a := by nlinarith
  have h := Nat.mul_le_mul_left t h₁
  nlinarith only [hm,h,h₂]

theorem all_scales (R : ℕ) (hR : 0 < R) (hk : 0 < k) (hb : k*(m-1)+(R-1) < b) :
    ∃ z : Bool, ∀ u : ℕ, 0 < u → 2*u ≤ m →
      ∃ w : List ℕ, Windows (shade c z) w b R k u := by
  obtain ⟨z,hz⟩ := choose_side c (join (copies m k) (row R))
  refine ⟨z,?_⟩
  intro u hu hm
  obtain ⟨d,t,ht,split⟩ := distribute m u k R
  let w := join d (row R)
  have hw (g : ℕ → ℕ) : mass (join (copies m k) (row R)) g = mass w (box u g) + mass t g := split g
  have hh := hw (fun _ => 1)
  rw [show box u (fun _ => 1) = (fun _ => u) from funext (box_one u),mass_one,mass_one,mass_const] at hh
  rw [Nat.mul_comm w.length] at hh
  have he : 2^k*t.length ≤ u*w.length+t.length := by
    rw [← hh,ht,pair_len,copies_len,show (row R).length=R by simp [row]]
    have hh' := Nat.pow_le_pow_left (show 2*(m%u) ≤ m by have := Nat.mod_lt m hu;omega) k
    rw [mul_pow] at hh'
    rw [Nat.mul_left_comm,Nat.mul_comm (m^k)]
    exact Nat.mul_le_mul_left R hh'
  have htwo : 2 ≤ 2^k := by
    calc
      2 = 2^1 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hk
  have hp : 0 < (join (copies m k) (row R)).length := by
    rw [pair_len,copies_len,show (row R).length=R by simp [row]]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) hR
  refine ⟨w,?_,clip w t m k u b R hb hu hw,mass_bound d R,?_⟩
  · by_contra! h
    rw [show w.length=0 by omega,Nat.mul_zero] at he hh
    nlinarith
  have hm' := mass_mono t (shade c z) (fun _ => 1)
    (fun i => by unfold shade;split <;> omega)
  rw [mass_one] at hm'
  rw [hw,hh] at hz
  exact scale_error _ _ _ _ htwo (by omega) he

#print axioms all_scales
end DigitWindow
