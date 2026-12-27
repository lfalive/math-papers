import KEnvelope

namespace Kimberling
open Filter Topology

def Reach (g : ℝ → ℝ) (L r : ℝ) : Prop :=
  ∀ x : ℕ → ℝ, Peak g L x →
    Peak g L (fun i => x i - r) ∧
      Tendsto (fun i => g (x i - r) - g (x i)) atTop (𝓝 0)

variable {g : ℝ → ℝ} {L p q a b r s : ℝ}

theorem twice (hc : Ceiling g L) (h : Blend g p q a b) : Reach g L (2*p) := by
  intro x hx
  have hy := peak_shift hc h hx
  have hz := peak_shift hc h hy
  have ht := (anti hc h hy).sub (anti hc h hx)
  have he (i : ℕ) : x i - 2*p = x i - p - p := by ring
  simp only [he]
  rw [sub_zero] at ht
  exact ⟨hz,ht.congr' (Eventually.of_forall fun i => by ring)⟩

theorem Reach.add (hr : Reach g L r) (hs : Reach g L s) : Reach g L (r+s) := by
  intro x hx
  obtain ⟨hy,h1⟩ := hr x hx
  obtain ⟨hz,h2⟩ := hs _ hy
  have ht := h2.add h1
  simp only [sub_add_eq_sub_sub]
  rw [add_zero] at ht
  exact ⟨hz,ht.congr' (Eventually.of_forall fun i => by ring)⟩

theorem generated (hc : Ceiling g L) (h : Blend g p q a b)
    (r : ℝ) (hr : r ∈ AddSubgroup.closure ({2*p,2*q} : Set ℝ)) :
    ∃ A B, Reach g L A ∧ Reach g L B ∧ r = A - B := by
  have hz : Reach g L 0 := by
    intro x hx
    simpa using And.intro hx (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
  induction hr using AddSubgroup.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact ⟨_,_,twice hc h,hz,(sub_zero _).symm⟩
    · exact ⟨_,_,twice hc h.swap,hz,(sub_zero _).symm⟩
  | zero => exact ⟨_,_,hz,hz,(sub_zero _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨A,B,hA,hB,rfl⟩ := hx
    obtain ⟨C,D,hC,hD,rfl⟩ := hy
    exact ⟨_,_,hA.add hC,hB.add hD,by ring⟩
  | neg x _ hx =>
    obtain ⟨A,B,hA,hB,rfl⟩ := hx
    exact ⟨_,_,hB,hA,by ring⟩

theorem small_antishift (hc : Ceiling g L) (h : Blend g p q a b)
    {x : ℕ → ℝ} (hx : Peak g L x) (hirr : Irrational (p/q)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ d < δ ∧ ∃ y : ℕ → ℝ, Peak g L y ∧
      Tendsto (fun i => g (y i) + g (y i-d)) atTop (𝓝 0) := by
  have hi : Irrational ((2*p)/(2*q)) := by
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hirr
  obtain ⟨r,hr,hr1,hr2⟩ :=
    (dense_addSubgroupClosure_pair_iff.mpr hi).exists_between (show p < p+δ by linarith)
  obtain ⟨A,B,hA,hB,rfl⟩ := generated hc h r hr
  obtain ⟨_,u⟩ := hA x hx
  obtain ⟨hy,v⟩ := hB x hx
  have hw := (anti hc h hy).add (u.sub v)
  rw [sub_zero,add_zero] at hw
  refine ⟨A-B-p,by linarith,by linarith,_,peak_shift hc h hy,hw.congr' ?_⟩
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [show x i - B - p - (A-B-p) = x i-A by ring]
  ring

#print axioms Kimberling.generated
#print axioms Kimberling.small_antishift

theorem log_irr : Irrational (Real.log 2 / Real.log 3) := by
  rw [irrational_iff_ne_rational]
  intro m n hn e
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hq := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  rw [div_eq_div_iff hq.ne' (by exact_mod_cast hn)] at e
  have h := congrArg (fun x : ℝ => |x|) e
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hq,mul_comm] at h
  have h' : Real.log ((2 : ℝ) ^ n.natAbs) = Real.log ((3 : ℝ)^m.natAbs) := by
    simpa only [Real.log_pow,Nat.cast_natAbs,Int.cast_abs] using h
  have h'' : (2 : ℕ)^n.natAbs = (3 : ℕ)^m.natAbs := by
    have eq : (2 : ℝ) ^ n.natAbs = (3 : ℝ)^m.natAbs :=
      Real.log_injOn_pos (show (0 : ℝ) < 2^n.natAbs by positivity)
        (show (0 : ℝ) < 3^m.natAbs by positivity) h'
    exact_mod_cast eq
  have he : Even ((2 : ℕ)^n.natAbs) :=
    Even.pow_of_ne_zero (by decide) (by omega)
  rw [h''] at he
  have ho : Odd ((3 : ℕ)^m.natAbs) := (show Odd (3 : ℕ) from by decide).pow
  rw [Nat.odd_iff] at ho
  rw [Nat.even_iff] at he
  omega

#print axioms Kimberling.log_irr
end Kimberling
