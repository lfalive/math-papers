import KLogKernel

/-! A fully local log-scale contraction. The inputs below isolate the
approximation and increment estimates from the averaging argument. -/

namespace Kimberling.LogSaving
noncomputable section

variable {w a b : ℝ} {f : ℝ → ℝ}

theorem expand (hw : 0 ≤ w) (hw' : w ≤ 1) (hab : a ≤ b) (hb : 0 ≤ b)
    {m z δ : ℝ} {d : ℕ} (hz : m+d*b ≤ z)
    (h : ∀ t, m ≤ t → |f t + mix w (f (t-a)) (f (t-b))| ≤ δ) :
    |f z - (-1:ℝ)^d * walk w a b f d z| ≤ d*δ := by
  induction d generalizing z with
  | zero => simp [walk]
  | succ d ih =>
    push_cast at hz ⊢
    have h1 := ih (z := z-a) (by linarith)
    have h2 := ih (z := z-b) (by linarith)
    have h3 := mix_abs hw hw' h1 h2
    have h4 := h z (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hb])
    rw [walk, pow_succ]
    rw [abs_le] at h3 h4 ⊢
    unfold mix at *
    constructor <;> linarith only [h3,h4]

structure Data (w a b : ℝ) (f : ℝ → ℝ) (W : ℝ → ℝ) (z C : ℝ) where
  n : ℕ
  p : ℕ
  q : ℕ
  δ : ℝ
  E : ℝ
  dpos : 0 < n
  δpos : 0 ≤ δ
  sumpos : 0 < (p:ℝ)+q
  sign : (-1:ℝ)^(n+p) = -(-1:ℝ)^(n+q)
  size : 4*((p:ℝ)+q)^2 ≤ ((n:ℝ)+1)*(w*(1-w))
  margin : z/2+((n:ℝ)+p+q)*b ≤ z
  recursion : ∀ t, z/2 ≤ t → |f t + mix w (f (t-a)) (f (t-b))| ≤ δ
  increment : ∀ t, band a b z n t → |f (t-p*a)-f (t-q*b)| ≤ E
  costs : W z * (E+2*(((n:ℝ)+p+q)*δ)) ≤ C

variable {W : ℝ → ℝ} {z C : ℝ}

theorem contract (hw : 0 < w) (hw' : w < 1) (ha : 0 < a) (hab : a ≤ b)
    (hC : 0 ≤ C) (hW : 0 < W z) (d : Data w a b f W z C)
    (h : ∀ t, z/2 ≤ t → t ≤ z-a → |f t| ≤ 2*C / W z) :
    W z * |f z| ≤ C := by
  have hb := (ha.trans_le hab).le
  obtain ⟨n,p,q,δ,E,hn,hδ,hsum,hsign,hsize,hmargin,hr,he,hcost⟩ := d
  have hp : z/2+((n+p:ℕ):ℝ)*b ≤ z := by
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hb]
  have hq : z/2+((n+q:ℕ):ℝ)*b ≤ z := by
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) hb]
  have hf (i : ℕ) (hi : z/2+((n+i:ℕ):ℝ)*b ≤ z) :
      ∀ t, band a b z (n+i) t → |f t| ≤ 2*C / W z := by
    intro t ht
    have hn' : (1:ℝ) ≤ ((n+i:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ n+i)
    exact h t (by linarith [ht.1]) (by linarith [ht.2,mul_le_mul_of_nonneg_right hn' ha.le])
  let R := C / W z / ((p:ℝ)+q)
  have hR : 0 ≤ R := div_nonneg (div_nonneg hC hW.le) hsum.le
  have hR' : ((p:ℝ)+q)*R = C / W z := mul_div_cancel₀ _ hsum.ne'
  have hm : (2*C/W z)^2 ≤ ((n:ℝ)+1)*(w*(1-w))*R^2 := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hsize (sq_nonneg R))
    rw [show 2*C/W z = 2*(C/W z) by ring, ← hR']
    ring
  let U := ((n:ℝ)+p+q)*δ
  have hl := expand hw.le hw'.le hab hb hp hr
  have hv := expand hw.le hw'.le hab hb hq hr
  have hl' : ((n+p:ℕ):ℝ)*δ ≤ U := by
    push_cast
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hδ
  have hv' : ((n+q:ℕ):ℝ)*δ ≤ U := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) p]) hδ
  have hv'' : |f z + (-1:ℝ)^(n+p)*walk w a b f (n+q) z| ≤ U := by
    rw [hsign,neg_mul,← sub_eq_add_neg]
    exact hv.trans hv'
  have hs : |(-1:ℝ)^(n+p)| = 1 := by simp
  have hh := cancel hw hw' hab hR (hf p hp) (hf q hq) hm he hs (hl.trans hl') hv''
  rw [hR'] at hh
  have hcost' : E+2*U ≤ C/W z :=
    (le_div_iff₀ hW).mpr (by rw [mul_comm]; exact hcost)
  rw [mul_comm,← le_div_iff₀ hW]
  linarith only [hcost',hh]

/-- Local envelopes propagate from the initial interval. -/
theorem envelope (hw : 0 < w) (hw' : w < 1) (ha : 0 < a) (hab : a ≤ b)
    (hC : 0 ≤ C) {z₀ : ℝ} (hz₀ : 2 ≤ z₀)
    (hW : ∀ x : ℝ, 1 ≤ x → 0 < W x)
    (hW' : ∀ x t : ℝ, z₀ < x → x/2 ≤ t → t ≤ x-a → W x ≤ 2*W t)
    (hinit : ∀ x : ℝ, 1 ≤ x → x ≤ z₀ → W x * |f x| ≤ C)
    (data : ∀ x : ℝ, z₀ < x → Data w a b f W x C) :
    ∀ x : ℝ, 1 ≤ x → W x * |f x| ≤ C := by
  have step (n : ℕ) : ∀ x : ℝ, 1 ≤ x → x ≤ z₀+n*a → W x * |f x| ≤ C := by
    induction n with
    | zero => simpa using hinit
    | succ n ih =>
      intro x hx hxn
      push_cast at hxn
      rcases le_or_gt x z₀ with h | h
      · exact hinit x hx h
      apply contract hw hw' ha hab hC (hW x hx) (data x h)
      intro t htx ht
      have hl := ih t (by linarith) (by linarith)
      have hc := mul_le_mul_of_nonneg_right (hW' x t h htx ht) (abs_nonneg (f t))
      apply (le_div_iff₀ (hW x hx)).mpr
      linarith only [hc,hl]
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt ((x-z₀)/a)
  exact step n x hx (by linarith [(div_lt_iff₀ ha).mp hn])

theorem logSaving (hw : 0 < w) (hw' : w < 1) (ha : 0 < a) (hab : a ≤ b)
    (hC : 0 ≤ C) {z₀ γ : ℝ} (hz₀ : 2 ≤ z₀) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hinit : ∀ x : ℝ, 1 ≤ x → x ≤ z₀ → x^γ * |f x| ≤ C)
    (data : ∀ x : ℝ, z₀ < x → Data w a b f (fun t => t^γ) x C) :
    ∀ x : ℝ, 1 ≤ x → |f x| ≤ C / x^γ := by
  have hW (x : ℝ) (hx : 1 ≤ x) : 0 < x^γ := by positivity
  have hW' (x t : ℝ) (hx : z₀ < x) (ht : x/2 ≤ t) (_ : t ≤ x-a) :
      x^γ ≤ 2*t^γ := by
    have ht' : 0 ≤ t := by linarith
    refine (Real.rpow_le_rpow (by linarith : 0 ≤ x) (show x ≤ 2*t by linarith) hγ).trans ?_
    rw [Real.mul_rpow (by norm_num) ht']
    gcongr
    exact Real.rpow_le_self_of_one_le (by norm_num) hγ'
  intro x hx
  rw [le_div_iff₀ (hW x hx), mul_comm]
  exact envelope (W := fun t => t^γ) hw hw' ha hab hC hz₀ hW hW' hinit data x hx

#print axioms expand
#print axioms contract
#print axioms envelope
#print axioms logSaving

end
end Kimberling.LogSaving
