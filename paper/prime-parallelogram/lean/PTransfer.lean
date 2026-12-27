import PFirst

namespace PrimeLaw

def Good (v : ℕ) : Prop :=
  0 < v ∧ ∀ r i : ℕ, r.Prime → 2 ≤ i → r^i ∣ v → r^i ≤ 10000

def PrimeStep : Prop :=
  ∀ p : ℕ, p.Prime → 10000 < p →
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q < p ∧ Good (p+q) ∧ Good (p-q)

def scale (n : ℕ) := if n%2 = 0 then 1 else 4

def PowerStep : Prop :=
  ∀ l j : ℕ, l.Prime → 2 ≤ j → 10000 < l^j →
    let n := l^j
    ∃ p q u : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧
      p + q = scale n * n * u ∧ u.Coprime (2*n) ∧ Good u ∧ Good (p-q)

variable {f : ℕ → ℂ} {b : Bool}

theorem onGood (F : Strict f) (e2 : f 2 = target b 2) {m : ℕ} (hm : Good m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → f p = target b p) :
    f m = target b m := by
  apply agreeOnFactors F (model b) hm.1
  intro p e h he hd
  by_cases h₁ : e = 1
  · rw [h₁, pow_one] at hd ⊢
    exact hp p h hd
  exact firstBlock F e2 _ (pow_pos h.pos _) (hm.2 p e h (by omega) hd)

lemma proper {p m r : ℕ} (hp : 2 < p) (hm : 0 < m) (he : m%2=0) (hu : m < 2*p)
    (hr : r.Prime) (hd : r ∣ m) : r < p := by
  have hh : r ∣ 2*(m/2) := by rwa [show 2*(m/2) = m by omega]
  rcases hr.dvd_mul.mp hh with h|h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  · have := Nat.le_of_dvd (by omega : 0 < m/2) h
    omega

theorem onPrimes (h : PrimeStep) (F : Strict f) (e2 : f 2 = target b 2) :
    ∀ p : ℕ, p.Prime → f p = target b p := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp
    by_cases h₀ : p ≤ 10000
    · exact firstBlock F e2 p hp.pos h₀
    obtain ⟨q,hq,h2,hlt,hs,hd⟩ := h p hp (by omega)
    have ho := hp.eq_two_or_odd.resolve_left (by omega)
    have hq' := hq.eq_two_or_odd.resolve_left (by omega)
    apply atLeft F (model b) hp hq hlt (ih q hlt hq)
    · apply onGood F e2 hs
      intro r hr hrd
      exact ih r (proper (by omega) hs.1 (by omega) (by omega) hr hrd) hr
    · apply onGood F e2 hd
      intro r hr hrd
      exact ih r (proper (by omega) hd.1 (by omega) (by omega) hr hrd) hr

lemma cancelScale (n : ℕ) (b : Bool) :
    (scale n).Coprime n ∧ target b (scale n) ≠ 0 ∧ scale n ≤ 4 := by
  by_cases h : n % 2 = 0
  · cases b <;> norm_num [scale,h,target,sq,side]
  have hc := four_coprime n (by omega)
  cases b <;> norm_num [scale,h,target,sq,side] <;> exact hc

theorem extendAll (h₁ : PrimeStep) (h₂ : PowerStep) (F : Strict f)
    (e2 : f 2 = target b 2) : ∀ n : ℕ, 0 < n → f n = target b n := by
  have all := onPrimes h₁ F e2
  have good : ∀ v : ℕ, Good v → f v = target b v :=
    fun _ hv => onGood F e2 hv (fun p hp _ => all p hp)
  intro x hx
  apply agreeOnFactors F (model b) hx
  intro l j hl hj _
  by_cases hj' : j = 1
  · rw [hj',pow_one]
    exact all l hl
  by_cases h : l^j ≤ 10000
  · exact firstBlock F e2 _ (pow_pos hl.pos _) h
  let n := l^j
  obtain ⟨p,q,u,hp,hq,hlt,hs,hc,hu,hd⟩ := h₂ l j hl (by omega) (by omega)
  have ht := atSum F (model b) hp hq hlt (all p hp) (all q hq) (good _ hd)
  rw [hs, mul_comm _ u] at ht
  have hc₂ : u.Coprime 2 := hc.of_dvd_right (dvd_mul_right _ _)
  have hcn : u.Coprime n := hc.of_dvd_right (dvd_mul_left _ _)
  have ho := Nat.coprime_two_left.mp hc₂.symm
  have hodd : u%2 = 1 := by obtain ⟨k,hk⟩ := ho; omega
  have hu' := hu.1
  have hnz : target b u ≠ 0 := by
    cases b
    · change (u : ℂ)^2 ≠ 0
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hu'.ne')
    · simp [target,side,hodd]
  have hsc : u.Coprime (scale n) := by
    unfold scale
    split
    · exact Nat.coprime_one_right _
    · exact hc₂.pow_right 2
  have hprod := remove F (model b) (hsc.mul_right hcn) (good u hu) hnz ht
  obtain ⟨ha,hb,hsmall⟩ := cancelScale n b
  exact remove F (model b) ha (firstBlock F e2 _ (by unfold scale; split <;> omega)
    (by omega)) hb hprod

theorem classification (a : PrimeStep) (b : PowerStep) (F : Strict f) :
    (∀ n : ℕ, 0 < n → f n = sq n) ∨ (∀ n : ℕ, 0 < n → f n = side n) := by
  rcases (initial F).2 with h|h
  · exact Or.inr (extendAll (b:=true) a b F (by norm_num [target,side,h]))
  · exact Or.inl (extendAll (b:=false) a b F (by norm_num [target,sq,h]))

theorem diagonal (a : PrimeStep) (b : PowerStep) (F : Strict f) (h0 : f 0 = 0)
    (diag : ∃ p : ℕ, p.Prime ∧ f (p+p) + f 0 = 2*f p + 2*f p) :
    ∀ n : ℕ, f n = (n : ℂ)^2 := by
  rcases classification a b F with h | h
  · intro n
    by_cases hn : n = 0
    · simp [hn,h0]
    exact h n (by omega)
  obtain ⟨p,hp,he⟩ := diag
  have := hp.pos
  rw [h0,h (p+p) (by omega),h p hp.pos] at he
  rcases hp.eq_two_or_odd with h2|ho
  · norm_num [h2,side] at he
  · have h₁ : (p+p)%2 ≠ 1 := by omega
    have h₂ : (p+p)%4 ≠ 0 := by omega
    norm_num [side,ho,h₁,h₂] at he

end PrimeLaw
