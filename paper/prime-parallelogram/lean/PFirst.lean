import PWitness

namespace PrimeLaw

def target (b : Bool) : ℕ → ℂ := if b then side else sq

theorem model (b : Bool) : Strict (target b) := by
  cases b
  · exact standard
  · exact second

lemma two_coprime (a : ℕ) (ha : a % 2 = 1) : Nat.Coprime 2 a :=
  Nat.coprime_two_left.mpr ⟨a/2, by omega⟩

lemma four_coprime (a : ℕ) (ha : a % 2 = 1) : Nat.Coprime 4 a :=
  (two_coprime a ha).pow_left 2

lemma anchor (b : Bool) {t : ℕ} (ht : t % 2 = 1) :
    ∃ r : ℕ, r.Prime ∧ r ≤ 17 ∧
      (if b then (t+8-r%8)%8 = 4 else (t+r)%8 = 4) := by
  have : t%8=1 ∨ t%8=3 ∨ t%8=5 ∨ t%8=7 := by omega
  cases b <;> rcases this with h | h | h | h
  · exact ⟨3, by decide, by decide, by simp; omega⟩
  · exact ⟨17, by decide, by decide, by simp; omega⟩
  · exact ⟨7, by decide, by decide, by simp; omega⟩
  · exact ⟨5, by decide, by decide, by simp; omega⟩
  · exact ⟨5, by decide, by decide, by simp; omega⟩
  · exact ⟨7, by decide, by decide, by simp; omega⟩
  · exact ⟨17, by decide, by decide, by simp; omega⟩
  · exact ⟨3, by decide, by decide, by simp; omega⟩

variable {f g : ℕ → ℂ} {b : Bool} {n : ℕ}

lemma timesTwo (F : Strict f) (G : Strict g)
    (e2 : f 2 = g 2) (ih : ∀ i, 0 < i → i < n → f i = g i)
    {x : ℕ} (ho : x % 4 = 2) (hu : x < 2*n) : f x = g x := by
  rw [show x = 2 * (x / 2) by omega]
  exact atMul F G (two_coprime _ (by omega)) e2 (ih _ (by omega) (by omega))

lemma timesFour (F : Strict f) (G : Strict g)
    (e4 : f 4 = g 4) (ih : ∀ i, 0 < i → i < n → f i = g i)
    {x : ℕ} (ho : x % 8 = 4) (hu : x < 4*n) : f x = g x := by
  rw [show x = 4 * (x / 4) by omega]
  exact atMul F G (four_coprime _ (by omega)) e4 (ih _ (by omega) (by omega))

lemma vanishing (F : Strict f) (e2 : f 2 = 0)
    {x : ℕ} (ho : x % 4 = 2) : f x = 0 := by
  rw [show x = 2*(x/2) by omega, F.mult 2 _ (two_coprime _ (by omega)), e2, zero_mul]

theorem extendPrime (F : Strict f) (e2 : f 2 = target b 2) (hl : 17 < n)
    (ih : ∀ i, 0 < i → i < n → f i = target b i)
    {t : ℕ} (ht : t.Prime) (hu : t < (if b then 4 else 2)*n) : f t = target b t := by
  by_cases h : t ≤ 17
  · exact seed F (model b) e2 t ht.pos h
  have ho := ht.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨r,hr,h17,hm⟩ := anchor b ho
  have hr' := hr.pos
  have e4 := ih 4 (by omega) (by omega)
  apply atLeft F (model b) ht hr (by omega) (ih r hr' (by omega))
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm hu
      exact timesFour F (model false) e4 ih hm (by omega)
    · simp only [↓reduceIte] at hm hu
      have he : (t+r)%4 = 2 := by omega
      have hz : target true 2 = 0 := by norm_num [target, side]
      rw [vanishing F (e2.trans hz) he, vanishing (model true) hz he]
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm hu
      exact timesTwo F (model false) e2 ih (by omega) (by omega)
    · simp only [↓reduceIte] at hm hu
      exact timesFour F (model true) e4 ih (by omega) (by omega)

theorem factor_data (b : Bool) (n : ℕ) :
    (factor b n).Coprime n ∧ target b (factor b n) ≠ 0 ∧
    factor b n ≤ (if b then 4 else 2) := by
  by_cases h : n % 2 = 0
  · cases b <;> norm_num [factor,h,target,sq,side]
  have ho : n%2 = 1 := by omega
  cases b
  · exact ⟨by simpa [factor,h] using two_coprime n ho, by norm_num [target,factor,h,sq],
      by norm_num [factor,h]⟩
  · exact ⟨by simpa [factor,h] using four_coprime n ho, by norm_num [target,factor,h,side],
      by norm_num [factor,h]⟩

theorem firstBlock (F : Strict f) (e2 : f 2 = target b 2) :
    ∀ n : ℕ, 0 < n → n ≤ 10000 → f n = target b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hu
    by_cases h : n ≤ 17
    · exact seed F (model b) e2 n hn h
    have ih' : ∀ i, 0 < i → i < n → f i = target b i :=
      fun i hi hi' => ih i hi' hi (by omega)
    have ep := fun (t : ℕ) (ht : t.Prime) (hlt : t < (if b then 4 else 2)*n) =>
      extendPrime F e2 (by omega : 17 < n) ih' ht hlt
    apply agreeOnFactors F (model b) hn
    intro p e hp he hd
    have le := Nat.le_of_dvd hn hd
    rcases lt_or_eq_of_le le with lt | eq
    · exact ih' _ (pow_pos hp.pos _) lt
    by_cases he' : e = 1
    · rw [he',pow_one] at eq ⊢
      exact ep _ hp (by split <;> omega)
    obtain ⟨r,q,hr,hq,hqr,hs,hg⟩ :=
      smallPair b p e hp (by omega) (by omega) (by omega)
    rw [eq] at hs hg ⊢
    obtain ⟨hc,hz,hb⟩ := factor_data b n
    have hu' := Nat.mul_le_mul_right n hb
    have := hq.pos
    refine remove F (model b) hc ?_ hz ?_
    · apply ih'
      · unfold factor; split_ifs <;> omega
      · unfold factor; split_ifs <;> omega
    · rw [← hs]
      exact atSum F (model b) hr hq hqr (ep _ hr (by omega)) (ep _ hq (by omega))
        (ih' _ (by omega) hg)

end PrimeLaw
