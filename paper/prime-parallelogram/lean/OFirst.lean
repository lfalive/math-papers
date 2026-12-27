import OSeed

namespace PrimeLaw.OddPairs

structure Match (f g : ℕ → ℂ) (b : Bool) : Prop where
  left : Law f
  right : Law g
  e2 : f 2 = g 2
  e3 : f 3 = g 3
  nz : g 2 ≠ 0 ∨ g 4 ≠ 0
  odd : ∀ u : ℕ, u%2 = 1 → g u ≠ 0
  branch : b = true ↔ g 2 = 0

variable {f g : ℕ → ℂ} {b : Bool} {n : ℕ}

lemma Match.base (R : Match f g b) : ∀ i : ℕ, 0 < i → i ≤ 17 → f i = g i :=
  seed R.left R.right R.e2 R.e3 R.nz

lemma timesTwo (F : Law f) (G : Law g)
    (e2 : f 2 = g 2) (ih : ∀ i, 0 < i → i < n → f i = g i)
    {x : ℕ} (ho : x % 4 = 2) (hu : x < 2*n) : f x = g x := by
  rw [show x = 2 * (x / 2) by omega]
  exact atMul F G (two_coprime _ (by omega)) e2 (ih _ (by omega) (by omega))

lemma timesFour (F : Law f) (G : Law g)
    (e4 : f 4 = g 4) (ih : ∀ i, 0 < i → i < n → f i = g i)
    {x : ℕ} (ho : x % 8 = 4) (hu : x < 4*n) : f x = g x := by
  rw [show x = 4 * (x / 4) by omega]
  exact atMul F G (four_coprime _ (by omega)) e4 (ih _ (by omega) (by omega))

lemma vanishing (F : Law f) (e2 : f 2 = 0)
    {x : ℕ} (ho : x % 4 = 2) : f x = 0 := by
  rw [show x = 2*(x/2) by omega, F.mult 2 _ (two_coprime _ (by omega)), e2, zero_mul]

theorem extendPrime (R : Match f g b) (hl : 17 < n)
    (ih : ∀ i, 0 < i → i < n → f i = g i)
    {t : ℕ} (ht : t.Prime) (hu : t < (if b then 4 else 2)*n) : f t = g t := by
  by_cases h : t ≤ 17
  · exact R.base t ht.pos h
  have ho := ht.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨r,hr,h17,hm⟩ := anchor b ho
  have hr' := hr.two_le
  have hro : 2 < r := by cases b <;> simp at hm <;> omega
  have e4 := ih 4 (by omega) (by omega)
  apply atLeft R.left R.right ht hr hro (by omega) (ih r hr.pos (by omega))
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm hu
      exact timesFour R.left R.right e4 ih hm (by omega)
    · simp only [↓reduceIte] at hm hu
      have he : (t+r)%4 = 2 := by omega
      have hz := R.branch.mp rfl
      rw [vanishing R.left (R.e2.trans hz) he, vanishing R.right hz he]
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm hu
      exact timesTwo R.left R.right R.e2 ih (by omega) (by omega)
    · simp only [↓reduceIte] at hm hu
      exact timesFour R.left R.right e4 ih (by omega) (by omega)

theorem factor_data (R : Match f g b) (n : ℕ) :
    (factor b n).Coprime n ∧ g (factor b n) ≠ 0 ∧
    factor b n ≤ (if b then 4 else 2) := by
  by_cases h : n % 2 = 0
  · simp only [factor,h,↓reduceIte,R.right.unit]
    exact ⟨Nat.coprime_one_left _,one_ne_zero,by cases b <;> decide⟩
  have ho : n%2 = 1 := by omega
  cases b
  · exact ⟨by simpa [factor,h] using two_coprime n ho, by simpa [factor,h] using mt R.branch.mpr (by decide : false ≠ true),
      by norm_num [factor,h]⟩
  · exact ⟨by simpa [factor,h] using four_coprime n ho, by simpa [factor,h] using R.nz.resolve_left (not_not.mpr (R.branch.mp rfl)),
      by norm_num [factor,h]⟩

theorem firstBlock (R : Match f g b) :
    ∀ n : ℕ, 0 < n → n ≤ 10000 → f n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hu
    by_cases h : n ≤ 17
    · exact R.base n hn h
    have ih' : ∀ i, 0 < i → i < n → f i = g i :=
      fun i hi hi' => ih i hi' hi (by omega)
    have ep := fun (t : ℕ) (ht : t.Prime) (hlt : t < (if b then 4 else 2)*n) =>
      extendPrime R (by omega : 17 < n) ih' ht hlt
    apply agreeOnFactors R.left R.right hn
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
    obtain ⟨hc,hz,hb⟩ := factor_data R n
    have hu' := Nat.mul_le_mul_right n hb
    have := hq.two_le
    have hodd : 2 < q := by
      have hor := hr.eq_two_or_odd.resolve_left (by omega)
      have : factor b n * n % 2 = 0 := by
        unfold factor
        split_ifs <;> omega
      omega
    refine remove R.left R.right hc ?_ hz ?_
    · apply ih'
      · unfold factor; split_ifs <;> omega
      · unfold factor; split_ifs <;> omega
    · rw [← hs]
      exact atSum R.left R.right hr hq hodd hqr (ep _ hr (by omega)) (ep _ hq (by omega))
        (ih' _ (by omega) hg)

theorem onGood (R : Match f g b) {m : ℕ} (hm : Good m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → f p = g p) :
    f m = g m := by
  apply agreeOnFactors R.left R.right hm.1
  intro p e h he hd
  by_cases h₁ : e = 1
  · rw [h₁, pow_one] at hd ⊢
    exact hp p h hd
  exact firstBlock R _ (pow_pos h.pos _) (hm.2 p e h (by omega) hd)

theorem onPrimes (h : PrimeStep) (R : Match f g b) :
    ∀ p : ℕ, p.Prime → f p = g p := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp
    by_cases h₀ : p ≤ 10000
    · exact firstBlock R p hp.pos h₀
    obtain ⟨q,hq,h2,hlt,hs,hd⟩ := h p hp (by omega)
    have ho := hp.eq_two_or_odd.resolve_left (by omega)
    have hq' := hq.eq_two_or_odd.resolve_left (by omega)
    apply atLeft R.left R.right hp hq h2 hlt (ih q hlt hq)
    · apply onGood R hs
      intro r hr hrd
      exact ih r (proper (by omega) hs.1 (by omega) (by omega) hr hrd) hr
    · apply onGood R hd
      intro r hr hrd
      exact ih r (proper (by omega) hd.1 (by omega) (by omega) hr hrd) hr

end PrimeLaw.OddPairs
