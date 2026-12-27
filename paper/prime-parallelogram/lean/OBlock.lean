import OClass

/-! Which positions can be nonzero in the degenerate branch? -/
namespace PrimeLaw.OddPairs

/-- A unitary divisor and its complementary factor are coprime. -/
def Block (n d : ℕ) : Prop := ∃ u, n = d*u ∧ d.Coprime u

def Endpoint (d : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < q ∧ q < p ∧ (d = p+q ∨ d = p-q)

def Forbidden (d : ℕ) : Prop := d.Prime ∨ Endpoint d

lemma block_one (n : ℕ) : Block n 1 := ⟨n,(one_mul n).symm,Nat.coprime_one_left _⟩

lemma block_mul {a b n : ℕ} (hn : 0 < n) (hc : a.Coprime b) :
    Block n (a*b) ↔ Block n a ∧ Block n b := by
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨ha,hb⟩ := Nat.coprime_mul_iff_left.mp h
    exact ⟨⟨b*u,hu.trans (mul_assoc _ _ _),hc.mul_right ha⟩,
      ⟨a*u,by rw [hu,mul_comm a b,mul_assoc],hc.symm.mul_right hb⟩⟩
  · rintro ⟨⟨u,hu,ha⟩,⟨v,hv,hb⟩⟩
    have ha' : a ∣ n := ⟨u,hu⟩
    have hb' : b ∣ n := ⟨v,hv⟩
    have hpa : 0 < a := Nat.pos_of_dvd_of_pos ha' hn
    have hpb : 0 < b := Nat.pos_of_dvd_of_pos hb' hn
    obtain ⟨w,hw⟩ := hc.mul_dvd_of_dvd_of_dvd ha' hb'
    have ha'' : u = b*w := Nat.eq_of_mul_eq_mul_left hpa (by rw [← hu,hw,mul_assoc])
    have hb'' : v = a*w := Nat.eq_of_mul_eq_mul_left hpb (by rw [← hv,hw,mul_comm a b,mul_assoc])
    rw [ha''] at ha
    rw [hb''] at hb
    exact ⟨w,hw,(ha.of_dvd_right (dvd_mul_left _ _)).mul_left
      (hb.of_dvd_right (dvd_mul_left _ _))⟩

open scoped Classical in
noncomputable def witness (n d : ℕ) : ℂ := if Block n d then 1 else 0

lemma witness_mul {n : ℕ} (hn : 0 < n) (a b : ℕ) (h : a.Coprime b) :
    witness n (a*b) = witness n a * witness n b := by
  classical
  simp only [witness,block_mul hn h]
  by_cases ha : Block n a <;> by_cases hb : Block n b <;> simp [ha,hb]

lemma Degenerate.zero {f : ℕ → ℂ} (H : Degenerate f) (F : Law f)
    {d : ℕ} (h : Forbidden d) : f d = 0 := by
  rcases h with hp|⟨p,q,hp,hq,ho,ht,rfl|rfl⟩
  · by_cases e : d = 2
    · exact e.symm ▸ H.1
    exact H.2.1 d hp (lt_of_le_of_ne hp.two_le (Ne.symm e))
  · have := hp.eq_two_or_odd.resolve_left (by omega)
    have := hq.eq_two_or_odd.resolve_left (by omega)
    by_cases he : 4 ∣ p+q
    · exact (H.2.2 p q hp hq ho ht).1 he
    exact vanishing F H.1 (by omega)
  · have := hp.eq_two_or_odd.resolve_left (by omega)
    have := hq.eq_two_or_odd.resolve_left (by omega)
    by_cases he : 4 ∣ p-q
    · exact (H.2.2 p q hp hq ho ht).2 he
    exact vanishing F H.1 (by omega)

/-- The zero set forced by the degenerate branch is exact, including composites. -/
theorem forced_zero {n : ℕ} (hn : 0 < n) :
    (∀ f : ℕ → ℂ, Law f → f 2 = 0 → f 3 = 0 → f n = 0) ↔
    ∃ d, Block n d ∧ Forbidden d := by
  classical
  constructor
  · intro h
    by_contra! he
    have hz (d : ℕ) (hd : Forbidden d) : witness n d = 0 := by
      have : ¬Block n d := fun hb => he d hb hd
      simp [witness,this]
    have H : Degenerate (witness n) :=
      ⟨hz 2 (.inl Nat.prime_two),fun p hp _ => hz p (.inl hp),
        fun p q hp hq ho ht => ⟨fun _ => hz _ (.inr ⟨p,q,hp,hq,ho,ht,.inl rfl⟩),
          fun _ => hz _ (.inr ⟨p,q,hp,hq,ho,ht,.inr rfl⟩)⟩⟩
    have F : Law (witness n) := ⟨by simp [witness,block_one],witness_mul hn,
      H.pair (witness_mul hn)⟩
    have hh := h _ F H.1 (H.2.1 3 Nat.prime_three (by decide))
    have hb : Block n n := ⟨1,(mul_one n).symm,Nat.coprime_one_right _⟩
    simp [witness,hb] at hh
  · rintro ⟨d,⟨u,hu,hc⟩,hd⟩ f F h₂ h₃
    rw [hu,F.mult _ _ hc,(degenerate F h₂ h₃).zero F hd,zero_mul]

lemma block_prime_power {j d l : ℕ} (hl : l.Prime) (hd : Block (l^j) d) :
    d = 1 ∨ d = l^j := by
  obtain ⟨u,hu,hc⟩ := hd
  by_cases h : d = 1
  · exact .inl h
  right
  by_cases he : u = 1
  · rw [he,mul_one] at hu
    exact hu.symm
  have hh (x : ℕ) (hx : x ≠ 1) (hx' : x ∣ l^j) : l ∣ x := by
    obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd hx
    have := hp.dvd_of_dvd_pow (hpx.trans hx')
    exact (Nat.prime_dvd_prime_iff_eq hp hl).mp this ▸ hpx
  have hv := hh d h ⟨u,hu⟩
  have hw := hh u he ⟨d,hu.trans (mul_comm _ _)⟩
  exact False.elim (hl.coprime_iff_not_dvd.mp (hc.of_dvd_left hv) hw)

theorem dyadic_iff {j : ℕ} (hj : 2 ≤ j) :
    (∀ f : ℕ → ℂ, Law f → f 2 = 0 → f 3 = 0 → f (2^j) = 0) ↔ Endpoint (2^j) := by
  rw [forced_zero (by positivity)]
  constructor
  · rintro ⟨d,hd,h⟩
    rcases block_prime_power Nat.prime_two hd with rfl|rfl
    · rcases h with hp|⟨p,q,hp,hq,ho,ht,he⟩
      · exact False.elim (Nat.not_prime_one hp)
      have h1 := hp.eq_two_or_odd.resolve_left (by omega)
      have h2 := hq.eq_two_or_odd.resolve_left (by omega)
      omega
    rcases h with hp|hh
    · have hd' : 2 ∣ 2^j := dvd_pow_self _ (by omega)
      have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd'
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hj
      omega
    exact hh
  · exact fun h => ⟨_,⟨1,(mul_one _).symm,Nat.coprime_one_right _⟩,.inr h⟩

end PrimeLaw.OddPairs
