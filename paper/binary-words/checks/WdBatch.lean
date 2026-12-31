import WdSplit

open Finset
namespace BinaryDictionary

/-- Geometry of the reflected interval. Thus both inner variables may be
truncated on a scale depending on the batch, uniformly over its targets. -/
structure Batch (k h A b : ℕ) : Prop where
  low : 2^k/2 ≤ b
  high : b+micro k h ≤ 2*2^k
  left : 2^k/4 ≤ A-b-micro k h
  right : A-b+micro k h < 2^k/2
  room : b+micro k h ≤ A
  words : ∀ q ∈ Ico b (b+micro k h), Dictionary h k q

theorem batch {k h : ℕ} (hh : 0<h) (hk : length h+6 ≤ k)
    (A : ℕ) (ha : 2^k ≤ A) (ha' : A < 2*2^k) : ∃ b, Batch k h A b := by
  obtain ⟨he,_,hhp,hml⟩ := scales hk
  let g := macroSize k
  have hg : 0<g := Nat.two_pow_pos _
  have hg' := Nat.mod_lt A hg
  have h0 := Nat.mod_add_div A g
  let base := g*(A/g-24)
  have hd : macroSize k ∣ base := dvd_mul_right _ _
  have e : base = g*(A/g)-24*g := by unfold base; rw [Nat.mul_sub,mul_comm g 24]
  obtain ⟨b,h1,h2,h3⟩ := high_code hh hk base hd
  change 64*g = _ at he
  change _ ≤ g at hml
  change _ ≤ base+g at h2
  refine ⟨b,?_,?_,?_,?_,?_,h3⟩ <;> omega

theorem reflect {k h A b : ℕ} (hb : Batch k h A b)
    {n q : ℕ} (hn : n ∈ Ico A (A+micro k h)) (hq : q ∈ Ico b (b+micro k h)) :
    q ≤ n ∧ n-q ∈ Ico (A-b-micro k h) (A-b+micro k h) ∧
      n-q ∈ Ico (2^k/4) (2^k/2) := by
  obtain ⟨h1,h2,h3,h4,h5,_⟩ := hb
  simp only [mem_Ico] at *
  omega

def PrimePair (p q : ℕ) := p.Prime ∧ q.Prime

theorem split_batch {k h : ℕ} (hh : 0<h) (hk : length h+6 ≤ k) :
    ∃ c < stride h, c%2=1 ∧ ∀ A, 2^k ≤ A → A < 2*2^k →
      ∃ b, Batch k h A b ∧ ∀ n ∈ Ico A (A+micro k h),
        (∃ q ∈ Ico b (b+micro k h), n-q ≡ c [MOD stride h] ∧ PrimePair (n-q) q) →
        Pair PrimePair k n h := by
  obtain ⟨c,hc,hc',hp⟩ := low_code hh hk
  refine ⟨c,hc,hc',fun A h1 h2 => ?_⟩
  obtain ⟨b,hb⟩ := batch hh hk A h1 h2
  refine ⟨b,hb,fun n hn h => ?_⟩
  obtain ⟨q,hq,hc,hpq⟩ := h
  obtain ⟨hle,_,hi⟩ := reflect hb hn hq
  exact ⟨n-q,hi,by rwa [Nat.sub_sub_self hle],hp _ hc,
    by rw [Nat.sub_sub_self hle]; exact hb.words q hq⟩

theorem split_data {k : ℕ} (hk : 16384 ≤ k) :
    let h := Nat.log 2 k - 3
    500*(length h+6) ≤ 63*k ∧
      ∃ c < stride h, c%2=1 ∧ ∀ A, 2^k ≤ A → A < 2*2^k →
        ∃ b, Batch k h A b ∧ ∀ n ∈ Ico A (A+micro k h),
          (∃ q ∈ Ico b (b+micro k h), n-q ≡ c [MOD stride h] ∧ PrimePair (n-q) q) →
          Pair PrimePair k n h := by
  obtain ⟨h1,h2⟩ := split_cost hk
  exact ⟨h2,split_batch h1 (by omega)⟩

end BinaryDictionary

#print axioms BinaryDictionary.batch
#print axioms BinaryDictionary.reflect
#print axioms BinaryDictionary.split_batch
#print axioms BinaryDictionary.split_data
