import SkyArithmetic

namespace RecamanSky
open Finset

variable {a : ℕ → ℕ} {s t n K b : ℕ}

def localPath (a : ℕ → ℕ) (n : ℕ) (c : ℤ) : Path :=
  fun i => bal a (n+i) - bal a n - c

def high (a : ℕ → ℕ) (n : ℕ) : ℕ := top (fun i => a i) n

theorem le_high (h : s ≤ n) : a s ≤ high a n := by
  exact_mod_cast le_top (u := fun i => (a i : ℤ)) h

theorem high_le {m : ℕ} : high a n ≤ m ↔ ∀ i ≤ n, a i ≤ m := by
  simp [high, top_le]

theorem small_multiple {m x y : ℤ} (hy : -m < y ∧ y < m) (he : m*x = y) :
    x = 0 := by
  have hm : 0 < m := by omega
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · have := mul_le_mul_of_nonneg_left (show x ≤ -1 by omega) hm.le
    linarith
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ x by omega) hm.le
    linarith

/-- At high altitude a collision inside a short window is exactly a
zero-area event. -/
theorem Rec.local_hit (P : Rec a) (hn : (K:ℤ)^2 < n) (hs : s < t)
    (ht : t < K) (c : ℤ) :
    (a (n+t) : ℤ) - a (n+s) = (n+t:ℕ)+1 ↔ Window (localPath a n c) s t := by
  let m : ℤ := (n+t:ℕ)+1
  let A := ∑ i ∈ range (t-s+1), (bal a (n+s+i)-bal a (n+s))
  have hm : (K:ℤ)^2 < m := by unfold m; omega
  have hb : -m < A ∧ A < m := by
    have he : ∀ i ∈ range (t-s+1), -(K:ℤ) ≤ bal a (n+s+i)-bal a (n+s) ∧
        bal a (n+s+i)-bal a (n+s) ≤ (K:ℤ) := by
      intro i hi
      rw [mem_range] at hi
      have h₁ := (P.walk (n+t)).bound (s := n+s) (t := n+s+i) (by omega) (by omega)
      have h₂ := (P.walk (n+t)).lower (s := n+s) (t := n+s+i) (by omega) (by omega)
      omega
    have hl : ∑ _i ∈ range (t-s+1), -(K:ℤ) ≤ A :=
      sum_le_sum (fun i hi => (he i hi).1)
    have hu : A ≤ ∑ _i ∈ range (t-s+1), (K:ℤ) :=
      sum_le_sum (fun i hi => (he i hi).2)
    rw [sum_const,card_range,nsmul_eq_mul] at hl hu
    have hk := mul_le_mul_of_nonneg_right (show ((t-s+1:ℕ):ℤ) ≤ K by omega)
      (show (0:ℤ) ≤ K by omega)
    constructor <;> linarith
  have he := P.area (n+s) (t-s)
  rw [show n+s+(t-s) = n+t by omega] at he
  change (a (n+t) : ℤ) - a (n+s) = m*(bal a (n+t)-bal a (n+s)) - A at he
  have hw : ∑ i ∈ range (t-s+1), (localPath a n c (s+i)-localPath a n c s) = A := by
    refine sum_congr rfl fun i _ => ?_
    simp only [localPath,← Nat.add_assoc]
    omega
  unfold Window
  rw [hw]
  simp only [localPath]
  change (a (n+t) : ℤ) - a (n+s) = m ↔ _
  constructor
  · intro ha
    have hd := small_multiple (x := bal a (n+t)-bal a (n+s)-1) hb (by linarith)
    have hx : bal a (n+t)-bal a (n+s) = 1 := by omega
    rw [hx,mul_one] at he
    exact ⟨hs,by omega,by omega⟩
  · rintro ⟨_,hd,ha⟩
    rw [show bal a (n+t)-bal a (n+s) = 1 by omega,ha] at he
    simpa using he

theorem Rec.window_play (P : Rec a) (hn : ((K:ℤ)+1)^2 ≤ n) {c : ℕ}
    (hc : (high a n:ℤ) ≤ a n + n*(c:ℤ)) :
    Play (localPath a n c) K := by
  refine ⟨by simp [localPath],?_,?_⟩
  · intro t _
    have := (P.walk (n+t+1)) (n+t) (by omega)
    simp only [localPath,← Nat.add_assoc]
    omega
  intro t ht h
  simp only [localPath] at h
  have hh : (high a n:ℤ) + ((n+t:ℕ):ℤ) + 1 < a (n+t) := by
    have hb := (P.coarse n t).1
    have hc' := mul_le_mul_of_nonneg_left
      (show (c:ℤ)+2 ≤ bal a (n+t)-bal a n by omega) (show (0:ℤ) ≤ n by omega)
    have ht' : (t:ℤ) < K := by omega
    rw [Nat.cast_add]
    nlinarith [show (0:ℤ) ≤ t by omega]
  have hm : (K:ℤ)^2 < n := by nlinarith [show (0:ℤ) ≤ K by omega]
  have ha : n+t+1 < a (n+t) := by omega
  have hs : ¬fresh a (n+t) ↔ Witness (localPath a n c) t := by
    constructor
    · intro hf
      unfold fresh at hf
      push Not at hf
      obtain ⟨i,hi,hi'⟩ := hf ha
      have hlo : n < i := by
        by_contra! hle
        have := le_high (a := a) hle
        omega
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hlo.le
      have hst : s < t := by
        by_contra! h'
        have he : s = t := by omega
        rw [he] at hi'
        omega
      exact ⟨s,(P.local_hit hm hst ht c).mp (by omega)⟩
    · rintro ⟨s,hw⟩ hf
      have hst := hw.1
      have := (P.local_hit hm hst ht c).mpr hw
      exact hf.2 (n+s) (by omega) (by omega)
  unfold Forced
  rw [← hs]
  simp only [localPath,← Nat.add_assoc]
  rcases P.bal_step (n+t) with ⟨hb,hf⟩|⟨hb,hf⟩
  · exact iff_of_false (by omega) (by tauto)
  · exact iff_of_true (by omega) hf



theorem offset_bound {a m : ℕ} (ha : a ≤ m) (hn : 0 < n) :
    ∃ c : ℕ, (m:ℤ) ≤ a + n*(c:ℤ) ∧ (a:ℤ) + n*(c:ℤ) ≤ m+n := by
  let c := (m-a)/n + 1
  have h₁ := Nat.mul_div_le (m-a) n
  have h₂ := Nat.mod_lt (m-a) hn
  have h₃ := Nat.mod_add_div (m-a) n
  have h₄ : m ≤ a+n*c ∧ a+n*c ≤ m+n := by
    unfold c
    rw [Nat.mul_add,mul_one]
    omega
  exact ⟨c,by exact_mod_cast h₄⟩

theorem Rec.high_step (P : Rec a) (hn : (K+1)^2 ≤ n) :
    high a (n+K) ≤ high a n + n*(R K+2) := by
  have hn' : ((K:ℤ)+1)^2 ≤ n := by exact_mod_cast hn
  have hpos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by omega)) hn
  obtain ⟨c,hc,hc'⟩ := offset_bound (le_high (a := a) (le_refl n)) hpos
  have hp := P.window_play hn' hc
  refine high_le.mpr fun i hi => ?_
  by_cases h : i ≤ n
  · have := le_high (a := a) h
    omega
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
    have ht : t ≤ K := by omega
    have hb := (hp.prefix ht).le_R ht
    simp only [localPath] at hb
    have he := mul_le_mul_of_nonneg_left
      (show bal a (n+t)-bal a n ≤ (c:ℤ)+R K by omega) (show (0:ℤ) ≤ n by omega)
    have hc'' := (P.coarse n t).2
    have hu : (a (n+t):ℤ) ≤ high a n + n*((R K:ℤ)+2) := by
      nlinarith [show (t:ℤ) ≤ K by omega,show (0:ℤ) ≤ t by omega]
    exact_mod_cast hu

theorem Rec.block_bound (P : Rec a) (hk : 0 < K) (n : ℕ) :
    K * high a n ≤ K * high a ((K+1)^2+K) + n^2*(R K+2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ (K+1)^2+K
    · have he : high a n ≤ high a ((K+1)^2+K) := top_mono hn
      exact (Nat.mul_le_mul_left K he).trans (Nat.le_add_right _ _)
    · have hs := P.high_step (K := K) (n := n-K) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at hs
      have hi := ih (n-K) (by omega)
      have hd : (n-K)^2 + K*(n-K) ≤ n^2 := by
        calc
          _ = ((n-K)+K)*(n-K) := by ring
          _ ≤ _ := by rw [Nat.sub_add_cancel (by omega),sq]; exact Nat.mul_le_mul_left _ (by omega)
      have h₁ := Nat.mul_le_mul_right (R K+2) hd
      have h₂ := Nat.mul_le_mul_left K hs
      linarith only [hi,h₁,h₂]

/-- Without a positive periodic orbit, the two error terms are arbitrarily
small apart from a fixed constant. No periodicity conjecture is assumed
in the preceding results about the game itself. -/
theorem Rec.small (P : Rec a) (ha : NoCycle) (b : ℕ) :
    ∃ C : ℕ, ∀ n, b*a n ≤ n^2 + C ∧
      (0 : ℤ) ≤ bal a n ∧ (b:ℤ)*bal a n ≤ 2*n+C := by
  obtain ⟨K,hk,hb⟩ := no_cycle_block ha b
  let C := b * high a ((K+1)^2+K)
  have H : ∀ n, b*a n ≤ n^2+C := by
    intro n
    have h₁ := Nat.mul_le_mul_left b (P.block_bound hk n)
    have h₂ := Nat.mul_le_mul_left (n^2) hb
    have h₃ := Nat.mul_le_mul_left (K*b) (le_high (a := a) (le_refl n))
    apply Nat.le_of_mul_le_mul_left _ hk
    unfold C
    linarith only [h₁,h₂,h₃]
  refine ⟨C,fun n => ⟨H n,P.nonneg n,?_⟩⟩
  apply P.bal_bound
  intro i
  exact_mod_cast H i

#print axioms Rec.local_hit
#print axioms Rec.window_play
#print axioms Rec.block_bound
#print axioms Rec.small

end RecamanSky
