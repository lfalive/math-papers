import SkyGame

namespace RecamanSky
open Finset

/-- The same rule on a two-sided path, with its whole past available. -/
def IWitness (z : ℤ → ℤ) (t : ℤ) : Prop :=
  ∃ s < t, z t = z s + 1 ∧
    ∑ i ∈ range ((t-s).toNat+1), (z (s+i) - z s) = 0

def IRule (z : ℤ → ℤ) (t : ℤ) : Prop :=
  (z (t+1) = z t + 1 ∨ z (t+1) = z t - 1) ∧
  (z (t+1) = z t + 1 ↔ IWitness z t)

/-- Positive-drift periodic forced play. Only the increments are periodic. -/
structure Orbit (z : ℤ → ℤ) (p h : ℕ) : Prop where
  period : 0 < p
  gain : 0 < h
  translate : ∀ t k : ℤ, z (t+k*p) = z t + k*h
  rule : ∀ t, IRule z t

def Cycle (p h : ℕ) : Prop := ∃ z, Orbit z p h

variable {u : Path} {z : ℤ → ℤ} {p h N n t d : ℕ}

theorem iw_move {a b : ℤ} (H : ∀ i : ℤ, z (i+a) = z i + b) (t : ℤ) :
    IWitness z (t+a) ↔ IWitness z t := by
  constructor
  · rintro ⟨s,hs,ht,ha⟩
    obtain ⟨s,rfl⟩ : ∃ i, s = i+a := ⟨s-a,by omega⟩
    rw [H,H] at ht
    rw [show t+a-(s+a)=t-s by omega] at ha
    refine ⟨s,by omega,by omega,?_⟩
    rw [← ha]
    exact sum_congr rfl fun i _ => by
      rw [show s+a+i=s+i+a by omega,H,H]; omega
  · rintro ⟨s,hs,ht,ha⟩
    refine ⟨s+a,by omega,by rw [H,H]; omega,?_⟩
    rw [show t+a-(s+a)=t-s by omega, ← ha]
    exact sum_congr rfl fun i _ => by
      rw [show s+a+i=s+i+a by omega,H,H]; omega

theorem irule_move {a b : ℤ} (H : ∀ i : ℤ, z (i+a) = z i + b) (t : ℤ) :
    IRule z (t+a) ↔ IRule z t := by
  unfold IRule
  rw [show t+a+1=t+1+a by omega, H, H, iw_move H]
  grind

theorem iw_finite {a c : ℤ}
    (H : ∀ i ≤ t, z (a+i) = u (d+i) + c)
    (Hu : ∀ i < d, u i + 1 < u (d+t))
    (Hz : ∀ i < a, z i + 1 < z (a+t)) :
    IWitness z (a+t) ↔ Witness u (d+t) := by
  constructor
  · rintro ⟨s,hs,hst,ha⟩
    have hsa : a ≤ s := by
      by_contra! hf
      have := Hz _ hf
      omega
    obtain ⟨k,rfl⟩ : ∃ i : ℕ, s = a+i := ⟨(s-a).toNat,by omega⟩
    rw [H t le_rfl, H k (by omega)] at hst
    refine ⟨d+k,by omega,by omega,?_⟩
    rw [show (a+t-(a+k)).toNat=t-k by omega] at ha
    rw [Nat.add_sub_add_left,← ha]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show a+(k:ℤ)+i=a+↑(k+i) by omega, H (k+i) (by omega), H k (by omega)]
    rw [Nat.add_assoc]
    omega
  · rintro ⟨s,hs,hst,ha⟩
    have hsd : d ≤ s := by
      by_contra! hf
      have := Hu _ hf
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hsd
    refine ⟨a+k,by omega,by rw [H t le_rfl,H k (by omega)]; omega,?_⟩
    rw [Nat.add_sub_add_left] at ha
    rw [show (a+t-(a+k)).toNat=t-k by omega, ← ha]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show a+(k:ℤ)+i=a+↑(k+i) by omega, H (k+i) (by omega), H k (by omega)]
    rw [Nat.add_assoc]
    omega

theorem Orbit.cut (O : Orbit z p h) :
    ∃ a : ℤ, ∀ N, Play (fun i => z (a+i) - z a) N := by
  obtain ⟨r,hr,hm⟩ := exists_max_image (range p) (fun i => z i)
    ⟨0,mem_range.mpr O.period⟩
  have hp : (0 : ℤ) < p := by exact_mod_cast O.period
  have hold : ∀ i < (r : ℤ), z i ≤ z r := by
    intro i hi
    by_cases h0 : i < 0
    · have hq := Int.ediv_neg_of_neg_of_pos h0 hp
      have he := Int.emod_nonneg i hp.ne'
      have ht := Int.emod_lt_of_pos i hp
      have hq' := mul_nonpos_of_nonpos_of_nonneg hq.le (show (0:ℤ) ≤ h by omega)
      have hz := O.translate (i % p) (i / p)
      rw [mul_comm (i / (p:ℤ)) (p:ℤ), Int.emod_add_mul_ediv] at hz
      have hh := hm (i % p).toNat (mem_range.mpr (by omega))
      rw [Int.toNat_of_nonneg he] at hh
      omega
    · have hh := hm i.toNat (mem_range.mpr (by rw [mem_range] at hr; omega))
      rw [Int.toNat_of_nonneg (by omega)] at hh
      exact hh
  refine ⟨r,fun _ => ⟨by simp,?_,?_⟩⟩
  · intro t _
    have hw := (O.rule (r+t)).1
    simp only [Nat.cast_add, Nat.cast_one, ← add_assoc]
    omega
  · intro t _ ht
    change 2 ≤ z (r+t) - z r at ht
    have hw := iw_finite (z := z) (u := fun i => z (r+i)-z r)
      (d := 0) (a := r) (c := z r) (t := t)
      (by intros; simp) (by intros; omega) (fun i hi => by have := hold i hi; omega)
    simp only [zero_add] at hw
    have hs := (O.rule (r+t)).2
    unfold Forced
    rw [← hw,← hs]
    simp only [Nat.cast_add, Nat.cast_one, ← add_assoc]
    omega

theorem R_mul (k n : ℕ) : R (k*n) ≤ k*R n := by
  induction k with
  | zero => simpa using R_le_self 0
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    obtain ⟨u,t,ht,P,he⟩ := R_isReachable (k*n+n)
    by_cases hs : t ≤ k*n
    · have := P.le_R hs
      omega
    · have hb := P.increment (t := k*n) (by omega) ht le_rfl
      have ha : top u (k*n) ≤ R (k*n) :=
        top_le.mpr fun _ hi => (P.prefix (hi.trans (by omega))).le_R hi
      have := le_top (u := u) (le_refl t)
      omega

theorem Cycle.le_reach (O : Cycle p h) (n : ℕ) : n*h ≤ p*R n := by
  obtain ⟨z,O⟩ := O
  obtain ⟨a,ha⟩ := O.cut
  have hb := (ha (p*n)).le_R le_rfl
  rw [Nat.mul_comm p n,Nat.cast_mul,O.translate] at hb
  have hc : n*h ≤ R (n*p) := by
    have hd : ((n*h:ℕ) : ℤ) ≤ R (n*p) := by rw [Nat.cast_mul]; omega
    exact_mod_cast hd
  rw [Nat.mul_comm n p] at hc
  exact hc.trans (R_mul p n)

theorem Cycle.gain_le (O : Cycle p h) : h ≤ p := by
  have := O.le_reach 1
  have h1 := Nat.mul_le_mul_left p (R_le_self 1)
  omega

#print axioms Orbit.cut
#print axioms Cycle.le_reach

end RecamanSky
