import SkyOrbit

/-! An area obstruction from the last visits of a climbing trajectory. -/
namespace RecamanSky.LastExit
open Finset

variable {z : ℤ → ℤ} {p h : ℕ}

/-- The last time at or below a specified height. -/
structure Ladder (z : ℤ → ℤ) (t : ℤ → ℤ) : Prop where
  hits : ∀ k, z (t k) = k
  after : ∀ k j, t k < j → k < z j

theorem ladder_exists (O : Orbit z p h) : ∃ t, Ladder z t := by
  have hp : (0 : ℤ) < p := by exact_mod_cast O.period
  have hh : (0 : ℤ) < h := by exact_mod_cast O.gain
  obtain ⟨r,_,hr⟩ := exists_min_image (range p) (fun i => z i) ⟨0,mem_range.mpr O.period⟩
  have find (k : ℤ) : ∃ a, z a = k ∧ ∀ j, a < j → k < z j := by
    let b := max 0 (k-z r)
    have bounded (i : ℤ) (hi : z i ≤ k) : i < (b+1)*p := by
      have he := Int.emod_nonneg i hp.ne'
      have hi' := Int.emod_lt_of_pos i hp
      have hm := hr (i % p).toNat (mem_range.mpr (by omega))
      rw [Int.toNat_of_nonneg he] at hm
      have hz := O.translate (i%p) (i/p)
      rw [mul_comm (i/p),Int.emod_add_mul_ediv] at hz
      by_contra! hn
      have hq : b+1 ≤ i/p := (Int.le_ediv_iff_mul_le hp).mpr hn
      have hb : 0 ≤ b := le_max_left _ _
      have hf : i/p ≤ i/p*(h:ℤ) := by
        simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ h by omega)
          (show 0 ≤ i/p by omega)
      have := le_max_right (0:ℤ) (k-z r)
      change k-z r ≤ b at this
      omega
    let q := min 0 (k-z 0)
    let a := q*p
    have ha : z a ≤ k := by
      have hb := O.translate 0 q
      rw [zero_add] at hb
      have hq : q ≤ 0 := min_le_left _ _
      have hc : q ≤ k-z 0 := min_le_right _ _
      have hd : q*(h:ℤ) ≤ q := by
        simpa using mul_le_mul_of_nonpos_left (show (1:ℤ) ≤ h by omega) hq
      change z (q*p) ≤ k
      omega
    let S := (Ico a ((b+1)*p)).filter (fun i => z i ≤ k)
    have hs : a ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,bounded a ha⟩,ha⟩
    obtain ⟨m,hm,hmax⟩ := exists_max_image S id ⟨a,hs⟩
    have ha' : a ≤ m := hmax a hs
    have hb' := (mem_filter.mp hm).2
    have he (j : ℤ) (hj : m < j) : k < z j := by
      by_contra! hx
      exact (not_le.mpr hj) (hmax j (mem_filter.mpr
        ⟨mem_Ico.mpr ⟨by omega,bounded j hx⟩,hx⟩))
    exact ⟨m,by have := he (m+1) (by omega); have := (O.rule m).1; omega,he⟩
  choose t ht ht' using find
  exact ⟨t,ht,ht'⟩

variable {t : ℤ → ℤ}

theorem Ladder.mono (L : Ladder z t) : StrictMono t := by
  intro a b h
  by_contra! he
  rcases he.eq_or_lt with w|w
  · have e := L.hits b
    rw [w,L.hits] at e
    omega
  · have e := L.after b (t a) w
    rw [L.hits] at e
    omega

def area (z : ℤ → ℤ) (k a b : ℤ) : ℤ :=
  ∑ j ∈ Ioc a b, (z j - k)

theorem split_area {a b c k : ℤ} (ha : a ≤ b) (hb : b ≤ c) :
    area z k a c = area z k a b + area z k b c := by
  have h : Ioc a c = Ioc a b ∪ Ioc b c := by
    ext i
    simp only [mem_Ioc,mem_union]
    omega
  unfold area
  rw [h,sum_union]
  exact disjoint_left.mpr fun i p q => by
    simp only [mem_Ioc] at p q
    omega

lemma area_eq {a b k : ℤ} :
    area z k a b = ∑ i ∈ range (b-a).toNat, (z (a+↑i+1)-k) := by
  refine sum_bij' (fun i _ => (i-a-1).toNat) (fun i _ => a+i+1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_Ioc] at hi
    rw [mem_range]
    omega
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Ioc]
    omega
  · intro i hi
    rw [mem_Ioc] at hi
    omega
  · intro i _
    omega
  · intro i hi
    rw [mem_Ioc] at hi
    rw [show a+↑(i-a-1).toNat+1=i by omega]

lemma area_zero {s b : ℤ}
    (hw : ∑ i ∈ range ((b-s).toNat+1), (z (s+i)-z s) = 0) :
    area z (z s) s b = 0 := by
  rw [area_eq]
  rw [sum_range_succ'] at hw
  simpa [add_assoc] using hw

/-- Consecutive heights cannot both be at the floor. -/
theorem floor_bound (step : ∀ i, z (i+1) ≠ z i) {a b r : ℤ}
    (ha : a ≤ b) (low : ∀ i, a < i → r ≤ z i) (k : ℤ) :
    (2*(r-k)+1)*(b-a) - 1 ≤ 2*area z k a b := by
  have aux (n : ℕ) :
      (2*(r-k)+1)*(n:ℤ) - 1 + (if z (a+n) = r then 0 else 1) ≤
      2 * ∑ i ∈ range n, (z (a+↑i+1)-k) := by
    induction n with
    | zero => simp; split <;> omega
    | succ n ih =>
      rw [sum_range_succ,Nat.cast_succ,← add_assoc,mul_add (2*(r-k)+1)]
      have hs := step (a+n)
      have he := low (a+n+1) (by omega)
      split_ifs at * <;> omega
  rw [area_eq]
  have he := aux (b-a).toNat
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ b-a)] at he
  split at he <;> omega

def potential (t : ℤ → ℤ) (k : ℤ) : ℤ :=
  3*(t k - t (k-3)) + t (k-1) - t (k-2)

theorem decrease (L : Ladder z t)
    (step : ∀ i, z (i+1) = z i + 1 ∨ z (i+1) = z i - 1)
    (k s : ℤ) (hs : s < t k) (hz : z s = k-1)
    (ha : area z (k-1) s (t k) = 0) (hw : t (k-4) < s) :
    potential t k + 2 ≤ potential t (k-1) := by
  have diff (i : ℤ) : z (i+1) ≠ z i := by have := step i; omega
  have h0 := L.mono (show k-1 < k by omega)
  have h1 := L.mono (show k-2 < k-1 by omega)
  have h2 := L.mono (show k-3 < k-2 by omega)
  have h3 := L.mono (show k-4 < k-3 by omega)
  have lim : s ≤ t (k-2) := by
    by_contra! h
    have hp : 0 < area z (k-1) s (t k) := by
      apply sum_pos'
      · intro i hi
        rw [mem_Ioc] at hi
        have := L.after (k-2) i (by omega)
        omega
      · exact ⟨t k,mem_Ioc.mpr ⟨hs,le_rfl⟩,by rw [L.hits];omega⟩
    omega
  have b0 := floor_bound diff h0.le (r:=k)
    (fun i hi => by have := L.after (k-1) i hi; omega) (k-1)
  have b1 := floor_bound diff h1.le (r:=k-1)
    (fun i hi => by have := L.after (k-2) i hi; omega) (k-1)
  rw [split_area (lim.trans h1.le) h0.le,split_area lim h1.le] at ha
  unfold potential
  rw [show k-1-3=k-4 by omega, show k-1-1=k-2 by omega,show k-1-2=k-3 by omega]
  by_cases e : s ≤ t (k-3)
  · have ge : t (k-4)+3 ≤ s := by
      have hs0 := L.hits (k-4)
      have hs1 := step (t (k-4))
      have hs2 := step (t (k-4)+1)
      by_contra! hn
      rcases (show s = t (k-4)+1 ∨ s = t (k-4)+1+1 by omega) with w|w <;>
        rw [w] at hz <;> omega
    have b3 := floor_bound diff e (r:=k-3)
      (fun i hi => by have := L.after (k-4) i (by omega); omega) (k-1)
    have b2 := floor_bound diff h2.le (r:=k-2)
      (fun i hi => by have := L.after (k-3) i hi; omega) (k-1)
    rw [split_area e h2.le] at ha
    linarith only [b3,b2,b1,b0,ha,ge]
  · have ge : t (k-3)+2 ≤ s := by
      have hs0 := L.hits (k-3)
      have hs1 := step (t (k-3))
      by_contra! hn
      rw [show s=t (k-3)+1 by omega] at hz
      omega
    have b2 := floor_bound diff lim (r:=k-2)
      (fun i hi => by have := L.after (k-3) i (by omega); omega) (k-1)
    linarith only [b2,b1,b0,ha,ge,h3]

theorem large_levels (L : Ladder z t) (B : ℤ) :
    ∃ k > B, potential t (k-1) ≤ potential t k := by
  by_contra! hf
  have d (n : ℕ) : potential t (B+n) ≤ potential t B - n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hf (B+n+1) (by omega)
      rw [show B+(n:ℤ)+1-1=B+n by omega] at h
      rw [Nat.cast_succ,← add_assoc]
      omega
  have pos (k : ℤ) : 0 < potential t k := by
    have := L.mono (show k-3 < k by omega)
    have := L.mono (show k-2 < k-1 by omega)
    unfold potential
    omega
  have he := d (potential t B).toNat
  have := pos (B+(potential t B).toNat)
  omega

/-- Infinitely high last rises require an old witness. -/
theorem remote (L : Ladder z t)
    (step : ∀ i, z (i+1) = z i + 1 ∨ z (i+1) = z i - 1)
    (B : ℤ) :
    ∃ k > B, ∀ s < t k, z (t k) = z s + 1 →
      ∑ i ∈ range ((t k-s).toNat+1), (z (s+i)-z s) = 0 → s < t (k-4) := by
  obtain ⟨k,hk,H⟩ := large_levels L B
  refine ⟨k,hk,?_⟩
  intro s hs hz ha
  rw [L.hits] at hz
  have h : z s = k-1 := by omega
  have w := area_zero ha
  rw [h] at w
  by_contra! hn
  rcases hn.eq_or_lt with eq|lt
  · rw [← eq,L.hits] at h
    omega
  · have := decrease L step k s hs h w lt
    omega

theorem drawdown_three (O : Orbit z p h) (B : ℤ) :
    ∃ a b : ℤ, a < b ∧ B < z b ∧ z b + 3 = z a := by
  obtain ⟨t,L⟩ := ladder_exists O
  obtain ⟨k,hk,R⟩ := remote L (fun i => (O.rule i).1) (B+4)
  have hr : z (t k + 1) = z (t k) + 1 := by
    have hu := (O.rule (t k)).1
    have hb := L.after k (t k+1) (by omega)
    have := L.hits k
    omega
  obtain ⟨s,hs,hz,ha⟩ := (O.rule (t k)).2.mp hr
  refine ⟨s,t (k-4),R s hs hz ha,?_,?_⟩
  · rw [L.hits]
    omega
  · rw [L.hits] at hz ⊢
    omega

#print axioms ladder_exists
#print axioms floor_bound
#print axioms decrease
#print axioms large_levels
#print axioms remote
#print axioms drawdown_three

end RecamanSky.LastExit
