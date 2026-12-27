import JScale
import JSieve

open Finset Real PrimePairSieve
noncomputable section
namespace ShiftBatch.Triple

def rows (n i : ℕ) := (C (n+2*i)).filter fun x => (n-x).Prime
def disc (n i : ℕ) := 30*n*(n+2*i)*(2*i)
def excluded (n i p : ℕ) : Finset ℕ := {0,n % p,(n+2*i) % p}
def primes (z d : ℕ) := z.primesLE \ d.primeFactors

lemma disc_bound {n i : ℕ} (hn : 60 ≤ n) (hl : 1 ≤ i) (hi : 8*i ≤ n) :
    0 < disc n i ∧ disc n i ≤ n^5 := by
  unfold disc
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 30*n*(2*n)*n := by gcongr <;> omega
    _ = 60*n^3 := by ring
    _ ≤ n^5 := by rw [show n^5=n^2*n^3 by ring];gcongr;nlinarith

lemma prop {n i z p : ℕ} (h : 0 < disc n i) (hp : p ∈ primes z (disc n i)) :
    Allowed (excluded n i) p := by
  obtain ⟨ht,hu⟩ := mem_sdiff.mp hp
  have hq := (Nat.mem_primesLE.mp ht).2
  have hnd : ¬p ∣ 30*n*(n+2*i)*(2*i) := fun he =>
    hu (Nat.mem_primeFactors.mpr ⟨hq,he,h.ne'⟩)
  have h₁ : ¬ p ∣ 30 := fun e => hnd (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _) _)
  have h₂ : n % p ≠ 0 := fun e => hnd (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero e) _) _) _)
  have h₃ : (n+2*i) % p ≠ 0 := fun e => hnd (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero e) _) _)
  have h₄ : n % p ≠ (n+2*i) % p := by
    intro he
    have hv := (Nat.modEq_iff_dvd' (Nat.le_add_right n (2*i))).mp (show n ≡ n+2*i [MOD p] from he)
    rw [Nat.add_sub_cancel_left] at hv
    exact hnd (dvd_mul_of_dvd_right hv _)
  refine ⟨hq,?_,?_,?_⟩
  · by_contra! ht
    interval_cases p <;> first | exact h₁ (by decide) | exact absurd hq (by decide)
  · unfold excluded
    simp only [insert_subset_iff,singleton_subset_iff,mem_range]
    exact ⟨hq.pos, Nat.mod_lt _ hq.pos,Nat.mod_lt _ hq.pos⟩
  · unfold excluded
    rw [card_insert_of_notMem (by simp [Ne.symm h₂,Ne.symm h₃]),
        card_insert_of_notMem (by simpa using h₄),card_singleton]

lemma apply_sieve {n i z : ℕ} (hi : 8*i ≤ n) (hz : 6*z ≤ n) (h : 0 < disc n i) :
    ((rows n i).card:ℝ)*mass (primes z (disc n i)) (z^12)^2 ≤
      n*mass (primes z (disc n i)) (z^12) + ((z^12:ℕ):ℝ)^4 := by
  apply large_sieve (fun _ hp => prop h hp)
  · intro x hx
    obtain ⟨_,_,_,hb,_⟩ := mem_filter.mp (mem_filter.mp hx).1
    exact mem_range.mpr (by omega)
  intro x hx p hp
  have he := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  obtain ⟨_,hx,hu,hv,hb⟩ := mem_filter.mp hx
  have hm {m : ℕ} (hw : (m-x).Prime) (hl : p < m-x) : x % p ≠ m % p := by
    intro e
    have hd := (Nat.modEq_iff_dvd' (by omega : x ≤ m)).mp (show x ≡ m [MOD p] from e)
    exact he.2.ne_one ((Nat.dvd_prime hw).mp hd |>.resolve_right (by omega))
  have hf : x % p ≠ 0 := fun e =>
    he.2.ne_one ((Nat.dvd_prime hx).mp (Nat.dvd_of_mod_eq_zero e) |>.resolve_right (by omega))
  simp [excluded,hf,hm ha (by omega),hm hb (by omega)]

end ShiftBatch.Triple
