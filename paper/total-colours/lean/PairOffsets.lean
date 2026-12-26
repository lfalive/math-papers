import Allocate
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

/-- A matching with an active endpoint on every edge. Changing the
offset at one endpoint by any nonzero amount is sufficient. -/
theorem offset_matching (K : SimpleGraph V) (P : V → Prop) (x d step : V → ℕ)
    (h : ∀ v w, K.Adj v w → P v → P w → dg K v ≤ 1 ∧ (0 < step v ∨ 0 < step w)) :
    ∃ go : V → Prop, ∀ v w, K.Adj v w → P v → P w →
      RawPairSafe (d v) (d w) (x v + if go v then step v else 0)
        (x w + if go w then step w else 0) := by
  classical
  let z (v : V) : ℤ := 2*(x v:ℤ)-d v
  let pick (v w : V) := 0 < step v ∧ (step w=0 ∨ idx v < idx w)
  let go (v : V) := ∃ w, K.Adj v w ∧ z v=z w ∧ pick v w
  have test (v w : V) (he : K.Adj v w) (hv : P v) (hw : P w) :
      go v ↔ z v=z w ∧ pick v w := by
    constructor
    · rintro ⟨i,hi,hz,hp⟩
      exact (sole (h v w he hv hw).1 hi he) ▸ (show z v=z i ∧ pick v i from ⟨hz,hp⟩)
    exact fun h => ⟨w,he,h⟩
  refine ⟨go,?_⟩
  intro v w he hv hw
  have hz := (h v w he hv hw).2
  have hn := idx_inj.ne he.ne
  have h1 := test v w he hv hw
  have h2 := test w v he.symm hw hv
  unfold RawPairSafe
  by_cases heq : z v = z w
  · have ht : (go v ∧ ¬go w ∧ 0 < step v) ∨ (go w ∧ ¬go v ∧ 0 < step w) := by
      rw [h1,h2]
      simp only [heq, true_and,pick]
      clear * - hz hn
      omega
    unfold z at heq
    rcases ht with ⟨hy,hn',hp⟩|⟨hy,hn',hp⟩
    · simp only [ite_eq_left hy,ite_eq_right hn']
      clear * - heq hp
      omega
    simp only [ite_eq_left hy,ite_eq_right hn']
    clear * - heq hp
    omega
  have hv' : ¬ go v := fun hh => heq (h1.mp hh).1
  have hw' : ¬ go w := fun hh => heq (h2.mp hh).1.symm
  simp only [ite_eq_right hv',ite_eq_right hw']
  unfold z at heq
  clear * - heq
  omega

variable {G : SimpleGraph V} {p : V → ℕ} {J : V → Finset V}

lemma marked_free (hj : Reserve G p J) {v : V} (hv : (J v).Nonempty) :
    free (parityBad G p) (parityOptionalHost G p) v := by
  obtain ⟨w,hw⟩ := hv
  exact (hj.valid _ _ hw).2.2

lemma marked_leaf (hc : GoodCut G p) (hj : Reserve G p J) {v : V} (hv : (J v).Nonempty) :
    dg (parityBad G p) v ≤ 1 := by
  have h := marked_free hj hv
  unfold free at h
  have := hc.four v
  omega

structure Initial (G : SimpleGraph V) (p : V → ℕ) (J : V → Finset V) (a : V → ℕ) : Prop where
  small : ∀ v, a v ≤ dg (parityOptionalHost G p) v
  center : ∀ v, 2 ≤ dg (parityBad G p) v → a v = 0
  inside : ∀ v, 1 ≤ dg (parityBad G p) v → (J v).Nonempty →
    1 ≤ a v ∧ a v < dg (parityOptionalHost G p) v
  safe : ∀ v w, (parityBad G p).Adj v w → dg (parityBad G p) v ≤ 1 →
    dg (parityBad G p) w ≤ 1 → RawPairSafe (dg G v) (dg G w)
      (dg (parityBlueBase G p) v + a v) (dg (parityBlueBase G p) w + a w)

lemma reserve_initial (hc : GoodCut G p) (hj : Reserve G p J) :
    ∃ a, Initial G p J a := by
  classical
  let K := parityBad G p
  let O := parityOptionalHost G p
  let B := parityBlueBase G p
  let P (v : V) := dg K v ≤ 1
  let a0 (v : V) := if (J v).Nonempty ∧ 1 ≤ dg K v then 1 else 0
  let step (v : V) := if P v ∧ 2*a0 v < dg O v then 1 else 0
  have blocked (v : V) (h1 : 1 ≤ dg K v) (h2 : P v) (hz : ¬0<step v) :
      narrow K O v ∧ (J v).Nonempty := by
    have h3 : dg K v ≤ dg O v := hc.half v
    have h4 : ¬2*a0 v < dg O v := by
      intro hh;exact hz (by simp [step,h2,hh])
    have h5 : (J v).Nonempty := by
      by_contra hn
      simp [a0,hn] at h4
      omega
    have h6 : dg K v < dg O v := marked_free hj h5
    have h7 : a0 v = 1 := by simp [a0,h5,h1]
    change dg K v ≤ 1 at h2
    exact ⟨⟨by omega,by omega⟩,h5⟩
  have use (v w : V) (he : K.Adj v w) (hv : P v) (hw : P w) :
      dg K v ≤ 1 ∧ (0 < step v ∨ 0 < step w) := by
    refine ⟨hv,?_⟩
    by_cases h : 0 < step v
    · exact .inl h
    right
    by_contra h'
    obtain ⟨h1,h2⟩ := blocked _ (dg_pos_of_adj he) hv h
    obtain ⟨h3,h4⟩ := blocked _ (dg_pos_of_adj he.symm) hw h'
    exact hj.separate v w he h1 h3 ⟨h2,h4⟩
  obtain ⟨go,hgo⟩ := offset_matching K P (fun v => dg B v+a0 v) (dg G) step use
  let a (v : V) := a0 v + if go v then step v else 0
  have init (v : V) : 2*a0 v ≤ dg O v := by
    dsimp only [a0]
    split
    · rename_i h
      have ht : dg K v < dg O v := marked_free hj h.1
      omega
    omega
  refine ⟨a,?_,?_,?_,?_⟩
  · intro v
    change a v ≤ dg O v
    have := init v
    dsimp only [a,step]
    split_ifs <;> omega
  · intro v hv
    have ht : ¬(J v).Nonempty := fun h => not_lt_of_ge (marked_leaf hc hj h) hv
    have hp : ¬P v := by change dg K v ≤ 1 → False;change 2 ≤ dg K v at hv; omega
    simp [a,step,hp,a0,ht]
  · intro v hv hjv
    have hh : a0 v = 1 := ite_eq_left ⟨hjv,hv⟩
    change 1 ≤ a v ∧ a v < dg O v
    have := init v
    dsimp only [a,step]
    split_ifs <;> omega
  intro v w he hv hw
  have ht := hgo v w he hv hw
  simpa only [a,add_assoc] using ht

#print axioms offset_matching
#print axioms reserve_initial
end
end ClackyTLIR.Split
