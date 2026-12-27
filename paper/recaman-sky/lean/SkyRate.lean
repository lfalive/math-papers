import SkyCount
import Mathlib.Data.Nat.Factorial.Basic

namespace RecamanSky
open Finset

variable {u : Path} {N M L p h : ℕ}

theorem Cycle.multiple (O : Cycle p h) {k : ℕ} (hk : 0 < k) :
    Cycle (p*k) (h*k) := by
  obtain ⟨z,C⟩ := O
  refine ⟨z,Nat.mul_pos C.period hk,Nat.mul_pos C.gain hk,?_,C.rule⟩
  intro t i
  rw [Nat.cast_mul,Nat.cast_mul,show i*((p:ℤ)*k) = (i*k)*p by ring,
    C.translate]
  ring

/-- The guard pair forces a periodic suffix. We can delete any multiple of
    its period that fits in the suffix, including a prescribed common multiple. -/
theorem twin_delete (P : Play u N) (T : Twin u N M L L.factorial) :
    ∃ h, Cycle L.factorial h ∧ u N = u (N-L.factorial) + h := by
  obtain ⟨a,b,A,B,hab,hm,hl,hs,hu,hend⟩ := T
  let p := b-a
  let h := (u b-u a).toNat
  have hp : 0 < p := by unfold p; omega
  have hh : u b = u a + h := by unfold h; omega
  have hc : Cycle p h := cycle_of_guards P A B hs hp hm
    (by unfold p; omega) hh (by unfold h; omega)
  obtain ⟨k,hk⟩ := Nat.dvd_factorial hp hl
  have hkp : 0 < k := by
    by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf,mul_zero] at hk
    have := Nat.factorial_pos L
    omega
  have hd : ∀ i : ℕ, a ≤ i → i+p ≤ N → u (i+p) = u i + h := by
    intro i hi he
    have ha : b+(i-a)=i+p := by unfold p; omega
    have ht := same_suffix P A B hab.le hs (i-a) (by omega)
    rw [ha,Nat.add_sub_of_le hi] at ht
    omega
  have hit : ∀ j : ℕ, a + p*j ≤ N → u N = u (N-p*j) + ↑(h*j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [Nat.mul_succ] at hj
      specialize ih (by omega)
      rw [Nat.mul_succ, Nat.mul_succ,Nat.cast_add]
      have ht := hd (N-(p*j+p)) (by omega) (by omega)
      rw [show N-(p*j+p)+p=N-p*j by omega] at ht
      omega
  have hc' := hc.multiple hkp
  change L.factorial = p*k at hk
  rw [← hk] at hc'
  exact ⟨_,hc',by rw [hk]; exact hit k (by omega)⟩

theorem common_period (hp : PositiveRate) :
    ∃ p > 0, ∃ B, ∀ N > B, ∃ h, Cycle p h ∧ R N ≤ R (N-p)+h := by
  obtain ⟨M,L,_,_,H⟩ := repeated_guard hp
  obtain ⟨C,hc⟩ := H L.factorial
  obtain ⟨b,_,hb⟩ := hp
  refine ⟨L.factorial,Nat.factorial_pos L,b*C,?_⟩
  intro N hn
  obtain ⟨u,t,ht,P,he⟩ := R_isReachable N
  have hr : R N ≤ t := by have := P.bound le_rfl; omega
  have hc' : C < t := by
    by_contra! hf
    have := (hb N).trans (Nat.mul_le_mul_left _ (hr.trans hf))
    omega
  have hr' : R t ≤ R N := by
    obtain ⟨v,n,hnt,Q,hv⟩ := R_isReachable t
    exact le_R ⟨v,n,hnt.trans ht,Q,hv⟩
  obtain ⟨h,ho,hu⟩ := twin_delete P (hc t hc' u P (by omega))
  have := (P.prefix (k := t-L.factorial) (by omega)).le_R
    (N := N-L.factorial) (by omega)
  exact ⟨h,ho,by omega⟩

/-- If a natural-valued error sequence decreases weakly over each p-step
    shift, it eventually has period p. Sum over a full period and minimize. -/
theorem stabilize (E : ℕ → ℕ) (p B : ℕ) (H : ∀ n > B, E (n+p) ≤ E n) :
    ∃ C, ∀ n ≥ C, E (n+p) = E n := by
  let S := fun n => ∑ i ∈ range p, E (n+i)
  have hs : ∀ n, S (n+1) + E n = S n + E (n+p) := by
    intro n
    have h₁ := sum_range_succ (fun j => E (n+j)) p
    rw [sum_range_succ'] at h₁
    simpa only [S, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1] using h₁
  let X := {v : ℕ | ∃ n > B, S n = v}
  obtain ⟨C,hc,he⟩ := Nat.sInf_mem (s := X) ⟨_,B+1,by omega,rfl⟩
  have hmin : ∀ n > B, S C ≤ S n :=
    fun n hn => he.le.trans (Nat.sInf_le (s := X) ⟨n,hn,rfl⟩)
  have hmax : ∀ n ≥ C, S n ≤ S C := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have := hs n
      have := H n (by omega)
      omega
  refine ⟨C,fun n hn => ?_⟩
  have := hmin (n+1) (by omega)
  have := hmax n hn
  have := hs n
  have := H n (by omega)
  omega

/-- If the optimal game advances at any uniformly positive rate, the
    optimal reach function is eventually affine-periodic. Its slope is
    attained by an actual two-sided periodic forced play. -/
theorem positive_affine_period (hp : PositiveRate) :
    ∃ p h, Cycle p h ∧ ∃ C, ∀ n ≥ C, R (n+p) = R n + h := by
  obtain ⟨p,ht,B,hb⟩ := common_period hp
  let X := {h : ℕ | Cycle p h}
  have hx : X.Nonempty := by
    obtain ⟨h,ho,_⟩ := hb (B+1) (by omega)
    exact ⟨h,ho⟩
  have hbd : BddAbove X := ⟨p,fun _ h => Cycle.gain_le h⟩
  let h := sSup X
  have ho : Cycle p h := Nat.sSup_mem hx hbd
  have hstep : ∀ n > B, R (n+p) ≤ R n + h := by
    intro n hn
    obtain ⟨k,hok,he⟩ := hb (n+p) (by omega)
    rw [Nat.add_sub_cancel] at he
    exact he.trans (Nat.add_le_add_left (le_csSup hbd (show k ∈ X from hok)) _)
  let E := fun n => p * R n - n*h
  have hE : ∀ n > B, E (n+p) ≤ E n := by
    intro n hn
    have := Nat.mul_le_mul_left p (hstep n hn)
    rw [Nat.mul_add] at this
    simp only [E,Nat.add_mul]
    omega
  obtain ⟨C,hc⟩ := stabilize E p B hE
  refine ⟨p,h,ho,C,fun n hn => ?_⟩
  have he := hc n hn
  have h₁ := ho.le_reach n
  have h₂ := ho.le_reach (n+p)
  simp only [E,Nat.add_mul] at he h₂
  apply Nat.eq_of_mul_eq_mul_left ht
  rw [Nat.mul_add]
  omega

theorem positive_iff_periodic : PositiveRate ↔ ∃ p h, Cycle p h := by
  refine ⟨fun hp => ?_, ?_⟩
  · obtain ⟨p,h,ho,_⟩ := positive_affine_period hp
    exact ⟨p,h,ho⟩
  · rintro ⟨p,h,ho⟩
    obtain ⟨z,O⟩ := ho
    exact ⟨p,O.period,fun n =>
      (Nat.le_mul_of_pos_right n O.gain).trans (Cycle.le_reach ⟨z,O⟩ n)⟩



def NoCycle : Prop := ¬ ∃ p h, Cycle p h

theorem no_cycle_block (ha : NoCycle) (b : ℕ) :
    ∃ K > 0, b*(R K + 2) ≤ K := by
  let m := 2*b+1
  have hm : 0 < m := by unfold m; omega
  have hx : ¬ ∀ n, n ≤ m*R n :=
    fun h => ha (positive_iff_periodic.mp ⟨m,hm,h⟩)
  push Not at hx
  obtain ⟨k,hk⟩ := hx
  have hk' : 0 < k := by omega
  have h := Nat.mul_le_mul_left b (Nat.add_le_add_right (R_mul m k) 2)
  refine ⟨m*k,Nat.mul_pos hm hk',h.trans ?_⟩
  have hf : m * (m*R k+1) ≤ m*k := Nat.mul_le_mul_left m hk
  have hg : b*(m*R k+2) ≤ m * (m*R k+1) := by
    unfold m
    nlinarith [Nat.zero_le (b*b*R k)]
  exact hg.trans hf

theorem R_subadditive (n m : ℕ) : R (n+m) ≤ R n + R m := by
  obtain ⟨u,t,ht,P,he⟩ := R_isReachable (n+m)
  by_cases hs : t ≤ n
  · have := P.le_R hs
    omega
  · have hb := P.increment (t := n) (by omega) ht le_rfl
    have ha : top u n ≤ R n :=
      top_le.mpr fun _ hi => (P.prefix (hi.trans (by omega))).le_R hi
    have := le_top (u := u) (le_refl t)
    omega

theorem no_cycle_small (ha : NoCycle) (b : ℕ) :
    ∃ C, ∀ n, b*R n ≤ n+C := by
  obtain ⟨K,hk,hb⟩ := no_cycle_block ha b
  refine ⟨b*K,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < K
    · have := Nat.mul_le_mul_left b ((R_le_self n).trans hn.le)
      omega
    · have h := Nat.mul_le_mul_left b (R_subadditive (n-K) K)
      rw [Nat.sub_add_cancel (by omega),Nat.mul_add] at h
      have := ih (n-K) (by omega)
      rw [Nat.mul_add] at hb
      omega

theorem positive_bounds (hp : PositiveRate) :
    ∃ p h C, Cycle p h ∧ (∀ n ≥ C, R (n+p) = R n+h) ∧
      ∀ n, n*h ≤ p*R n ∧ p*R n ≤ n*h + p*(C+p) := by
  obtain ⟨p,h,ho,C,hc⟩ := positive_affine_period hp
  have hpos : 0 < p := by obtain ⟨_,O⟩ := ho; exact O.period
  refine ⟨p,h,C,ho,hc,fun n => ⟨ho.le_reach n,?_⟩⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < C+p
    · have := Nat.mul_le_mul_left p ((R_le_self n).trans hn.le)
      omega
    · have h₁ := ih (n-p) (by omega)
      have h₂ := hc (n-p) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h₂
      have h₃ : n*h = (n-p)*h + p*h := by
        rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
      rw [h₂,Nat.mul_add]
      omega

#print axioms twin_delete
#print axioms common_period
#print axioms positive_affine_period
#print axioms positive_iff_periodic
#print axioms no_cycle_small
#print axioms positive_bounds

end RecamanSky
