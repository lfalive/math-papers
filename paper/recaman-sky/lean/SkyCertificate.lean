import SkyRate

namespace RecamanSky
open Finset

/-- A period is encoded by its p heights, shifted into [0,2p]. -/
abbrev Word (p : ℕ) := Fin p → Fin (2*p+1)

def digitPoint {p : ℕ} (hp : 0 < p) (i : ℤ) : Fin p :=
  ⟨(i%p).toNat, by have := Int.emod_lt_of_pos i (show (0:ℤ) < p by omega); omega⟩

def expand {p : ℕ} (hp : 0 < p) (h : ℕ) (w : Word p) (t : ℤ) : ℤ :=
  ((w (digitPoint hp t)).val : ℤ) - p + (t/p)*h

def shortWitness (z : ℤ → ℤ) (t : ℤ) (p : ℕ) : Prop :=
  ∃ d ∈ Icc 1 ((2*p+2)*p), z t = z (t-d)+1 ∧
    ∑ i ∈ range (d+1), (z (t-d+i)-z (t-d)) = 0

instance (z : ℤ → ℤ) (t : ℤ) (p : ℕ) : Decidable (shortWitness z t p) := by
  unfold shortWitness
  infer_instance

def Certified {p : ℕ} (hp : 0 < p) (h : ℕ) : Prop :=
  ∃ w : Word p, ∀ t : Fin p,
    let z := expand hp h w
    let i := (t.val : ℤ)
    (z (i+1) = z i+1 ∨ z (i+1) = z i-1) ∧
    (z (i+1) = z i+1 ↔ shortWitness z i p)

instance {p : ℕ} (hp : 0 < p) (h : ℕ) : Decidable (Certified hp h) := by
  unfold Certified
  infer_instance

variable {p h : ℕ} {z : ℤ → ℤ}

theorem expand_move (hp : 0 < p) (h : ℕ) (w : Word p) (i k : ℤ) :
    expand hp h w (i+k*p) = expand hp h w i + k*h := by
  have he : digitPoint hp (i+k*p) = digitPoint hp i := by
    ext
    simp only [digitPoint,Int.add_mul_emod_self_right]
  unfold expand
  rw [he,Int.add_mul_ediv_right _ _ (by omega)]
  ring

theorem expand_bound (hp : 0 < p) (hg : 0 < h) (w : Word p) (t : ℤ) :
    IWitness (expand hp h w) t ↔ shortWitness (expand hp h w) t p := by
  constructor
  · rintro ⟨s,hs,he,ha⟩
    have hd : (t-s).toNat ≤ (2*p+2)*p := by
      have hp' : (0:ℤ) < p := by omega
      have hq : t/p - s/p ≤ 2*(p:ℤ)+1 := by
        by_contra! hf
        have hb := mul_le_mul_of_nonneg_left
          (show (1:ℤ) ≤ h by omega) (show 0 ≤ t/p - s/p by omega)
        rw [mul_one,sub_mul] at hb
        unfold expand at he
        have := (w (digitPoint hp s)).isLt
        omega
      have hb := mul_le_mul_of_nonneg_left hq hp'.le
      rw [mul_sub] at hb
      have ht := Int.emod_add_mul_ediv t p
      have hs' := Int.emod_add_mul_ediv s p
      have hu := Int.emod_lt_of_pos t hp'
      have hl := Int.emod_nonneg s hp'.ne'
      have hh : t-s ≤ (2*(p:ℤ)+2)*p := by linarith only [hb,ht,hs',hu,hl]
      have hc : (2*(p:ℤ)+2)*p = (((2*p+2)*p : ℕ):ℤ) := by push_cast; rfl
      omega
    refine ⟨(t-s).toNat,mem_Icc.mpr ⟨by omega,hd⟩,?_⟩
    rw [show t-((t-s).toNat:ℤ) = s by omega]
    exact ⟨he,ha⟩
  · rintro ⟨d,hd,he,ha⟩
    rw [mem_Icc] at hd
    refine ⟨t-d,by omega,he,?_⟩
    rwa [show (t-(t-d)).toNat=d by omega]

theorem Orbit.encode (O : Orbit z p h) :
    ∃ w : Word p, ∀ i : ℤ, expand O.period h w i = z i - z 0 := by
  have hw : Walk (fun j => z j) p := by
    intro j _
    simpa only [Nat.cast_add,Nat.cast_one] using (O.rule j).1
  have ha : ∀ i : Fin p, 0 ≤ z i.val - z 0 + p ∧ z i.val - z 0 + p < 2*p+1 := by
    intro i
    have h₁ := hw.bound (Nat.zero_le i.val) i.isLt.le
    have h₂ := hw.lower (Nat.zero_le i.val) i.isLt.le
    simp only [Nat.cast_zero,Nat.sub_zero] at h₁ h₂
    omega
  let w : Word p := fun i => ⟨(z i.val-z 0+p).toNat, by have := ha i; omega⟩
  refine ⟨w,fun i => ?_⟩
  let j := digitPoint O.period i
  have hj : (j.val:ℤ) = i%p := Int.toNat_of_nonneg
    (Int.emod_nonneg _ (show (p:ℤ) ≠ 0 by have := O.period; omega))
  have hx := O.translate (i%p) (i/p)
  rw [mul_comm (i/(p:ℤ)) (p:ℤ), Int.emod_add_mul_ediv] at hx
  have hl := (ha j).1
  change (((z j.val - z 0 + p).toNat:ℤ)-p + (i/p)*h) = _
  rw [Int.toNat_of_nonneg hl,hj]
  omega

theorem finite_criterion (hp : 0 < p) (hg : 0 < h) :
    Cycle p h ↔ Certified hp h := by
  constructor
  · rintro ⟨z,O⟩
    obtain ⟨w,hw⟩ := O.encode
    refine ⟨w,fun i => ?_⟩
    let t := (i.val:ℤ)
    have hh : IRule (expand hp h w) t := by
      have hw' : IWitness (expand hp h w) t ↔ IWitness z t := by
        unfold IWitness
        simp only [hw]
        apply exists_congr
        intro s
        simp only [sub_sub_sub_cancel_right]
        grind
      unfold IRule
      rw [hw',hw,hw]
      have := O.rule t
      unfold IRule at this
      grind
    exact ⟨hh.1,hh.2.trans (expand_bound hp hg w t)⟩
  · rintro ⟨w,hw⟩
    refine ⟨_,hp,hg,expand_move hp h w,?_⟩
    intro i
    let j := digitPoint hp i
    have hh : IRule (expand hp h w) j.val :=
      ⟨(hw j).1,(hw j).2.trans (expand_bound hp hg w j.val).symm⟩
    have he : (j.val:ℤ) + (i/p)*p = i := by
      have hj : (j.val:ℤ) = i%p := Int.toNat_of_nonneg
        (Int.emod_nonneg _ (show (p:ℤ) ≠ 0 by omega))
      rw [hj,mul_comm (i/(p:ℤ)) (p:ℤ),Int.emod_add_mul_ediv]
    exact he ▸ (irule_move (z := expand hp h w) (a := (i/p)*p) (b := (i/p)*h)
      (fun t => expand_move hp h w t _) j.val).mpr hh



theorem no_cycle_finite :
    NoCycle ↔ ∀ p (hp : 0 < p) h, 0 < h → h ≤ p → ¬ Certified hp h := by
  constructor
  · intro H p hp h hg _ hc
    exact H ⟨p,h,(finite_criterion hp hg).mpr hc⟩
  · rintro H ⟨p,h,C⟩
    have hl := C.gain_le
    obtain ⟨z,O⟩ := C
    exact H p O.period h O.gain hl ((finite_criterion O.period O.gain).mp ⟨z,O⟩)

#print axioms expand_bound
#print axioms finite_criterion
#print axioms no_cycle_finite

end RecamanSky
