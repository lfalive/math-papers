import Blocks

/-! The exact bounded reduction and the universal zero-cost criterion away from 2. -/
noncomputable section
namespace SeriesLift.Double
open Plane PowerSeries

def Lead (z u : D5) := ∃ g : PowerSeries D5,
  Irreducible g ∧ constantCoeff g = z ∧ coeff 1 g = u

def ZeroOption (z c : D5) := ∃ s : D5, (s=1 ∨ s= -1) ∧ Lead z (c-s)

def ShortPair (z : D5) (B : ℕ) := ∃ a b : D5,
  a ≠ 0 ∧ b ≠ 0 ∧ Shape (P a) ∧ Shape (P b) ∧ a+b=z ∧ min (measure5.N a) (measure5.N b) ≤ B

def Within (f : PowerSeries D5) (B : ℕ) := ∃ a b : D5,
  SplitAt f a b ∧ min (measure5.N a) (measure5.N b) ≤ B

theorem split_zero_iff (f : PowerSeries D5) :
    SplitAt f (constantCoeff f) 0 ↔ ZeroOption (constantCoeff f) (coeff 1 f) := by
  have := domain5
  constructor
  · rintro ⟨g,h,hg,hh,rfl,h₀,h₀'⟩
    exact ⟨_,signs5 _ ((zero_const_iff h₀').mp hh),g,hg,h₀,by rw [map_add,add_sub_cancel_right]⟩
  rintro ⟨s,hs,g,hg,h₀,h₁⟩
  have hm : constantCoeff (f-g) = 0 := by rw [map_sub,h₀,sub_self]
  refine ⟨g,f-g,hg,(zero_const_iff hm).mpr ?_,by abel,h₀,hm⟩
  rw [map_sub,h₁,sub_sub_cancel]
  rcases hs with rfl|rfl
  · exact isUnit_one
  exact isUnit_neg_one

theorem within_iff (f : PowerSeries D5) (B : ℕ) :
    Within f B ↔ ZeroOption (constantCoeff f) (coeff 1 f) ∨ ShortPair (constantCoeff f) B := by
  have := ded5
  constructor
  · rintro ⟨a,b,h,hB⟩
    obtain ⟨ha,hb,he⟩ := necessary h
    by_cases h₀ : a = 0
    · subst a
      simp only [zero_add] at he
      subst b
      obtain ⟨g,k,hg,hk,hf,hg',hk'⟩ := h
      exact .inl ((split_zero_iff f).mp ⟨k,g,hk,hg,(add_comm ..).trans hf,hk',hg'⟩)
    by_cases h₁ : b = 0
    · subst b
      simp only [add_zero] at he
      subst a
      exact .inl ((split_zero_iff f).mp h)
    exact .inr ⟨_,_,h₀,h₁,(block_shape twoClasses5 h₀).mp ha,(block_shape twoClasses5 h₁).mp hb,he,hB⟩
  rintro (h|⟨a,b,h₀,h₁,ha,hb,he,hB⟩)
  · exact ⟨_,_,(split_zero_iff f).mpr h,by simp [measure5.zero]⟩
  exact ⟨a,b,(split5 f h₀ h₁).mpr ⟨(block_shape twoClasses5 h₀).mpr ha,
    (block_shape twoClasses5 h₁).mpr hb,he⟩,hB⟩

theorem within_jet {f g : PowerSeries D5} (h₀ : constantCoeff f = constantCoeff g)
    (h₁ : coeff 1 f = coeff 1 g) (B : ℕ) : Within f B ↔ Within g B := by
  rw [within_iff,within_iff,h₀,h₁]

theorem zero_bound (f : PowerSeries D5) :
    Within f 0 ↔ ZeroOption (constantCoeff f) (coeff 1 f) := by
  rw [within_iff]
  refine or_iff_left ?_
  rintro ⟨a,b,ha,hb,_,_,_,h⟩
  have pos (z : D5) (hz : z ≠ 0) : 0 < measure5.N z := by
    change 0 < z.norm.natAbs
    exact Int.natAbs_pos.mpr (mt (Zsqrtd.norm_eq_zero_iff (by decide) z).mp hz)
  exact (not_lt.mpr h) (lt_min (pos a ha) (pos b hb))

theorem necessary_slim {z : D5} (hz : z ≠ 0) (h : ∀ c, ZeroOption z c) : Slim (P z) := by
  have := ded5
  have hs : Squares D5 := fun K _ => squares5 K
  rw [← linked_slim twoClasses5 hs hz,linked_iff hs]
  have ha : AtomicBlock z := by
    obtain ⟨_,_,_,hg,rfl,_⟩ := h 0
    exact block_needed hg
  refine ⟨ha,?_⟩
  intro I J hi hj
  by_contra hne
  obtain ⟨a,b,hb,hb',he⟩ := choose_node hs hz ha hne hi hj
  obtain ⟨r,s,hs',hs'',he'⟩ := choose_node hs hz ha (Ne.symm hne) hj hi
  obtain ⟨c,hc,hc'⟩ := choose_c hi.1 hj.1 hne (1+b) (-1+s)
  obtain ⟨t,ht,g,hg,h₀,h₁⟩ := h c
  rcases ht with rfl|rfl
  · exact force_one hb hc (h₀.trans he) h₁ hb' hg
  exact force_one hs' hc' (h₀.trans he') h₁ hs'' hg

private lemma lost_lead {z u : D5} (ha : AtomicBlock z) (h : ¬ Lead z u) :
    ∃ I : Ideal D5, Twice I z ∧ u ∈ I := by
  let g := line z u
  have h₀ : constantCoeff g = z := by simp [g,line]
  have h₁ : coeff 1 g = u := by simp [g,line,coeff_C]
  have hnu : ¬ IsUnit g := fun h => ha.1 (h₀ ▸ isUnit_iff_constantCoeff.mp h)
  obtain ⟨a,b,he,hu,hv⟩ : ∃ a b : PowerSeries D5, g = a*b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    by_contra! hbad
    exact h ⟨g,⟨hnu,fun {a b} he => or_iff_not_imp_left.mpr (hbad a b he)⟩,h₀,h₁⟩
  rw [isUnit_iff_constantCoeff] at hu hv
  rw [he,map_mul] at h₀
  have hc : ¬ IsCoprime (constantCoeff a) (constantCoeff b) := fun h =>
    hv ((ha.2 _ _ h₀.symm h).resolve_left hu)
  obtain ⟨I,hi,hu',hv'⟩ := missing hc
  refine ⟨I,⟨hi,by rw [← h₀,sq];exact Ideal.mul_mem_mul hu' hv'⟩,?_⟩
  rw [← h₁,he,coeff_one_mul]
  exact I.add_mem (I.mul_mem_left _ hv') (I.mul_mem_left _ hu')

theorem odd_zero_iff {z : D5} (hz : z ∉ ram5) :
    (∀ c, ZeroOption z c) ↔ Slim (P z) := by
  have := ded5
  have hn : z ≠ 0 := fun h => hz (h.symm ▸ ram5.zero_mem)
  refine ⟨necessary_slim hn,?_⟩
  have hs : Squares D5 := fun K _ => squares5 K
  rw [← linked_slim twoClasses5 hs hn,linked_iff hs]
  rintro ⟨ha,hh⟩ c
  by_contra hf
  obtain ⟨I,hi,h₁⟩ := lost_lead (u:=c-1) ha (fun h => hf ⟨1,.inl rfl,h⟩)
  obtain ⟨J,hj,h₂⟩ := lost_lead (u:=c-(-1)) ha (fun h => hf ⟨-1,.inr rfl,h⟩)
  have he := hh _ _ hi hj
  subst J
  have h2 : (2:D5) ∈ I := by
    convert I.sub_mem h₂ h₁ using 1
    ring
  exact hz (two5 I ram5 hi.1 ((Ideal.isPrime_of_prime ram_prime).isMaximal ram_prime.ne_zero) h2 (by rw [ram_mem];decide)
    (Ideal.pow_le_self (by decide : 2 ≠ 0) hi.2))

end SeriesLift.Double
