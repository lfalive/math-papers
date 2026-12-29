import PrivateSupply
import PrivateTargets

namespace RecurrentBasis.Wide

open Finset
open scoped Classical
noncomputable section

variable {A : Set ℕ} {M k n t x y j p : ℕ} {h q : ℕ → ℕ}

def near (a b c d : ℕ) : Finset ℕ := {a,b,c,d}

structure Choice (A : Set ℕ) (k a b c d z : ℕ) : Prop extends Good A k z where
  avoid : ∀ u ∈ near a b c d, ∀ v ∈ near a b c d, ∀ p ≤ k, z+p ≠ u+v

lemma chooseOne (hg : Growth A M h) (hk : M+10 ≤ k) (a b c d : ℕ) :
    ∃ z, Choice A k a b c d z := by
  let P := near a b c d
  let W := ((P ×ˢ P) ×ˢ range (k+1)).image fun w => w.1.1 + w.1.2 - w.2
  have hp : P.card ≤ 4 := by
    have hd : ({d} : Finset ℕ).card = 1 := card_singleton _
    have hc := card_insert_le c ({d} : Finset ℕ)
    have hb := card_insert_le b ({c,d} : Finset ℕ)
    have ha := card_insert_le a ({b,c,d} : Finset ℕ)
    unfold P near
    omega
  have hw : W.card ≤ 16*(k+1) := by
    apply card_image_le.trans
    rw [card_product,card_product,card_range]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hp hp)
  obtain ⟨z,hz,hout⟩ := exists_mem_notMem_of_card_lt_card (hw.trans_lt (choices hg hk))
  refine ⟨z,good hg hk hz,?_⟩
  intro u hu v hv p hp he
  apply hout
  refine mem_image.mpr ⟨((u,v),p),mem_product.mpr
    ⟨mem_product.mpr ⟨hu,hv⟩,mem_range.mpr (by omega)⟩,?_⟩
  change u+v-p=z
  omega

def keys (hg : Growth A M h) (k : ℕ) : ℕ :=
  if hk : M+10 ≤ k then
    Classical.choose (chooseOne hg hk (keys hg (k-1)) (keys hg (k-2))
      (keys hg (k-3)) (keys hg (k-4)))
  else 0
termination_by k
decreasing_by all_goals omega

structure Schedule (A : Set ℕ) (M : ℕ) (h q : ℕ → ℕ) : Prop extends Growth A M h where
  key : ∀ k ≥ M+10, Choice A k (q (k-1)) (q (k-2)) (q (k-3)) (q (k-4)) (q k)

theorem setup (ha : Abundant A) (P : ℕ) : ∃ M h q, P ≤ M ∧ Schedule A M h q := by
  obtain ⟨M,h,hp,hg⟩ := slow ha P
  refine ⟨M,h,keys hg,hp,hg,fun k hk => ?_⟩
  have e : keys hg k = Classical.choose (chooseOne hg hk (keys hg (k-1))
      (keys hg (k-2)) (keys hg (k-3)) (keys hg (k-4))) := by
    conv => lhs; rw [keys,dite_eq_left hk]
  rw [e]
  exact Classical.choose_spec _

namespace Schedule

variable (hs : Schedule A M h q)
include hs

lemma scheduled (hj : M+10 ≤ j) (hp : 0 < p) (hp' : p ≤ h j) :
    Target M h q (q j+p) ∧ band (q j+p) = j ∧ owner q (q j+p) = p ∧
      2^j < q j+p ∧ q j+p < 2^(j+1) ∧ p < q j := by
  have hq := hs.key j hj
  have hb := fifth (k := j) (by omega)
  have hc := hs.cap j
  have hc' := hq.hi
  have hl := hq.lo
  have ha : 2^j < q j+p := by omega
  have hz : q j+p < 2^(j+1) := by omega
  have he := Nat.log_eq_of_pow_le_of_lt_pow ha.le hz
  change band (q j+p) = j at he
  unfold Target owner
  rw [he]
  omega

lemma targetInfo (ht : Target M h q t) :
    0 < owner q t ∧ owner q t ≤ band t ∧ 2*owner q t < t ∧
    q (band t) + owner q t = t ∧ q (band t) ∈ A := by
  obtain ⟨hk,hi,hj⟩ := ht
  have hl := (hs.key _ hk).lo
  have hh := hs.cap (band t)
  have hg := fifth (k := band t) (by omega)
  refine ⟨?_,?_,?_,?_,(hs.key _ hk).mem⟩ <;> unfold owner <;> omega

lemma gap {i : ℕ} (hi : M+10 ≤ i) (hij : i < j) :
    2^j + 16*q i ≤ 16*q j := by
  have ha := hs.key i hi
  have hb := hs.key j (by omega)
  have hl := hb.lo
  have hu := ha.hi
  by_cases e : i+1=j
  · subst j
    have hf := hb.lead
    rw [Nat.add_sub_cancel] at hf
    rw [pow_succ] at hu hl hf ⊢
    rcases ha.safe with he|he
    · omega
    have hh := hf he
    omega
  have h := Nat.pow_le_pow_right (n := 2) (i := (i+1)+1) (j := j) (by decide) (by omega)
  rw [pow_succ] at h
  omega

lemma forcedSize (ht : Target M h q t) (hf : Forced M q x)
    (hx : x ≤ t) (hn : x ≠ q (band t)) :
    2^band t + 16*x ≤ 16*q (band t) := by
  rcases hf with hx' | ⟨i,hi,rfl⟩
  · have hk := ht.1
    have hh := room (k := band t) (by omega)
    have hl := (hs.key _ hk).lo
    omega
  have hi' := band_mono ((hs.key _ hi).lo.trans hx)
  rw [band_pow] at hi'
  have hne : i ≠ band t := fun e => hn (congrArg q e)
  exact hs.gap hi (by omega)

lemma forcedNear (ht : Target M h q t) (hf : Forced M q x)
    (hx : x ≤ t) (hn : x ≠ q (band t)) (hl : 2^band t < 16*x) :
    x ∈ near (q (band t-1)) (q (band t-2)) (q (band t-3)) (q (band t-4)) := by
  rcases hf with hx' | ⟨i,hi,rfl⟩
  · have hk := ht.1
    have hh := room (k := band t) (by omega)
    omega
  have hg := hs.key _ hi
  have hi' := band_mono (hg.lo.trans hx)
  rw [band_pow] at hi'
  have hne : i ≠ band t := fun e => hn (congrArg q e)
  have hd : band t < (i+1)+4 := by
    by_contra! h
    have hb := Nat.pow_le_pow_right (n := 2) (by decide) h
    rw [pow_add 2 (i+1)] at hb
    have hh := hg.hi
    omega
  rcases (show i = band t-1 ∨ i = band t-2 ∨ i = band t-3 ∨ i = band t-4 by omega)
    with e|e|e|e <;> rw [e] <;> simp [near]

lemma uniqueForced (ht : Target M h q (x+y)) (hx : Forced M q x) (hy : Forced M q y) :
    x = q (band (x+y)) ∨ y = q (band (x+y)) := by
  by_contra! hn
  have hxs := hs.forcedSize ht hx (by omega) hn.1
  have hys := hs.forcedSize ht hy (by omega) hn.2
  have hq := hs.key _ ht.1
  have hh := ht.2.1
  have hxn := hs.forcedNear ht hx (by omega) hn.1 (by omega)
  have hyn := hs.forcedNear ht hy (by omega) hn.2 (by omega)
  obtain ⟨_,ho,_,he,_⟩ := hs.targetInfo ht
  exact hq.avoid _ hxn _ hyn _ ho he

lemma unblocked (hx : Forced M q x) : ¬Blocked M h q x := by
  rintro ⟨y,hy,hf,ht,hp⟩
  have he := hs.uniqueForced ht hx hf
  have hh := (hs.targetInfo ht).2.2.2.1
  omega

lemma blockedSize (hy : Forced M q y) (ht : Target M h q (x+y)) (hp : owner q (x+y) < x) :
    x+y ≤ 32*x := by
  have he := (hs.targetInfo ht).2.2.2.1
  have hh := hs.forcedSize ht hy (by omega) (by omega)
  have hu := band_hi (x+y)
  rw [pow_succ] at hu
  omega

lemma shield (hx : Forced M q x) (hy : y ≤ x) (ht : Target M h q (x+y))
    (hne : x ≠ q (band (x+y))) : Blocked M h q y := by
  have hb := hs.forcedSize ht hx (by omega) hne
  have hl := Nat.two_pow_pos (band (x+y))
  have he := (hs.targetInfo ht).2.2.2.1
  refine ⟨x,hy,hx,?_,?_⟩ <;> rw [add_comm y x]
  · exact ht
  omega

end Schedule
end
end RecurrentBasis.Wide
