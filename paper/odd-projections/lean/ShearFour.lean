import FourResidue
import NearMinimumGap

namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev StackPoint := Plane × ℝ

def shear (r : ℝ) (z : StackPoint) : Plane := (z.1.2, z.1.1 + r*z.2)

def gapMatches (P : Finset Plane) (K : Finset ℝ) (r : ℝ) :=
  ((horizontalPairs P).product (heightPairs K)).filter fun z =>
    displacement z.1 = r * gap z.2

/-- A shear of positive slope identifies an ordered pair precisely at a
horizontal displacement equal to the slope times a reversed height gap.
All multiplicities, including arbitrarily large ones, are allowed. -/
theorem shear_mod_four (P : Finset Plane) (K : Finset ℝ) (r : ℝ) (hr : 0 < r) :
    (P.card * K.card + (corrections (P.product K) (shear r)).card) % 2 =
    (((P.product K).image (shear r)).card + (gapMatches P K r).card) % 2 := by
  classical
  let X := horizontalPairs P
  let Y := heightPairs K
  let S := P.product K
  let f := shear r
  let key (z : StackPoint) := z.1.1
  have hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → key x = key y → x = y := by
    intro x _ y _ hf hk
    have h1 := congrArg Prod.fst hf
    have h2 := congrArg Prod.snd hf
    change x.1.2 = y.1.2 at h1
    change x.1.1 + r*x.2 = y.1.1 + r*y.2 at h2
    change x.1.1 = y.1.1 at hk
    exact Prod.ext (Prod.ext hk h1) (by apply mul_left_cancel₀ (ne_of_gt hr); linarith)
  let C := (S.product S).filter fun z => f z.1 = f z.2 ∧ key z.1 < key z.2
  let D := gapMatches P K r
  have hCD : C.card=D.card := by
    apply card_bij (fun z _=>((z.1.1,z.2.1),(z.2.2,z.1.2)))
    · intro z hz
      have H:=mem_filter.mp hz
      have Hs:=mem_product.mp H.1
      have Hx:=mem_product.mp Hs.1
      have Hy:=mem_product.mp Hs.2
      have H1:=congrArg Prod.fst H.2.1
      have H2:=congrArg Prod.snd H.2.1
      change z.1.1.2=z.2.1.2 at H1
      change z.1.1.1+r*z.1.2=z.2.1.1+r*z.2.2 at H2
      have H3:z.1.1.1<z.2.1.1:=H.2.2
      have H4:z.2.2<z.1.2:=by by_contra! H';have HH:=mul_le_mul_of_nonneg_left H' hr.le;linarith
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨Hx.1,Hy.1⟩,H1,H3⟩,mem_filter.mpr ⟨mem_product.mpr ⟨Hy.2,Hx.2⟩,H4⟩⟩,by dsimp [displacement,gap];linarith⟩
    · intro a _ b _ H
      exact Prod.ext (Prod.ext (congrArg (fun z=>z.1.1) H) (congrArg (fun z=>z.2.2) H)) (Prod.ext (congrArg (fun z=>z.1.2) H) (congrArg (fun z=>z.2.1) H))
    · intro z hz
      have H:=mem_filter.mp hz
      have Hxy:=mem_product.mp H.1
      have HX:=mem_filter.mp Hxy.1
      have HY:=mem_filter.mp Hxy.2
      have Hx:=mem_product.mp HX.1
      have Hy:=mem_product.mp HY.1
      let a:=((z.1.1,z.2.2),(z.1.2,z.2.1))
      have HxY : a∈C := by
        apply mem_filter.mpr
        refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨Hx.1,Hy.2⟩,mem_product.mpr ⟨Hx.2,Hy.1⟩⟩,?_,HX.2.2⟩
        apply Prod.ext
        · exact HX.2.1
        · have HE:=H.2
          dsimp [displacement,gap] at HE
          dsimp [a,f,shear];linarith
      exact ⟨a,HxY,rfl⟩
  have hc := pair_fiber_mod_four S f key hinj
  change (S.card + (corrections S f).card) % 2 = ((S.image f).card + C.card) % 2 at hc
  rw [hCD, show S.card = P.card * K.card from card_product P K] at hc
  exact hc

def HGap (P : Finset Plane) (a : ℝ) : Prop :=
  Odd (((horizontalPairs P).filter fun z => displacement z = a).card)

def VGap (K : Finset ℝ) (b : ℝ) : Prop :=
  Odd (((heightPairs K).filter fun z => gap z = b).card)

/-- Among the horizontal displacements of odd multiplicity take the largest,
and among the vertical gaps of odd multiplicity the smallest. Their quotient
always matches an odd number of pairs, independently of collinearities. -/
theorem extremal_matches (P : Finset Plane) (K : Finset ℝ) (a b : ℝ)
    (ha : HGap P a) (hb : VGap K b)
    (hmax : ∀ x, HGap P x → x ≤ a) (hmin : ∀ y, VGap K y → b ≤ y) :
    0 < a ∧ 0 < b ∧ Odd (gapMatches P K (a/b)).card := by
  classical
  let X := horizontalPairs P
  let Y := heightPairs K
  have apos : 0 < ((X.filter fun z => displacement z = a).card) := by
    unfold HGap at ha
    exact Nat.pos_of_ne_zero (by intro h; rw [show ((horizontalPairs P).filter fun z => displacement z = a).card = 0 from h] at ha; exact (by decide : ¬Odd (0:ℕ)) ha)
  have bpos : 0 < ((Y.filter fun z => gap z = b).card) := by
    unfold VGap at hb
    exact Nat.pos_of_ne_zero (by intro h; rw [show ((heightPairs K).filter fun z => gap z = b).card = 0 from h] at hb; exact (by decide : ¬Odd (0:ℕ)) hb)
  obtain ⟨x,hx⟩ := card_pos.mp apos
  obtain ⟨y,hy⟩ := card_pos.mp bpos
  have am := mem_filter.mp hx
  have bm := mem_filter.mp hy
  have hax : a ∈ X.image displacement := mem_image.mpr ⟨x, am⟩
  have hby : b ∈ Y.image gap := mem_image.mpr ⟨y, bm⟩
  have hap : 0 < a := by
    rw [← am.2]
    exact sub_pos.mpr (mem_filter.mp am.1).2.2
  have hbp : 0 < b := by
    rw [← bm.2]
    exact sub_pos.mpr (mem_filter.mp bm.1).2
  refine ⟨hap,hbp,?_⟩
  unfold gapMatches
  rw [gap_pair_count]
  exact odd_fixed_gap_ratio (X.image displacement) (Y.image gap)
    (fun c => (X.filter fun z => displacement z = c).card)
    (fun d => (Y.filter fun z => gap z = d).card)
    a b hax hby hap hbp ha hb (fun t _ => hmax t) (fun t _ => hmin t)

#print axioms shear_mod_four
#print axioms extremal_matches
end
end OddProjectionResearch
