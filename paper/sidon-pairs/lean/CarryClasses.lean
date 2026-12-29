import CarryTrace

/-! Projective point labels in an additive group.
The model asks only for a surjective label on nonzero field elements
whose kernel is the multiplicative group fixed by the field endomorphism. -/

noncomputable section
namespace SingerCarry

variable {K G : Type*} [Field K] [AddCommGroup G]

structure Model (K G : Type*) [Field K] [AddCommGroup G] where
  σ : K →+* K
  cube : ∀ x, σ (σ (σ x)) = x
  f : K → G
  onto : ∀ x, ∃ z, z ≠ 0 ∧ f z = x
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → f (x*y) = f x + f y
  fixed : ∀ {x}, x ≠ 0 → (f x = 0 ↔ x = σ x)

/-- A difference representation at a shift distinct from the target. -/
def Row (P : G → Prop) (d v a b : G) := d ≠ v ∧ P a ∧ P b ∧ a - b = d - v

/-- A mixed-sum discrepancy for four given targets. The targets may repeat. -/
def Bad (P : G → Prop) (i j k l e v : G) :=
  ∃ a b c d f g h t, Row P i v a b ∧ Row P j v c d ∧ Row P k v f g ∧ Row P l v h t ∧
    a - d - f + t = e

namespace Model

variable (M : Model K G)

def point (a : G) := ∃ x : K, x ≠ 0 ∧ M.f x = a ∧ tr M.σ x = 0

theorem div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : M.f (x/y) = M.f x - M.f y := by
  rw [eq_sub_iff_add_eq, ← M.mul (div_ne_zero hx hy) hy, div_mul_cancel₀ x hy]

theorem same {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    M.f x = M.f y ↔ x / y = M.σ (x / y) := by
  rw [← M.fixed (div_ne_zero hx hy), M.div hx hy, sub_eq_zero]

theorem trace_of_point {x : K} (hx : x ≠ 0) (hp : M.point (M.f x)) : tr M.σ x = 0 := by
  obtain ⟨y, hy, hxy, ht⟩ := hp
  have hf := (M.same hx hy).mp hxy.symm
  have hz : tr M.σ (x / y * y) = 0 := by
    unfold tr at ht ⊢
    rw [map_mul, map_mul, ← hf, ← hf, ← mul_add, ← mul_add, ht, mul_zero]
  rwa [div_mul_cancel₀ x hy] at hz

theorem canonical {a b : G} (ha : M.point a) (hb : M.point b) (hne : a ≠ b)
    {w : K} (hw : w ≠ 0) (h : M.f w = b - a) :
    first M.σ w ≠ 0 ∧ M.f (first M.σ w) = a := by
  have hs : w ≠ M.σ w := fun he => hne (sub_eq_zero.mp (h.symm.trans
    ((M.fixed hw).mpr he))).symm
  have hn : first M.σ w ≠ 0 := sub_ne_zero.mpr (fun he => hs (M.σ.injective he))
  obtain ⟨x, hx, he, ht⟩ := ha
  have hwx : M.f (w * x) = b := by rw [M.mul hw hx, h, he, sub_add_cancel]
  have hb' := M.trace_of_point (mul_ne_zero hw hx) (by rwa [hwx])
  exact ⟨hn, (((M.same hx hn).mpr (proportional M.σ M.cube hs ht hb')).symm.trans he)⟩

theorem cover {d : G} (hd : d ≠ 0) : ∃ a b, M.point a ∧ M.point b ∧ a - b = d := by
  obtain ⟨w, hw, h⟩ := M.onto (-d)
  have hs : w ≠ M.σ w := fun he => hd (neg_eq_zero.mp (h.symm.trans ((M.fixed hw).mpr he)))
  have hn : first M.σ w ≠ 0 := sub_ne_zero.mpr (fun he => hs (M.σ.injective he))
  obtain ⟨ha, hb⟩ := first_line M.σ M.cube w
  refine ⟨_, _, ⟨_, hn, rfl, ha⟩, ⟨_, mul_ne_zero hw hn, rfl, hb⟩, ?_⟩
  rw [M.mul hw hn, h]
  abel

theorem unique {a b c d : G} (ha : M.point a) (hb : M.point b) (hc : M.point c)
    (hd : M.point d) (hne : a ≠ b) (h : a - b = c - d) : a = c ∧ b = d := by
  obtain ⟨w, hw, he⟩ := M.onto (b - a)
  have hne' : c ≠ d := sub_ne_zero.mp (h ▸ sub_ne_zero.mpr hne)
  have he' : M.f w = d - c := by rw [he, ← neg_sub a b, h, neg_sub]
  have hac := (M.canonical ha hb hne hw he).2.symm.trans (M.canonical hc hd hne' hw he').2
  rw [hac] at h
  exact ⟨hac, sub_right_injective h⟩

theorem read {d v a b : G} (h : Row M.point d v a b)
    {t i : K} (ht : t ≠ 0) (hi : i ≠ 0) (htv : M.f t = v) (hid : M.f i = -d) :
    first M.σ (t * i) ≠ 0 ∧ M.f (first M.σ (t * i)) = a := by
  obtain ⟨hd, ha, hb, he⟩ := h
  have hn : a ≠ b := sub_ne_zero.mp (he.symm ▸ sub_ne_zero.mpr hd)
  refine M.canonical ha hb hn (mul_ne_zero ht hi) ?_
  rw [M.mul ht hi, htv, hid, ← neg_sub a b, he, neg_sub, sub_eq_add_neg]

theorem param_injective {t u : K} (ht : t ≠ 0) (hu : u ≠ 0)
    (h : param M.σ t = param M.σ u) : M.f t = M.f u := by
  have ht' := (map_ne_zero M.σ).mpr ht
  have hu' := (map_ne_zero M.σ).mpr hu
  rw [param, param, div_eq_div_iff ht' hu'] at h
  apply (M.same ht hu).mpr
  apply M.σ.injective
  rw [map_div₀, map_div₀, div_eq_div_iff hu' ((map_ne_zero M.σ).mpr hu')]
  exact (mul_comm _ _).trans h.symm

/-- At most twelve shifts give the mixed discrepancy. -/
theorem twelve (i j k l e : G) (h₁ : i - k ≠ e) (h₂ : j - l ≠ e) (U : Finset G)
    (hU : ∀ v ∈ U, Bad M.point i j k l e v) : U.card ≤ 12 := by
  classical
  obtain ⟨I, hi, ei⟩ := M.onto (-i)
  obtain ⟨J, hj, ej⟩ := M.onto (-j)
  obtain ⟨P, hk, ek⟩ := M.onto (-k)
  obtain ⟨L, hl, el⟩ := M.onto (-l)
  obtain ⟨g, hg, eg⟩ := M.onto (e + l - j)
  have h₁' : g * (I * L) / (J * P) ≠ M.σ (g * (I * L) / (J * P)) := by
    rw [ne_eq, ← M.fixed (div_ne_zero (mul_ne_zero hg (mul_ne_zero hi hl)) (mul_ne_zero hj hk)),
      M.div (mul_ne_zero hg (mul_ne_zero hi hl)) (mul_ne_zero hj hk),
      M.mul hg (mul_ne_zero hi hl), M.mul hi hl, M.mul hj hk, ei, ej, ek, el, eg]
    intro he
    exact h₁ (by rw [← sub_eq_zero,
      show i - k - e = -(e + l - j + (-i + -l) - (-j + -k)) by abel, he, neg_zero])
  have h₂' : g ≠ M.σ g := by
    rw [ne_eq, ← M.fixed hg, eg]
    intro he
    exact h₂ (by rw [← sub_eq_zero, show j - l - e = -(e + l - j) by abel, he, neg_zero])
  obtain ⟨S, hs, hr⟩ := from_relation M.σ M.cube I J P L g hi hj hk hl hg h₁' h₂'
  choose Y hy ey using M.onto
  let ψ := fun v => param M.σ (Y v)
  have hinj : Function.Injective ψ := by
    intro v w h
    exact (ey v).symm.trans ((M.param_injective (hy v) (hy w) h).trans (ey w))
  have sub : U.image ψ ⊆ S := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a,b,c,d,f,y,h,t,ri,rj,rk,rl,he⟩ := hU v hv
    obtain ⟨ha, ea⟩ := M.read ri (hy v) hi (ey v) ei
    obtain ⟨hc, ec⟩ := M.read rj (hy v) hj (ey v) ej
    obtain ⟨hf, ef⟩ := M.read rk (hy v) hk (ey v) ek
    obtain ⟨hh, eh⟩ := M.read rl (hy v) hl (ey v) el
    apply hr (Y v) (hy v) (mul_ne_zero hc hf)
    rw [← M.fixed (div_ne_zero (mul_ne_zero ha hh) (mul_ne_zero hg (mul_ne_zero hc hf))),
      M.div (mul_ne_zero ha hh) (mul_ne_zero hg (mul_ne_zero hc hf)), M.mul ha hh,
      M.mul hg (mul_ne_zero hc hf), M.mul hc hf, ea, ec, ef, eh, eg]
    have hj' : j = c - d + v := (sub_add_cancel j v).symm.trans
      (congrArg (· + v) rj.2.2.2.symm)
    have hl' : l = h - t + v := (sub_add_cancel l v).symm.trans
      (congrArg (· + v) rl.2.2.2.symm)
    rw [hj', hl', ← he]
    abel
  rw [← Finset.card_image_of_injective U hinj]
  exact (Finset.card_le_card sub).trans hs

#print axioms twelve
#print axioms canonical
#print axioms cover
#print axioms unique
#print axioms read
#print axioms param_injective

end Model
end SingerCarry
