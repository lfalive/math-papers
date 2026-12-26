import Profile389

/-! Charging the incidences grouped by row type. -/
open Finset
namespace WoW389.Pri
noncomputable section
open Arith
variable {U : Type} [DecidableEq U]

namespace Row

def num (R : Row U) (k : ℕ) := (R.strong.filter fun u => R.j u = k).card
def weight (R : Row U) := ∑ u ∈ R.strong, (R.j u + 1)

structure Profile (R : Row U) (i k u : ℕ) : Prop where
  lo : 3 ≤ k+i
  hi : k ≤ 23
  strongOK : ∀ z ∈ R.strong, 1 ≤ R.j z ∧ R.j z ≤ 3
  weakOK : ∀ z ∈ R.weak, R.j z = 1
  count : R.weak.card = if u=1 then 0 else u
  width : u + R.num 1 + 2 * R.num 2 + 3 * R.num 3 = k+i
  kind : (i = 0 ∧ R.num 1 = 0) ∨ (i = 1 ∧ (u = 0 ∨ R.num 1 = 1))

variable (R : Row U)

omit [DecidableEq U] in
theorem three_sum {A : Type} [AddCommMonoid A] (f : ℕ → A)
    (hp : ∀ z ∈ R.strong, 1 ≤ R.j z ∧ R.j z ≤ 3) :
    ∑ z ∈ R.strong, f (R.j z) = R.num 1 • f 1 + R.num 2 • f 2 + R.num 3 • f 3 := by
  unfold num
  simp only [← sum_const,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun z hz => by
    have h := hp z hz
    obtain e|e|e : R.j z = 1 ∨ R.j z = 2 ∨ R.j z = 3 := by omega
    all_goals simp [e]

omit [DecidableEq U] in
theorem weight_eq (hp : ∀ z ∈ R.strong, 1 ≤ R.j z ∧ R.j z ≤ 3) :
    R.weight = 2*R.num 1 + 3*R.num 2 + 4*R.num 3 := by
  unfold weight
  rw [three_sum R (fun i => i+1) hp]
  simp only [smul_eq_mul]
  ring

theorem strong_s {z : U} (hz : z ∈ R.strong) :
    R.s z = R.weight - (R.j z + 1) := by
  have h : R.s z + (R.j z + 1) = R.weight := sum_erase_add _ _ hz
  omega

theorem strong_l {z : U} (hz : z ∈ R.strong) :
    R.l z = R.weak.card := by
  rw [l,erase_eq_of_notMem (disjoint_left.mp R.disj hz)]

theorem weak_s {z : U} (hz : z ∈ R.weak) :
    R.s z = R.weight := by
  rw [s,erase_eq_of_notMem (disjoint_right.mp R.disj hz)]
  rfl

theorem weak_l {z : U} (hz : z ∈ R.weak) :
    R.l z = R.weak.card - 1 := card_erase_of_mem hz

theorem ledger {i k u : ℕ} (hp : R.Profile i k u) :
    ∑ z ∈ R.scope, price rates (R.j z) (R.s z) (R.l z) =
      load u (R.num 1) (R.num 2) (R.num 3) := by
  have h1 : ∑ z ∈ R.strong, price rates (R.j z) (R.s z) (R.l z) =
      ∑ z ∈ R.strong, price rates (R.j z) (R.weight-(R.j z + 1)) R.weak.card :=
    sum_congr rfl fun z hz => by rw [R.strong_s hz,R.strong_l hz]
  have h2 : ∑ z ∈ R.weak, price rates (R.j z) (R.s z) (R.l z) =
      ∑ _z ∈ R.weak, price rates 1 R.weight (R.weak.card-1) :=
    sum_congr rfl fun z hz => by rw [R.weak_s hz,R.weak_l hz,hp.weakOK z hz]
  rw [scope,sum_union R.disj,h1,h2,sum_const,
    R.three_sum (fun a => price rates a (R.weight-(a+1)) R.weak.card) hp.strongOK,
    R.weight_eq hp.strongOK,hp.count]
  simp only [load,smul_eq_mul]
  ac_rfl

theorem dimension {i k u : ℕ} (hp : R.Profile i k u) (z : U) (hz : z ∈ R.scope) :
    (1 ≤ R.j z ∧ R.j z ≤ 3) ∧ R.s z + 2*(R.l z - 1) ≤ 46 := by
  have hW := R.weight_eq hp.strongOK
  have h1 := hp.width
  have h2 := hp.hi
  have hi := hp.kind
  have h3 : R.weak.card ≤ u := by rw [hp.count]; split <;> omega
  rcases mem_union.mp hz with hs|hw
  · have h := hp.strongOK z hs
    rw [R.strong_s hs,R.strong_l hs]
    omega
  · have h := hp.weakOK z hw
    rw [R.weak_s hw,R.weak_l hw]
    have hc := hp.count
    have h4 := card_pos.mpr (show R.weak.Nonempty from ⟨z,hw⟩)
    split at hc <;> omega

theorem fee_bound {i k u : ℕ} (hp : R.Profile i k u) :
    R.fee J ≤ due i k := by
  have hK := mul_pos Spos Mpos
  apply le_of_mul_le_mul_left _ hK
  have he : (S:ℝ)*M*due i k = (↑(M * B i k:ℕ):ℝ) := by
    have h := Spos
    rw [due,Nat.cast_mul]
    field_simp
  rw [he,fee,mul_sum]
  have hb := fit_bound hp.lo hp.hi hp.width hp.kind
  rw [← R.ledger hp] at hb
  refine le_trans ?_ (Nat.cast_le.mpr hb)
  rw [Nat.cast_sum]
  exact sum_le_sum fun z hz =>
    prices _ _ _ (R.dimension hp z hz).1 (R.dimension hp z hz).2

end Row
#print axioms Row.fee_bound
end
end WoW389.Pri
