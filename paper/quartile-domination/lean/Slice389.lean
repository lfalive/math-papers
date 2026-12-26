import Cell389

/-! The event of one or more seed labels is not assumed to satisfy FKG.
On that event a second, higher threshold still has positive correlation
with every increasing test when it is used through its count. -/
open Finset
namespace WoW389.Grid
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

theorem mass_pos (p : ℕ) (hp : 0 < p) (ht : p < 700) (A : Finset V)
    {k : ℕ} (hk : k ≤ A.card) : 0 < mass p A k := by
  induction k with
  | zero =>
    have h := avg_zero p ht.le A
    simp only [mass,layer,mul_one,h,rate]
    positivity
  | succ k ih =>
    have hl : (p:ℝ) < 700 := by exact_mod_cast ht
    have hl' : (k:ℝ) < A.card := by exact_mod_cast (show k < A.card by omega)
    have hh := mul_pos (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hl')) (ih (by omega))
    rw [step_mass p ht.le A] at hh
    exact pos_of_mul_pos_right hh (by positivity)

theorem cross_layers (p t : ℕ) (hp : 0 < p) (ht : p < 700) (A : Finset V)
    {f : World V → ℝ} {G : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ i, 0 ≤ G i)
    (hm : Monotone f) (hm' : Monotone G)
    {k l : ℕ} (hk : k ≤ A.card) (hl : l ≤ A.card) :
    let g := fun x => G (hits t A x)
    let F := layer p A f
    let H := layer p A g
    let K := layer p A (fun x => f x * g x)
    let T := mass p A
    F k * H l + F l * H k ≤ K k * T l + K l * T k := by
  have h : ∀ k l, k ≤ l → l ≤ A.card →
      (layer p A f l * mass p A k - layer p A f k * mass p A l) *
      (layer p A (fun x => G (hits t A x)) l * mass p A k -
       layer p A (fun x => G (hits t A x)) k * mass p A l) ≥ 0 := by
    intro i j hij hj
    exact mul_nonneg (sub_nonneg.mpr (rising p hp ht.le A hm hij hj))
      (sub_nonneg.mpr (rising p hp ht.le A (hm'.comp (hits_mono _ _)) hij hj))
  have hcross :
      (layer p A f l * mass p A k - layer p A f k * mass p A l) *
      (layer p A (fun x => G (hits t A x)) l * mass p A k -
       layer p A (fun x => G (hits t A x)) k * mass p A l) ≥ 0 := by
    rcases le_total k l with hkl | hkl
    · exact h k l hkl hl
    · linarith only [h l k hkl hk]
  dsimp only
  apply le_of_mul_le_mul_right _ (mul_pos (mass_pos p hp ht A hk) (mass_pos p hp ht A hl))
  have ha := mul_le_mul_of_nonneg_right (layer_assoc p t A hf hg hm hm' k)
    (sq_nonneg (mass p A l))
  have hb := mul_le_mul_of_nonneg_right (layer_assoc p t A hf hg hm hm' l)
    (sq_nonneg (mass p A k))
  linarith only [hcross,ha,hb]

def positiveHit (p : ℕ) (A : Finset V) (x : World V) :=
  ind (0 < hits p A x)

theorem layers_pos (p : ℕ) (A : Finset V) (f : World V → ℝ) :
    ∑ k ∈ Icc 1 A.card, layer p A f k = avg (fun x => positiveHit p A x * f x) := by
  unfold layer
  rw [← avg_sum _ (fun k x => ind (hits p A x = k) * f x)]
  congr 1
  funext x
  rw [← sum_mul]
  have hc : hits p A x ≤ A.card := card_le_card (filter_subset _ _)
  have hh : (hits p A x ∈ Icc 1 A.card) ↔ 0 < hits p A x := by
    rw [mem_Icc]; omega
  simp [ind,positiveHit,hh]

theorem positive_assoc (p t : ℕ) (hp : 0 < p) (ht : p < 700) (A : Finset V)
    {f : World V → ℝ} {G : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ i, 0 ≤ G i) (hm : Monotone f) (hm' : Monotone G) :
    avg (fun x => positiveHit p A x * f x) *
      avg (fun x => positiveHit p A x * G (hits t A x)) ≤
    avg (fun x => positiveHit p A x * (f x * G (hits t A x))) * avg (positiveHit p A) := by
  let J := Icc 1 A.card
  have h := sum_le_sum (s := J) fun _ hk => sum_le_sum (s := J) fun _ hl =>
    cross_layers p t hp ht A hf hg hm hm' (mem_Icc.mp hk).2 (mem_Icc.mp hl).2
  simp only [sum_add_distrib,← mul_sum,← sum_mul,mass,J,layers_pos,mul_one] at h
  linarith only [h]

def passed (t : ℕ) (A : Finset V) (x : World V) := ind (2 ≤ hits t A x)
def blank (p : ℕ) (A : Finset V) (x : World V) := ind (hits p A x = 0)

theorem joint (p t : ℕ) (hp : 0 < p) (ht : p < 700) (hpt : p ≤ t) (hu : t ≤ 700)
    (A : Finset V) {f : World V → ℝ} (hf : ∀ x, 0 ≤ f x) (hm : Monotone f) :
    avg (fun x => positiveHit p A x * f x) * (1-ltTwo t A.card) ≤
      avg (fun x => f x * passed t A x) * (1-rate p ^ A.card) := by
  have h := positive_assoc p t hp ht A (G := fun i => ind (2 ≤ i))
    hf (fun _ => ind_nn _) hm (fun _ _ h => ind_le (fun e => e.trans h))
  have he : ∀ x, positiveHit p A x * ind (2 ≤ hits t A x) = passed t A x := by
    intro x
    have hle : hits t A x ≤ hits p A x := card_le_card fun i hi =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1,hpt.trans (mem_filter.mp hi).2⟩
    unfold positiveHit passed
    rw [← ind_mul]
    exact ind_congr (by omega)
  have he' : ∀ x, positiveHit p A x * (f x * ind (2 ≤ hits t A x)) =
      f x * passed t A x := by intro x; rw [mul_left_comm,he]
  have pg : ∀ x, passed t A x = 1-ind (hits t A x < 2) := by
    intro x
    rw [← ind_neg]
    exact ind_congr (by omega)
  have pj : ∀ x, positiveHit p A x = 1-ind (hits p A x = 0) := by
    intro x
    rw [← ind_neg]
    exact ind_congr (by omega)
  have ej : avg (positiveHit p A) = 1-rate p ^ A.card := by
    rw [funext pj,avg_sub,avg_const,avg_zero p ht.le]
  have eg : avg (passed t A) = 1-ltTwo t A.card := by
    rw [funext pg,avg_sub,avg_const,avg_ltTwo t hu]
  simp_rw [he',he] at h
  rw [eg,ej] at h
  exact h

theorem augmented (p t : ℕ) (hp : 0 < p) (ht : p < 700) (hpt : p ≤ t) (hu : t ≤ 700)
    (A : Finset V) (hne : 0 < A.card) {f : World V → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hm : Monotone f)
    {w b : ℝ} (hw : b ≤ w) (hb : b*(1-rate p ^ A.card) ≤ 1-ltTwo t A.card) :
    (1-ltTwo t A.card + b * rate p ^ A.card) * avg f ≤
      avg (fun x => f x * (passed t A x + w * blank p A x)) := by
  let Y := positiveHit p A
  let X := passed t A
  have e : ∀ x, Y x = 1-blank p A x := by
    intro x
    unfold blank
    rw [← ind_neg]
    exact ind_congr (by omega)
  have ey : avg Y = 1-rate p ^ A.card := by
    rw [funext e,avg_sub,avg_const,show avg (blank p A) = _ from avg_zero p ht.le A]
  have hy : ∀ x, 0 ≤ Y x := fun _ => ind_nn _
  have hy' : Monotone Y := fun _ _ h => ind_le (fun a => a.trans_le (hits_mono _ _ h))
  have ha := assoc_avg hy hf hy' hm
  rw [ey] at ha
  have hc := joint p t hp ht hpt hu A hf hm
  have hypos : 0 < 1 - rate p ^ A.card := by
    apply sub_pos.mpr
    apply pow_lt_one₀ (rate_mem ht.le).1 _ hne.ne'
    have hp' : (p:ℝ) < 700 := by exact_mod_cast ht
    unfold rate
    linarith
  have ez : ∀ x, f x * (passed t A x + w * blank p A x) =
      f x * X x + w * (f x - Y x * f x) := by
    intro x
    rw [e]
    unfold X
    ring
  simp_rw [ez]
  rw [avg_add,avg_scale,avg_sub]
  have hz : 0 ≤ avg f - avg (fun x => Y x * f x) := by
    apply sub_nonneg.mpr
    refine avg_mono fun x => ?_
    rw [e]
    linarith only [mul_nonneg (show 0 ≤ blank p A x from ind_nn _) (hf x)]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hw hz))
  apply le_of_mul_le_mul_right _ hypos
  have hd := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hb)
  unfold X Y at *
  linarith only [hc,hd]

#print axioms positive_assoc
#print axioms augmented
end
end WoW389.Grid
