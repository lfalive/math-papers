import OddTables

/-!
Combines the structural weight checks and the integer endpoints returned
by CellBounds.py. The forward and reverse bounds are explicit hypotheses.
-/
noncomputable section
namespace OddCells

def units (n : ℕ) : ℝ := (n:ℝ) / (10:ℝ)^16

theorem exceptional_margin :
    (3:ℝ)/1000 <
      units (89829903111681670 + 53130755693593987 - 129548501668814870) -
      (2/(16/25))*units 4281393868875477 := by norm_num [units]

theorem pointwise_margin :
    (235:ℝ)/10000 <
      units (89827435294379955 + 56403945422335366 - 141786137198076334) -
      (2/(4999/10000))*units 1052313755019905 := by norm_num [units]

theorem count_shapes {I : Type*} (s : Finset I) (word : I → Word)
    {rows : List Row} {L : ℕ} (hs : rows.all (supports L))
    (hL : ∀ i ∈ s, L < top (word i)) (hp : ∀ i ∈ s, Even (nonprincipal (word i)))
    {H ε δ A B c : ℝ} (hH : 0 < H) (hc : c < A - B)
    (hf : A*H - ε ≤ ∑ i ∈ s, weight rows (word i))
    (hr : (∑ i ∈ s, correction rows (word i)) ≤ B*H + δ)
    (ok : I → Prop) [DecidablePred ok]
    (ho : ∀ i ∈ s, Shape (word i) → ok i) :
    c*H - ε - δ < ((s.filter ok).card:ℝ) := by
  have hw := count_lower s word hs hL
  have hm := mul_lt_mul_of_pos_right hc hH
  have hle : (s.filter (fun i => Good (word i))).card ≤ (s.filter ok).card := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi, ho i hi ((shape_iff (hp i hi)).mpr hg)⟩
  apply lt_of_lt_of_le _ (Nat.cast_le.mpr hle)
  linarith only [hw,hm,hf,hr]

theorem exceptional_count {I : Type*} (s : Finset I) (word : I → Word)
    (hL : ∀ i ∈ s, 31 < top (word i)) (hp : ∀ i ∈ s, Even (nonprincipal (word i)))
    {H ε δ : ℝ} (hH : 0 < H)
    (hf : units (89829903111681670 + 53130755693593987 - 129548501668814870)*H - ε ≤
      ∑ i ∈ s, weight exceptional (word i))
    (hr : (∑ i ∈ s, correction exceptional (word i)) ≤
      (2/(16/25))*units 4281393868875477*H + δ)
    (ok : I → Prop) [DecidablePred ok] (ho : ∀ i ∈ s, Shape (word i) → ok i) :
    (3:ℝ)/1000*H - ε - δ < ((s.filter ok).card:ℝ) :=
  count_shapes s word exceptional_checked (fun i hi => lt_trans (by decide) (hL i hi))
    hp hH exceptional_margin hf hr ok ho

theorem pointwise_count {I : Type*} (s : Finset I) (word : I → Word)
    (hL : ∀ i ∈ s, 31 < top (word i)) (hp : ∀ i ∈ s, Even (nonprincipal (word i)))
    {H ε δ : ℝ} (hH : 0 < H)
    (hf : units (89827435294379955 + 56403945422335366 - 141786137198076334)*H - ε ≤
      ∑ i ∈ s, weight pointwiseRows (word i))
    (hr : (∑ i ∈ s, correction pointwiseRows (word i)) ≤
      (2/(4999/10000))*units 1052313755019905*H + δ)
    (ok : I → Prop) [DecidablePred ok] (ho : ∀ i ∈ s, Shape (word i) → ok i) :
    (235:ℝ)/10000*H - ε - δ < ((s.filter ok).card:ℝ) :=
  count_shapes s word pointwiseRows_checked (fun i hi => lt_trans (by decide) (hL i hi))
    hp hH pointwise_margin hf hr ok ho

end OddCells
