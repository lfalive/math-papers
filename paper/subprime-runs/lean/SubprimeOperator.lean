import SubprimeEnvelope

namespace SubprimeIndependent.Envelope

lemma first_bound (x f : V) (k : ℕ) :
    2^k * dot f ((avg^[k]) x) ≤ dot ((first^[k]) f) x := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply' avg, Function.iterate_succ_apply first, pow_succ,
      mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (ih (first f))
    generalize (avg^[k]) x = y
    simp only [dot,avg,first]
    have h := Nat.mul_le_mul_left f.2 (Nat.div_mul_le_self (y.1+y.2) 2)
    nlinarith

lemma second_bound {s t c d u v : ℕ} (hc : u*c ≤ s+t) (hd : v*d ≤ t+c) (f : V) :
    u*v * dot f (c,d) ≤ dot (second u v f) (s,t) := by
  simp only [dot,second]
  calc
    _ = f.1*v*(u*c) + f.2*u*(v*d) := by ring
    _ ≤ f.1*v*(u*c) + f.2*u*(t+c) := by gcongr
    _ = (f.1*v+f.2)*(u*c)+f.2*u*t := by ring
    _ ≤ (f.1*v+f.2)*(s+t)+f.2*u*t := by gcongr
    _ = _ := by ring

lemma row_bound {s t c d u v h k : ℕ} (hst : s ≤ 2*t) (hu : 0<u) (hv : 0<v)
    (hc : u*c ≤ s+t) (hd : v*d ≤ t+c) {f : V}
    (hf : verify (rowAt u v k f) (rows (residue (s,t))) (2^k * (u*v) * cost h)) :
    scale * dot f ((avg^[k]) (c,d)) ≤ cost h * potential (s,t) := by
  have hr := verify_ok hf (s,t) hst
  rw [rowAt,dot_smul] at hr
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^k*(u*v) by positivity)
  calc
    _ = scale*(u*v*(2^k * dot f ((avg^[k]) (c,d)))) := by ring
    _ ≤ scale*(u*v*dot ((first^[k]) f) (c,d)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (first_bound _ _ _))
    _ ≤ scale*dot (second u v ((first^[k]) f)) (s,t) := Nat.mul_le_mul_left _
      (second_bound hc hd _)
    _ ≤ _ := by rw [← mul_assoc]; exact hr

lemma rows_bound {a : ℕ} {x : V} {U : Rows} {B : ℕ}
    (hx : a * dot U.x x ≤ B) (hy : a * dot U.y x ≤ B) (hz : a * dot U.z x ≤ B) :
    a * U.eval x ≤ B := by
  unfold Rows.eval
  rcases max_choice (dot U.x x) (max (dot U.y x) (dot U.z x)) with h|h
  · rwa [h]
  rw [h]
  rcases max_choice (dot U.y x) (dot U.z x) with h'|h' <;> rwa [h']

lemma row_le (x : V) (U : Rows) :
    dot U.x x ≤ U.eval x ∧ dot U.y x ≤ U.eval x ∧ dot U.z x ≤ U.eval x :=
  ⟨le_max_left ..,le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..)⟩

def EvenRun (x : V) (k : ℕ) : Prop :=
  ∀ j, j<k → (((avg^[j]) x).1 + ((avg^[j]) x).2)%2 = 0

lemma modAvg_run {x : V} {k : ℕ} (he : EvenRun x k) :
    residue ((avg^[k]) x) = (modAvg^[k]) (residue x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      ← ih (fun j hj => he j (by omega))]
    exact Prod.ext rfl (avg_mod3_next _ (he k (by omega)))

lemma modAvg_three (x : V) : (modAvg^[3]) (residue x) = residue x := by
  have h (r s : ℕ) (hr : r<3) (hs : s<3) : (modAvg^[3]) (r,s) = (r,s) := by
    interval_cases r <;> interval_cases s <;> decide
  exact h _ _ (by omega) (by omega)

lemma base_bound {s t c d u v i j k : ℕ}
    (hst : s ≤ 2*t) (hu : 0<u) (hv : 0<v) (hc : u*c ≤ s+t) (hd : v*d ≤ t+c)
    (h0 : s%3 ≠ 0 ∨ t%3 ≠ 0)
    (hi : i<3) (hj : j<3)
    (hp : pick ((s%3+t%3)%3) i = (u,c%3))
    (hq : pick ((t%3+c%3)%3) j = (v,d%3))
    (h1 : 1≤k) (h6 : k≤6) (he : EvenRun (c,d) k) :
    scale * potential ((avg^[k]) (c,d)) ≤ cost (isOne u+isOne v) * potential (s,t) := by
  have h := table_ok (s%3) (t%3) (by omega) (by omega) h0
  simp only [entry, List.all_eq_true, List.mem_range] at h
  have hf := h i hi j hj (k-1) (by omega)
  rw [Nat.sub_add_cancel h1] at hf
  simp only [test,hp,hq,Bool.and_eq_true] at hf
  unfold potential
  rw [modAvg_run he]
  exact rows_bound (row_bound hst hu hv hc hd hf.1.1)
    (row_bound hst hu hv hc hd hf.1.2) (row_bound hst hu hv hc hd hf.2)

/-- The exact recurrence for six averages, valid only on an even run. -/
lemma six {x : V} (h : EvenRun x 6) (f : V) :
    8 * dot f ((avg^[6]) x) = dot f x + 7 * dot f ((avg^[3]) x) := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have he : 8*((avg^[6]) x).1 = x.1+7*((avg^[3]) x).1 ∧
      8*((avg^[6]) x).2 = x.2+7*((avg^[3]) x).2 := by
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,avg] at *
    omega
  unfold dot
  linear_combination (norm := ring) f.1 * he.1 + f.2 * he.2


lemma six_rows {x : V} {B : ℕ} (he : EvenRun x 6)
    (h0 : scale * potential x ≤ B) (h3 : scale * potential ((avg^[3]) x) ≤ B) :
    scale * potential ((avg^[6]) x) ≤ B := by
  have he3 : EvenRun x 3 := fun j hj => he j (by omega)
  have h63 : EvenRun ((avg^[3]) x) 3 := by
    intro j hj
    rw [← Function.iterate_add_apply]
    exact he (j+3) (by omega)
  have r3 : residue ((avg^[3]) x) = residue x := (modAvg_run he3).trans (modAvg_three x)
  have r6 : residue ((avg^[6]) x) = residue x := by
    rw [show (6:ℕ) = 3+3 by decide,Function.iterate_add_apply,modAvg_run h63,
      modAvg_three,r3]
  let U := rows (residue x)
  have aux (f : V) (hf : ∀ a, dot f a ≤ U.eval a) :
      scale * dot f ((avg^[6]) x) ≤ B := by
    have h := six he f
    have ha : scale * dot f x ≤ B := (Nat.mul_le_mul_left _ (hf _)).trans h0
    unfold potential at h3
    rw [r3] at h3
    have hb : scale * dot f ((avg^[3]) x) ≤ B :=
      (Nat.mul_le_mul_left _ (hf _)).trans h3
    apply Nat.le_of_mul_le_mul_left _ (show (0:ℕ)<8 by decide)
    calc
      _ = scale*(8*dot f ((avg^[6]) x)) := by ring
      _ = scale * dot f x + 7 * (scale * dot f ((avg^[3]) x)) := by rw [h]; ring
      _ ≤ _ := by omega
  unfold potential
  rw [r6]
  exact rows_bound (aux U.x (fun a => (row_le a U).1))
    (aux U.y (fun a => (row_le a U).2.1)) (aux U.z (fun a => (row_le a U).2.2))

/-- The rational certificate applies to every positive run length. -/
theorem operator {s t c d u v i j k : ℕ}
    (hst : s ≤ 2*t) (hu : 0<u) (hv : 0<v) (hc : u*c ≤ s+t) (hd : v*d ≤ t+c)
    (h0 : s%3 ≠ 0 ∨ t%3 ≠ 0)
    (hi : i<3) (hj : j<3)
    (hp : pick ((s%3+t%3)%3) i = (u,c%3))
    (hq : pick ((t%3+c%3)%3) j = (v,d%3))
    (h1 : 1≤k) (he : EvenRun (c,d) k) :
    scale * potential ((avg^[k]) (c,d)) ≤ cost (isOne u+isOne v) * potential (s,t) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h6 : k≤6
    · exact base_bound hst hu hv hc hd h0 hi hj hp hq h1 h6 he
    obtain ⟨l,rfl⟩ : ∃ l, k=6+l := ⟨k-6,by omega⟩
    have hA := ih l (by omega) (by omega) (fun a ha => he a (by omega))
    have hB := ih (3+l) (by omega) (by omega) (fun a ha => he a (by omega))
    rw [Function.iterate_add_apply] at hB ⊢
    apply six_rows _ hA hB
    intro a ha
    rw [← Function.iterate_add_apply]
    exact he (a+l) (by omega)

#print axioms operator
#print axioms six
#print axioms base_bound

end SubprimeIndependent.Envelope
