import RepairBasis
import RepairOrder

namespace RecurrentBasis.Repair

open Filter
noncomputable section

def amount (D : Set ℕ) (x : ℕ) := (upto D x).card

def Large (A : Set ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop,
    c * ((2:ℝ)^j) ≤ ((seats A j).card : ℝ) * (Real.log ((2:ℝ)^j))^2

def Regular (A : Set ℕ) (c : ℝ) (n : ℕ) :=
  c * (n : ℝ) ≤ ((Wide.rows A n).card : ℝ) * (Real.log n)^2

def dyadic (j : ℕ) := 2^j

lemma dyadic_limit : Tendsto dyadic atTop atTop :=
  tendsto_atTop_mono (f := id) (fun _ => (Nat.lt_pow_self (by decide : 1 < 2)).le) tendsto_id

lemma horizon_limit : Tendsto horizon atTop atTop :=
  tendsto_atTop_mono (f := id) (fun n => le_trans (by simp; omega) (padding n)) tendsto_id

lemma horizon_rate : Rate id horizon 2 := by
  have h : Rate id (fun n : ℕ => n+1) 1 :=
    (Rate.self id).add ((Rate.const id 1).lift (by norm_num) tendsto_id)
  have h' := ((h.mul h tendsto_id).scale 4 tendsto_id)
  rw [show (1:ℝ)+1=2 by norm_num] at h'
  change Rate id (fun n => 4*(n+1)^2) 2
  simpa only [pow_two] using h'

lemma radius_rate : Rate dyadic radius (1/2) := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards with j
  rw [one_mul,← Real.sqrt_eq_rpow]
  apply Real.le_sqrt_of_sq_le
  have h : (radius j)^2 ≤ dyadic j := by
    unfold radius dyadic
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast h

lemma index_rate {d : ℝ} (hd : 0 < d) : Rate dyadic (fun j => j+1) d := by
  have hx := (Rate.log hd).comp (Rate.self dyadic) hd.le dyadic_limit
  have h : Rate dyadic id d := by
    have e : (fun n => Nat.log 2 (dyadic n)) = id := by
      funext n
      exact Nat.log_pow (by decide) n
    rw [e,one_mul] at hx
    exact hx
  exact h.add ((Rate.const dyadic 1).lift hd.le dyadic_limit)

lemma top_rate {d : ℝ} (hd : 0 < d) : Rate id (fun n => top n+1) d := by
  have hh := (Rate.log (half_pos hd)).comp horizon_rate (half_pos hd).le horizon_limit
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  exact hh.add ((Rate.const id 1).lift hd.le tendsto_id)

variable {A D : Set ℕ} {a c : ℝ}

lemma price_rate (hd : Rate id (amount D) a) (ha : 0 < a) (hu : a < 1/2) :
    Rate dyadic (price D) (a+1/2) := by
  have hr := (Rate.self dyadic).scale 2 dyadic_limit
  have htr : Tendsto (fun j => 2*dyadic j) atTop atTop :=
    tendsto_atTop_mono (f := dyadic) (fun n => by omega) dyadic_limit
  have hw := hd.comp hr ha.le htr
  rw [one_mul] at hw
  have hw' : Rate dyadic (weight D) a := hw.add ((index_rate ha).scale 2 dyadic_limit)
  have hh := ((hw'.mul hw' dyadic_limit).mul (index_rate (sub_pos.mpr hu)) dyadic_limit)
  have hl : Rate dyadic (fun j => (weight D j)^2*(j+1)) (a+1/2) := by
    rw [show a+a+(1/2-a)=a+1/2 by ring] at hh
    simpa only [pow_two] using hh
  have hy := radius_rate.add ((Rate.const dyadic 1).lift (by norm_num) dyadic_limit)
  exact hl.add ((hw'.scale 2 dyadic_limit).mul hy dyadic_limit)

lemma row_rate (hd : Rate id (amount D) a) (ha : 0 < a) (hu : a < 1/2) (C : ℕ) :
    Rate id (fun n => C*(top n+1)*risk D n) (a+1/2) := by
  have ht := hd.comp horizon_rate ha.le horizon_limit
  have hl := (top_rate (show 0 < 2*a by positivity)).scale 3 tendsto_id
  have hr : Rate id (risk D) (2*a) :=
    (hl.add ht).add ((Rate.const id 1).lift (by positivity) tendsto_id)
  have hh := ((top_rate (sub_pos.mpr hu)).scale C tendsto_id).mul hr tendsto_id
  rwa [show 1/2-a+2*a=a+1/2 by ring] at hh

lemma compare {s t : ℕ} {x : ℝ} (h : (s:ℝ)*x^2 < (t:ℝ)*x^2) : s < t := by
  by_contra! hn
  exact h.not_ge (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (sq_nonneg _))

lemma supply (hd : Rate id (amount D) a) (ha : 0 < a) (hu : a < 1/2) (hp : Large A) :
    Supply A D := by
  obtain ⟨c,hc,hp⟩ := hp
  have hh := (price_rate hd ha hu).beats (by linarith) dyadic_limit hc
  rw [Supply,← eventually_atTop]
  filter_upwards [hp,hh] with j h1 h2
  simp only [dyadic,Nat.cast_pow,Nat.cast_ofNat] at h2
  exact compare (h2.trans_le h1)

lemma room (hd : Rate id (amount D) a) (ha : 0 < a) (hu : a < 1/2) (hc : 0 < c)
    (he : ∀ᶠ n in atTop, Even n → ¬Regular A c n → Sum D n) : Room A D := by
  intro C
  have hh := (row_rate hd ha hu C).beats (by linarith) tendsto_id hc
  rw [← eventually_atTop]
  filter_upwards [he,hh] with n h1 h2 hn hno
  have hreg : Regular A c n := by_contra fun h => hno (h1 hn h)
  exact (compare (h2.trans_le hreg)).le

end
end RecurrentBasis.Repair
