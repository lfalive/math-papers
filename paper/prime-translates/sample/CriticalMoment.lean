import DyadicMinimum

open Finset Real Filter
open scoped Topology
noncomputable section
namespace PrimePairSieve.Critical

def factorK (r : ℕ) : ℝ := 1 + 1 / ((r:ℝ) - 1)^3
def mainTerm (S : Finset ℕ) : ℝ := ∏ r ∈ S, factorK r
def loc (r j : ℕ) : ℝ :=
  if j = 0 then 1 + 1/((r:ℝ)-1) else 1 - 1/((r:ℝ)-1)^2
def model (S : Finset ℕ) := tens S loc

lemma fac_pos {r : ℕ} (hr : r.Prime) : 0 < factorK r := by
  have h : 1 < (r:ℝ) := by exact_mod_cast hr.one_lt
  unfold factorK
  have : 0 < (r:ℝ)-1 := by linarith
  positivity

lemma main_pos {S : Finset ℕ} (hs : Good S) : 0 < mainTerm S :=
  prod_pos (fun r hr => fac_pos (hs r hr))

lemma model_nn {S : Finset ℕ} (hs : Good S) (n : ℕ) : 0 ≤ model S n := by
  apply prod_nonneg
  intro r hr
  have h : 2 ≤ (r:ℝ) := by exact_mod_cast (hs r hr).two_le
  unfold loc
  split
  · have : 0 < (r:ℝ)-1 := by linarith
    positivity
  · exact sub_nonneg.mpr (div_le_self (by norm_num) (by nlinarith))

lemma local_eval {r : ℕ} (hr : r.Prime) (g : ℝ → ℝ) :
    (∑ j ∈ range r, g (loc r j)) =
      g (1+1/((r:ℝ)-1)) + (r-1:ℝ) * g (1-1/((r:ℝ)-1)^2) := by
  have hz : 0 ∈ range r := mem_range.mpr hr.pos
  rw [← add_sum_erase _ _ hz]
  congr 1
  · calc
      _ = ∑ _j ∈ (range r).erase 0, g (1-1/((r:ℝ)-1)^2) := by
        exact sum_congr rfl fun j hj => by simp [loc,(mem_erase.mp hj).1]
      _ = _ := by rw [sum_const,card_erase_of_mem hz,card_range,nsmul_eq_mul,
          Nat.cast_sub hr.pos,Nat.cast_one]

lemma local_first {r : ℕ} (hr : r.Prime) :
    (∑ j ∈ range r, loc r j) = (r:ℝ) := by
  have h : 1 < (r:ℝ) := by exact_mod_cast hr.one_lt
  have t := local_eval hr (fun x => x)
  refine t.trans ?_
  have : 0 < (r:ℝ)-1 := by linarith
  field_simp
  ring

lemma local_second {r : ℕ} (hr : r.Prime) :
    (∑ j ∈ range r, loc r j ^ 2) = (r:ℝ) * factorK r := by
  have h : 1 < (r:ℝ) := by exact_mod_cast hr.one_lt
  rw [local_eval hr (fun x => x^2)]
  unfold factorK
  have : 0 < (r:ℝ)-1 := by linarith
  field_simp
  ring

lemma square_mean {S : Finset ℕ} (hs : Good S) :
    (∑ n ∈ range (period S), model S n ^ 2) = period S * mainTerm S := by
  have e (n : ℕ) : model S n ^ 2 = tens S (fun r j => loc r j ^ 2) n := by
    simp [model,tens,prod_pow]
  simp_rw [e]
  rw [complete hs]
  simp only [period,Nat.cast_prod,mainTerm,← prod_mul_distrib]
  exact prod_congr rfl fun r hr => local_second (hs r hr)

lemma rotate {r : ℕ} (hr : 0 < r) (a : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range r, f ((a+j)%r)) = ∑ j ∈ range r, f j := by
  let g := fun j => (a+j)%r
  have hi : Set.InjOn g (range r : Set ℕ) := by
    intro x hx y hy e
    have h : x ≡ y [MOD r] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) e
    exact h.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have e : (range r).image g = range r := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun j _ => mem_range.mpr (Nat.mod_lt _ hr)))
    rw [card_image_of_injOn hi]
  exact (sum_image (f:=f) hi).symm.trans (congrArg (fun t => ∑ j ∈ t, f j) e)

def piece (a r j : ℕ) : ℝ := if j ≠ 0 then loc r ((a+j)%r) else 0

lemma local_eval_shift {a r : ℕ} (hr : r.Prime) (ha : ¬ r ∣ a) :
    (∑ j ∈ range r, piece a r j) = (r-1:ℝ) * factorK r := by
  have h : 1 < (r:ℝ) := by exact_mod_cast hr.one_lt
  have ht : 0 < (r:ℝ)-1 := by linarith
  have hz : 0 ∈ range r := mem_range.mpr hr.pos
  have e := (rotate hr.pos a (loc r)).trans (local_first hr)
  rw [← add_sum_erase _ _ hz] at e
  rw [← add_sum_erase _ _ hz]
  have hm : a%r ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr ha
  rw [Nat.add_zero,show loc r (a%r) = 1 - 1/((r:ℝ)-1)^2 by simp [loc,hm]] at e
  rw [show piece a r 0 = 0 by simp [piece], zero_add]
  refine (sum_congr rfl (fun j hj => show piece a r j = loc r ((a+j)%r) by
    simp [piece,(mem_erase.mp hj).1])).trans ?_
  apply (eq_sub_of_add_eq' e).trans
  unfold factorK
  field_simp
  ring

lemma phi_exact {S : Finset ℕ} (hs : Good S) :
    ((period S).totient:ℝ) = ∏ r ∈ S, (r-1:ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [period]
  | @insert r S h ih =>
    have hg : Good S := fun q hq => hs q (mem_insert_of_mem hq)
    have hr := hs r (mem_insert_self r S)
    rw [show period (insert r S) = r * period S by simp [period,h],
      Nat.totient_mul (away hg hr h),Nat.cast_mul,ih hg,Nat.totient_prime hr,
      Nat.cast_sub hr.pos,Nat.cast_one,prod_insert h]

def units (d : ℕ) := (range d).filter fun i => i.Coprime d

theorem unit_mean {S : Finset ℕ} (hs : Good S) {a : ℕ} (ha : a.Coprime (period S)) :
    (∑ j ∈ units (period S), model S (a+j)) =
      (period S).totient * mainTerm S := by
  have e (j : ℕ) : (if j.Coprime (period S) then model S (a+j) else 0) =
      tens S (piece a) j := by
    have eq : j.Coprime (period S) ↔ ∀ q ∈ S, j%q ≠ 0 := by
      rw [period,Nat.coprime_prod_right_iff]
      exact forall_congr' fun q => forall_congr' fun hq => by
        rw [Nat.coprime_comm,(hs q hq).coprime_iff_not_dvd,Nat.dvd_iff_mod_eq_zero]
    simp only [tens,piece,prod_ite_zero,eq,Nat.add_mod_mod,model]
  rw [units,sum_filter]
  simp_rw [e]
  rw [complete hs,phi_exact hs,mainTerm,← prod_mul_distrib]
  apply prod_congr rfl
  intro r hr
  have hp : a.Coprime r := Nat.coprime_prod_right_iff.mp ha r hr
  exact local_eval_shift (hs r hr) ((hs r hr).coprime_iff_not_dvd.mp hp.symm)

def window (X : ℕ) := (Ico X (2*X)).filter Even

lemma model_upper {S : Finset ℕ} (hs : Good S) (X : ℕ) :
    (∑ n ∈ window X, model S n ^ 2) ≤ (X + (period S:ℝ)) * mainTerm S := by
  let d := period S
  let f := fun i => model S (X+i) ^ 2
  have hd : 0 < d := positive hs
  have blockEq (a : ℕ) : (∑ i ∈ range d, f (a+i)) = (d:ℝ) * mainTerm S := by
    rw [← square_mean hs, ← rotate hd (X+a) (fun i => model S i ^ 2)]
    exact sum_congr rfl fun i _ => by
      unfold f model d
      rw [tens_mod, add_assoc]
  have mulEq (k : ℕ) : (∑ i ∈ range (k*d), f i) = ((k*d:ℕ):ℝ) * mainTerm S := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,sum_range_add,ih,blockEq,Nat.cast_add,add_mul]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [sum_Ico_eq_sum_range,show 2*X-X = X by omega]
  have le : X ≤ (X/d+1)*d := by rw [Nat.succ_mul]; exact (Nat.lt_div_mul_add hd).le
  refine (sum_le_sum_of_subset_of_nonneg (f:=f) (range_mono le)
    (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [mulEq]
  apply mul_le_mul_of_nonneg_right _ (main_pos hs).le
  have h : (X/d+1)*d ≤ X+d := by rw [Nat.succ_mul];exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  exact_mod_cast h

def H (X : ℕ) := ⌈log X * log (log X)^2⌉₊
def anchors (X : ℕ) := (Icc 3 (H X)).filter Nat.Prime
def count (X n : ℕ) := ((anchors X).filter (fun p => p < n ∧ (n-p).Prime)).card
def T (X : ℕ) := ∑ n ∈ window X, count X n * (count X n - 1)
def K : ℝ := 2 * ∏' r : ℕ, if r.Prime ∧ 2 < r then factorK r else 1

lemma logX : Tendsto (fun X : ℕ => log X) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
lemma loglogX : Tendsto (fun X : ℕ => log (log X)) atTop atTop :=
  tendsto_log_atTop.comp logX
lemma grow_H : Tendsto H atTop atTop :=
  tendsto_nat_ceil_atTop.comp (logX.atTop_mul_atTop₀
    (by simpa only [sq] using loglogX.atTop_mul_atTop₀ loglogX))

lemma H_upper : ∀ᶠ X : ℕ in atTop, (H X:ℝ)+1 ≤ 2*log X ^ 3 := by
  filter_upwards [logX.eventually (eventually_ge_atTop 2),
    loglogX.eventually (eventually_ge_atTop 1)] with X hx h
  have e : (H X:ℝ) < log X * log (log X)^2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have t := pow_le_pow_left₀ (show 0 ≤ log (log X) by linarith)
    (log_le_self (log_natCast_nonneg X)) 2
  have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx 3
  linarith [mul_le_mul_of_nonneg_left t (log_natCast_nonneg X)]

lemma low_edge {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((H X:ℝ)+1)*log X ≤ ε*X := by
  filter_upwards [H_upper,eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (r:=1/4) (by norm_num)).bound
      (show 0 < (ε/2) ^ ((1:ℝ)/4) by positivity))] with X hu hx h
  have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  rw [Real.norm_of_nonneg (log_natCast_nonneg X),Real.norm_of_nonneg (by positivity)] at h
  have p := pow_le_pow_left₀ (log_natCast_nonneg X) h 4
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast (by positivity)] at p
  norm_num at p
  linarith [mul_le_mul_of_nonneg_right hu (log_natCast_nonneg X)]

lemma many_anchors (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C * log X ≤ ((anchors X).card:ℝ) := by
  filter_upwards [H_upper,grow_H.eventually (eventually_ge_atTop 4),
    logX.eventually (eventually_ge_atTop 2),loglogX.eventually (eventually_ge_atTop 1),
    loglogX.eventually (eventually_ge_atTop (8*(C+1)))] with X hu hh hl hm hb
  have l : 1 < (H X:ℝ) := by exact_mod_cast (show 1 < H X by omega)
  have sub : (H X).primesLE ⊆ insert 2 (anchors X) := by
    intro p hp
    obtain ⟨a,b⟩ := Nat.mem_primesLE.mp hp
    have := b.two_le
    by_cases h : p = 2
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,a⟩,b⟩))
  have e := (card_le_card sub).trans (card_insert_le _ _)
  rw [Nat.primesLE_card_eq_primeCounting] at e
  have le : (H X:ℝ) * log 2 ≤ ((anchors X).card+1:ℝ) * log (H X) := by
    apply (div_le_iff₀ (log_pos l)).mp
    exact (Chebyshev.pi_ge_of_four_le hh).trans (by exact_mod_cast e)
  have hlog := log_le_log (by linarith : 0 < (H X:ℝ))
    (show (H X:ℝ) ≤ log X^4 by linarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ log X^3)])
  rw [log_pow,Nat.cast_ofNat] at hlog
  have lower : log X * log (log X)^2 ≤ (H X:ℝ) := Nat.le_ceil _
  have half : (H X:ℝ) / 2 ≤ (H X:ℝ) * log 2 := by
    nlinarith [log_two_gt_d9]
  have bound := mul_le_mul_of_nonneg_left hlog (show 0 ≤ ((anchors X).card:ℝ)+1 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < log (log X) by linarith)
  linarith [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ log X * log (log X)),
    mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ log (log X))]

lemma many_abs (C : ℝ) : ∀ᶠ X : ℕ in atTop, C ≤ ((anchors X).card:ℝ) := by
  filter_upwards [many_anchors 1,logX.eventually (eventually_ge_atTop C)] with X h hh
  linarith

def classPrimes (d i X : ℕ) := (Ioc 0 X).filter (fun q => q.Prime ∧ q ≡ i [MOD d])
def packet (d i X : ℕ) := (Ioc X (2*X)).filter (fun q => q.Prime ∧ q ≡ i [MOD d])

lemma class_limit {d i : ℕ} (hd : 0 < d) (hi : i.Coprime d) :
    Tendsto (fun X : ℕ => ((classPrimes d i X).card:ℝ) * log X / X) atTop
      (𝓝 (d.totient:ℝ)⁻¹) := by
  let : NeZero d := ⟨hd.ne'⟩
  simpa only [Function.comp_def,Nat.floor_natCast,classPrimes] using
    (Nat.tendsto_card_prime_modEq_mul_log_div_atTop hi).comp tendsto_natCast_atTop_atTop

end PrimePairSieve.Critical
